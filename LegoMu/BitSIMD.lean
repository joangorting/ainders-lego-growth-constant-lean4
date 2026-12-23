module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic

@[expose] public section

/-!
# Bit-Parallel GMP-SIMD Arithmetic inside the Lean `v4.36.0` Kernel

Provides verified, pure-`Nat` vectorized primitives for evaluating massive combinatorial
transfer-matrix rows inside `decide +kernel` (zero `native_decide`, zero `Float`):

1. `forceN` — strict CBV forcing combinator preventing DAG re-evaluation.
2. `repMask` — $O(\log N)$ periodic bitmask construction by doubling.
3. `swar512` / `swar1024` — vectorized SWAR popcount across `R` lanes of width `512` or `1024` bits.
4. `laneDot32` — vectorized lane-wise dot product `∑_r c_r * V_r * 2^(L * r)` for 9-bit
   counts `c_r < 512` and 32-bit weights `V_r < 2^32`, via `((mask_b <<< 32) - mask_b) &&& V`.
5. `mod_pow2_sub_one_sum` — exact 1-op horizontal sum across all `R` lanes via `% (2^L - 1)`.
-/

namespace LegoMu.BitSIMD

open scoped BigOperators

/-- Strict CBV forcing combinator for `Nat` inside `decide +kernel`. -/
@[reducible] def forceN {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k 0) (fun m => k (Nat.succ m))

lemma forceN_eq {α : Type} (n : Nat) (k : Nat → α) : forceN n k = k n := by
  cases n <;> rfl

/-- Repeat a `w`-bit pattern `pat` (`pat < 2^w`) across `2^d` copies via `d` doubling steps. -/
def repMask (pat w : Nat) : Nat → Nat
  | 0 => pat
  | k + 1 =>
    forceN (repMask pat w k) fun m =>
    m ||| (m <<< (w * (2 ^ k)))

lemma testBit_repMask {pat w : Nat} (hpat : pat < 2 ^ w) (_hw : 0 < w) :
    ∀ (d i : Nat),
      Nat.testBit (repMask pat w d) i =
        (decide (i < w * 2 ^ d) && Nat.testBit pat (i % w)) := by
  intro d
  induction d with
  | zero =>
    intro i
    simp only [repMask, pow_zero, mul_one]
    by_cases hi : i < w
    · simp [hi, Nat.mod_eq_of_lt hi]
    · simp only [hi, decide_false, Bool.false_and]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by omega) (by omega)))
  | succ k ih =>
    intro i
    simp only [repMask, forceN_eq, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    have hpow : w * 2 ^ (k + 1) = w * 2 ^ k + w * 2 ^ k := by ring
    by_cases h1 : i < w * 2 ^ k
    · have h2 : i < w * 2 ^ (k + 1) := by omega
      have hge : ¬(w * 2 ^ k ≤ i) := by omega
      simp [h1, h2, hge]
    · by_cases h2 : i < w * 2 ^ (k + 1)
      · have hge : w * 2 ^ k ≤ i := by omega
        have hlt : i - w * 2 ^ k < w * 2 ^ k := by omega
        have hmod : (i - w * 2 ^ k) % w = i % w := by
          have hadd : (i - w * 2 ^ k) + w * 2 ^ k = i := Nat.sub_add_cancel hge
          conv_rhs => rw [← hadd]
          rw [Nat.add_mul_mod_self_left]
        simp [h1, h2, hge, hlt, hmod]
      · have hge : w * 2 ^ k ≤ i := by omega
        have hlt : ¬(i - w * 2 ^ k < w * 2 ^ k) := by omega
        simp [h1, h2, hge, hlt]

/-- Pack `R` lane values `f 0, ..., f (R - 1)` (each `< 2^L`) into a single `Nat`. -/
def packLanes (L R : Nat) (f : Nat → Nat) : Nat :=
  ∑ r ∈ Finset.range R, f r * 2 ^ (L * r)

/-- Exact lane-packing upper bound: `packLanes L R f < 2^(L * R)`. -/
lemma packLanes_lt {L R : Nat} {f : Nat → Nat} (hf : ∀ r < R, f r < 2 ^ L) :
    packLanes L R f < 2 ^ (L * R) := by
  induction R with
  | zero => simp [packLanes]
  | succ k ih =>
    unfold packLanes
    rw [Finset.sum_range_succ]
    have hprev : packLanes L k f < 2 ^ (L * k) := ih (fun r hr => hf r (by omega))
    have hfk : f k ≤ 2 ^ L - 1 := Nat.le_sub_one_of_lt (hf k (by omega))
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
    have hmul : f k * 2 ^ (L * k) ≤ (2 ^ L - 1) * 2 ^ (L * k) := Nat.mul_le_mul_right _ hfk
    have hEq : (2 ^ L - 1) * 2 ^ (L * k) + 2 ^ (L * k) = 2 ^ (L * (k + 1)) := by
      rw [show L * (k + 1) = L + L * k by ring, pow_add]
      zify [h1]; ring
    unfold packLanes at hprev
    omega

/-- Key horizontal sum identity: `(∑_{r < R} f r * 2^(L * r)) % (2^L - 1) = ∑_{r < R} f r`
whenever `∑_{r < R} f r < 2^L - 1`! -/
lemma mod_pow2_sub_one_sum {L R : Nat} {f : Nat → Nat} (hL : 2 ≤ L)
    (hsum : ∑ r ∈ Finset.range R, f r < 2 ^ L - 1) :
    (packLanes L R f) % (2 ^ L - 1) = ∑ r ∈ Finset.range R, f r := by
  have hpow4 : 4 ≤ 2 ^ L := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have h1lt : 1 < 2 ^ L - 1 := by omega
  have h2Lmod : (2 ^ L) % (2 ^ L - 1) = 1 := by
    have hsub : 2 ^ L = (2 ^ L - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hsub]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt h1lt]
  have hmod1 : ∀ r, (2 ^ (L * r)) % (2 ^ L - 1) = 1 := by
    intro r
    induction r with
    | zero => simp [Nat.mod_eq_of_lt h1lt]
    | succ r ihr =>
      rw [show L * (r + 1) = L * r + L by ring, pow_add, Nat.mul_mod, ihr, one_mul, h2Lmod,
          Nat.mod_eq_of_lt h1lt]
  have hcongr : (packLanes L R f) % (2 ^ L - 1) = (∑ r ∈ Finset.range R, f r) % (2 ^ L - 1) := by
    unfold packLanes
    clear hsum
    induction R with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ihk,
          Nat.mul_mod (f k), hmod1 k, mul_one, Nat.mod_mod, ← Nat.add_mod]
  rw [hcongr, Nat.mod_eq_of_lt hsum]

/-- Helper: adding a shifted value `b <<< s` to `a < 2^s` equals bitwise OR `a ||| (b <<< s)`. -/
lemma add_shiftLeft_eq_or {a b s : Nat} (ha : a < 2 ^ s) :
    a + (b <<< s) = a ||| (b <<< s) := by
  induction s generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ k ih =>
    have ha2 : a / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using ha
    have ihk := ih ha2
    have hshift : b <<< (k + 1) = 2 * (b <<< k) := by
      simp only [Nat.shiftLeft_eq, pow_succ]; ring
    have hdiv_or : (a ||| (b <<< (k + 1))) / 2 = (a / 2) ||| (b <<< k) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_div_two]
      have h1 : (k + 1 ≤ j + 1) ↔ (k ≤ j) := by omega
      have h2 : j + 1 - (k + 1) = j - k := by omega
      simp [h1, h2]
    have hmod_or : (a ||| (b <<< (k + 1))) % 2 = a % 2 := by
      have hbit0 : Nat.testBit (a ||| (b <<< (k + 1))) 0 = Nat.testBit a 0 := by
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        simp
      have ha_m : a % 2 < 2 := Nat.mod_lt _ (by omega)
      have hb_m : (a ||| (b <<< (k + 1))) % 2 < 2 := Nat.mod_lt _ (by omega)
      simp only [Nat.testBit_zero, decide_eq_decide] at hbit0
      omega
    have hdm1 := Nat.div_add_mod a 2
    have hdm2 := Nat.div_add_mod (a ||| (b <<< (k + 1))) 2
    omega

/-- Bit-level characterization of `packLanes`. -/
lemma testBit_packLanes {L R : Nat} {f : Nat → Nat} (hf : ∀ r < R, f r < 2 ^ L) (hL : 0 < L)
    (i : Nat) :
    Nat.testBit (packLanes L R f) i =
      if i / L < R then Nat.testBit (f (i / L)) (i % L) else false := by
  induction R with
  | zero => simp [packLanes]
  | succ k ih =>
    have hf' : ∀ r < k, f r < 2 ^ L := fun r hr => hf r (by omega)
    have hprev_lt : packLanes L k f < 2 ^ (L * k) := packLanes_lt hf'
    have hsum_eq : packLanes L (k + 1) f = packLanes L k f ||| (f k <<< (L * k)) := by
      unfold packLanes
      rw [Finset.sum_range_succ, ← Nat.shiftLeft_eq]
      exact add_shiftLeft_eq_or hprev_lt
    rw [hsum_eq, Nat.testBit_or, ih hf', Nat.testBit_shiftLeft]
    have hdiv := Nat.div_add_mod i L
    have hmod : i % L < L := Nat.mod_lt i hL
    by_cases hlt : i / L < k
    · have hmul : L * (i / L) + L ≤ L * k := by
        have : i / L + 1 ≤ k := by omega
        calc L * (i / L) + L = L * (i / L + 1) := by ring
          _ ≤ L * k := Nat.mul_le_mul_left L this
      have hge : ¬(L * k ≤ i) := by omega
      have hlt' : i / L < k + 1 := by omega
      simp [hlt, hlt', hge]
    · by_cases heq : i / L = k
      · have hdivk : L * k + i % L = i := by rw [← heq]; exact hdiv
        have hge : L * k ≤ i := by omega
        have hsub : i - L * k = i % L := by omega
        have hlt' : i / L < k + 1 := by omega
        simp [hge, heq, hsub]
      · have hgt : k + 1 ≤ i / L := by omega
        have hmul : L * k + L ≤ L * (i / L) := by
          calc L * k + L = L * (k + 1) := by ring
            _ ≤ L * (i / L) := Nat.mul_le_mul_left L hgt
        have hge : L * k ≤ i := by omega
        have hsub_ge : L ≤ i - L * k := by omega
        have hfk_false : Nat.testBit (f k) (i - L * k) = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hf k (by omega)) (Nat.pow_le_pow_right (by omega) hsub_ge))
        have hlt' : ¬(i / L < k + 1) := by omega
        simp [hlt, hlt', hge, hfk_false]

/-- Equivalence between `repMask pat w d` and `packLanes w (2^d) (fun _ => pat)`. -/
lemma repMask_eq_packLanes {pat w d : Nat} (hpat : pat < 2 ^ w) (hw : 0 < w) :
    repMask pat w d = packLanes w (2 ^ d) (fun _ => pat) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_repMask hpat hw, testBit_packLanes (fun _ _ => hpat) hw]
  have hdiv := Nat.div_add_mod i w
  have hmod : i % w < w := Nat.mod_lt i hw
  by_cases h : i / w < 2 ^ d
  · have hmul : w * (i / w) + w ≤ w * 2 ^ d := by
      calc w * (i / w) + w = w * (i / w + 1) := by ring
        _ ≤ w * 2 ^ d := Nat.mul_le_mul_left w (by omega)
    have hi : i < w * 2 ^ d := by omega
    simp [h, hi]
  · have hmul : w * 2 ^ d ≤ w * (i / w) := Nat.mul_le_mul_left w (by omega)
    have hi : ¬(i < w * 2 ^ d) := by omega
    simp [h, hi]

/-- Adding two packed vectors lane-wise equals `packLanes L R (f + g)`. -/
lemma packLanes_add {L R : Nat} (f g : Nat → Nat) :
    packLanes L R f + packLanes L R g = packLanes L R (fun r => f r + g r) := by
  unfold packLanes
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _; ring

/-- Bitwise AND of two packed vectors equals lane-wise bitwise AND. -/
lemma packLanes_and {L R : Nat} {f g : Nat → Nat} (hL : 0 < L)
    (hf : ∀ r < R, f r < 2 ^ L) (hg : ∀ r < R, g r < 2 ^ L) :
    (packLanes L R f &&& packLanes L R g) = packLanes L R (fun r => f r &&& g r) := by
  have hfg : ∀ r < R, (f r &&& g r) < 2 ^ L := fun r hr =>
    lt_of_le_of_lt Nat.and_le_left (hf r hr)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_packLanes hf hL, testBit_packLanes hg hL,
      testBit_packLanes hfg hL]
  split_ifs
  · rw [Nat.testBit_and]
  · rfl

/-- Shifting a packed vector right by `s < L` shifts every lane right by `s` (masked with `< 2^(L-s)`). -/
lemma packLanes_shiftRight_and {L R s : Nat} {f : Nat → Nat} (hL : 0 < L) (hs : s < L)
    (hf : ∀ r < R, f r < 2 ^ L) (mask : Nat) (hmask : mask < 2 ^ (L - s)) :
    ((packLanes L R f >>> s) &&& packLanes L R (fun _ => mask)) =
      packLanes L R (fun r => (f r >>> s) &&& mask) := by
  have hml : mask < 2 ^ L := lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) (by omega))
  have hres : ∀ r < R, ((f r >>> s) &&& mask) < 2 ^ L := fun r _ =>
    lt_of_le_of_lt Nat.and_le_right hml
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_packLanes hf hL,
      testBit_packLanes (fun _ _ => hml) hL, testBit_packLanes hres hL]
  by_cases hr : i / L < R
  · simp only [hr, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hbit : i % L < L - s
    · have h1 := Nat.div_add_mod i L
      have hsi : s + i = L * (i / L) + (s + i % L) := by omega
      have hdiv : (s + i) / L = i / L := by
        rw [hsi, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega : s + i % L < L), add_zero]
      have hmod : (s + i) % L = s + i % L := by
        rw [hsi, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s + i % L < L)]
      simp [hdiv, hmod, hr]
    · have hmf : Nat.testBit mask (i % L) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hmf]
  · simp [hr]

/-- Single SWAR doubling step at field width `w`. -/
lemma swar_step_packLanes {w M : Nat} (hw : 0 < w) {f : Nat → Nat}
    (hf : ∀ r < 2 * M, f r < 2 ^ w) :
    let m := packLanes (2 * w) M (fun _ => 2 ^ w - 1)
    ((packLanes w (2 * M) f &&& m) + ((packLanes w (2 * M) f >>> w) &&& m)) =
      packLanes (2 * w) M (fun r => f (2 * r) + f (2 * r + 1)) := by
  intro m
  have hpair : packLanes w (2 * M) f =
      packLanes (2 * w) M (fun r => f (2 * r) + f (2 * r + 1) * 2 ^ w) := by
    unfold packLanes
    induction M with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih (fun r hr => hf r (by omega))]
      have h1 : w * (2 * k) = 2 * w * k := by ring
      have h2 : 2 ^ (w * (2 * k + 1)) = 2 ^ w * 2 ^ (2 * w * k) := by
        rw [show w * (2 * k + 1) = w + 2 * w * k by ring, pow_add]
      rw [h1, h2]; ring
  have hcomb_lt : ∀ r < M, f (2 * r) + f (2 * r + 1) * 2 ^ w < 2 ^ (2 * w) := by
    intro r hr
    have h0 := hf (2 * r) (by omega)
    have h1 := hf (2 * r + 1) (by omega)
    have hle : f (2 * r + 1) ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt h1
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
    have hmul : f (2 * r + 1) * 2 ^ w ≤ (2 ^ w - 1) * 2 ^ w := Nat.mul_le_mul_right _ hle
    have h2w : 2 ^ (2 * w) = (2 ^ w - 1) * 2 ^ w + 2 ^ w := by
      rw [show 2 * w = w + w by ring, pow_add]; zify [hp]; ring
    omega
  have hm_lt : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
    have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hm_lt_w : 2 ^ w - 1 < 2 ^ (2 * w - w) := by
    rw [show 2 * w - w = w by omega]
    have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
    omega
  have hlow : ∀ r < M, ((f (2 * r) + f (2 * r + 1) * 2 ^ w) &&& (2 ^ w - 1)) = f (2 * r) := by
    intro r hr
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf (2 * r) (by omega))]
  have hhigh : ∀ r < M, (((f (2 * r) + f (2 * r + 1) * 2 ^ w) >>> w) &&& (2 ^ w - 1)) = f (2 * r + 1) := by
    intro r hr
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (hf (2 * r) (by omega)), zero_add,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf (2 * r + 1) (by omega))]
  dsimp only [m]
  rw [hpair, packLanes_and (by omega) hcomb_lt (fun _ _ => hm_lt),
      packLanes_shiftRight_and (by omega) (by omega) hcomb_lt (2 ^ w - 1) hm_lt_w,
      packLanes_add]
  unfold packLanes
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r < M := Finset.mem_range.mp hr
  dsimp only
  rw [hlow r hr', hhigh r hr']

/-- Exact popcount of `n` bits starting at offset `base` in `x`. -/
def bitPop (x base n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, if Nat.testBit x (base + i) then 1 else 0

lemma bitPop_add (x base a b : Nat) : bitPop x base (a + b) = bitPop x base a + bitPop x (base + a) b := by
  unfold bitPop
  rw [Finset.sum_range_add]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [add_assoc]

lemma bitPop_le (x base n : Nat) : bitPop x base n ≤ n := by
  unfold bitPop
  calc ∑ i ∈ Finset.range n, (if Nat.testBit x (base + i) then 1 else 0)
      ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = n := by simp

private lemma swar_bitPop_step (x w M : Nat) (hw : 0 < w) (hpow : w < 2 ^ w) :
    ((packLanes w (2 * M) (fun r => bitPop x (w * r) w) &&& packLanes (2 * w) M (fun _ => 2 ^ w - 1)) +
     ((packLanes w (2 * M) (fun r => bitPop x (w * r) w) >>> w) &&& packLanes (2 * w) M (fun _ => 2 ^ w - 1))) =
    packLanes (2 * w) M (fun r => bitPop x ((2 * w) * r) (2 * w)) := by
  have h1 := swar_step_packLanes (w := w) (M := M) hw (f := fun r => bitPop x (w * r) w)
    (fun r _ => by have := bitPop_le x (w * r) w; omega)
  dsimp only at h1
  rw [h1]
  unfold packLanes
  apply Finset.sum_congr rfl
  intro r _
  have hadd : bitPop x (2 * w * r) (2 * w) = bitPop x (w * (2 * r)) w + bitPop x (w * (2 * r + 1)) w := by
    rw [show 2 * w = w + w by ring, bitPop_add]
    congr 1
    · rw [show (w + w) * r = w * (2 * r) by ring]
    · rw [show (w + w) * r + w = w * (2 * r + 1) by ring]
  dsimp only
  rw [← hadd]

private lemma packLanes_one_bitPop {N x : Nat} (hx : x < 2 ^ N) :
    x = packLanes 1 N (fun i => bitPop x i 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_packLanes (fun r _ => by have := bitPop_le x r 1; omega) (by omega)]
  simp only [Nat.div_one, Nat.mod_one, bitPop, Finset.range_one, Finset.sum_singleton, add_zero]
  by_cases hi : i < N
  · simp only [hi, ↓reduceIte]; cases Nat.testBit x i <;> rfl
  · simp only [hi, ↓reduceIte]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Vectorized 9-step SWAR popcount across `R` lanes of width `512 = 2^9` bits. -/
def swar512 (m1 m2 m4 m8 m16 m32 m64 m128 m256 x : Nat) : Nat :=
  forceN ((x &&& m1) + ((x >>> 1) &&& m1)) fun x =>
  forceN ((x &&& m2) + ((x >>> 2) &&& m2)) fun x =>
  forceN ((x &&& m4) + ((x >>> 4) &&& m4)) fun x =>
  forceN ((x &&& m8) + ((x >>> 8) &&& m8)) fun x =>
  forceN ((x &&& m16) + ((x >>> 16) &&& m16)) fun x =>
  forceN ((x &&& m32) + ((x >>> 32) &&& m32)) fun x =>
  forceN ((x &&& m64) + ((x >>> 64) &&& m64)) fun x =>
  forceN ((x &&& m128) + ((x >>> 128) &&& m128)) fun x =>
    (x &&& m256) + ((x >>> 256) &&& m256)

theorem swar512_spec {R : Nat} {x : Nat} (hx : x < 2 ^ (512 * R)) :
    swar512
      (packLanes 2 (256 * R) (fun _ => 2 ^ 1 - 1))
      (packLanes 4 (128 * R) (fun _ => 2 ^ 2 - 1))
      (packLanes 8 (64 * R) (fun _ => 2 ^ 4 - 1))
      (packLanes 16 (32 * R) (fun _ => 2 ^ 8 - 1))
      (packLanes 32 (16 * R) (fun _ => 2 ^ 16 - 1))
      (packLanes 64 (8 * R) (fun _ => 2 ^ 32 - 1))
      (packLanes 128 (4 * R) (fun _ => 2 ^ 64 - 1))
      (packLanes 256 (2 * R) (fun _ => 2 ^ 128 - 1))
      (packLanes 512 R (fun _ => 2 ^ 256 - 1)) x =
    packLanes 512 R (fun r => bitPop x (512 * r) 512) := by
  unfold swar512
  simp only [forceN_eq]
  conv_lhs => rw [packLanes_one_bitPop hx]
  have s1 := swar_bitPop_step x 1 (256 * R) (by omega) Nat.lt_two_pow_self
  have s2 := swar_bitPop_step x 2 (128 * R) (by omega) Nat.lt_two_pow_self
  have s3 := swar_bitPop_step x 4 (64 * R) (by omega) Nat.lt_two_pow_self
  have s4 := swar_bitPop_step x 8 (32 * R) (by omega) Nat.lt_two_pow_self
  have s5 := swar_bitPop_step x 16 (16 * R) (by omega) Nat.lt_two_pow_self
  have s6 := swar_bitPop_step x 32 (8 * R) (by omega) Nat.lt_two_pow_self
  have s7 := swar_bitPop_step x 64 (4 * R) (by omega) Nat.lt_two_pow_self
  have s8 := swar_bitPop_step x 128 (2 * R) (by omega) Nat.lt_two_pow_self
  have s9 := swar_bitPop_step x 256 R (by omega) Nat.lt_two_pow_self
  have h1 : 2 * (256 * R) = 512 * R := by ring
  have h2 : 2 * (128 * R) = 256 * R := by ring
  have h3 : 2 * (64 * R) = 128 * R := by ring
  have h4 : 2 * (32 * R) = 64 * R := by ring
  have h5 : 2 * (16 * R) = 32 * R := by ring
  have h6 : 2 * (8 * R) = 16 * R := by ring
  have h7 : 2 * (4 * R) = 8 * R := by ring
  have h8 : 2 * (2 * R) = 4 * R := by ring
  rw [h1] at s1; rw [h2] at s2; rw [h3] at s3; rw [h4] at s4
  rw [h5] at s5; rw [h6] at s6; rw [h7] at s7; rw [h8] at s8
  simp only [one_mul, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl, show 2 * 4 = 8 by rfl,
    show 2 * 8 = 16 by rfl, show 2 * 16 = 32 by rfl, show 2 * 32 = 64 by rfl,
    show 2 * 64 = 128 by rfl, show 2 * 128 = 256 by rfl, show 2 * 256 = 512 by rfl] at s1 s2 s3 s4 s5 s6 s7 s8 s9
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]

/-- Vectorized 10-step SWAR popcount across `R` lanes of width `1024 = 2^10` bits. -/
def swar1024 (m1 m2 m4 m8 m16 m32 m64 m128 m256 m512 x : Nat) : Nat :=
  forceN ((x &&& m1) + ((x >>> 1) &&& m1)) fun x =>
  forceN ((x &&& m2) + ((x >>> 2) &&& m2)) fun x =>
  forceN ((x &&& m4) + ((x >>> 4) &&& m4)) fun x =>
  forceN ((x &&& m8) + ((x >>> 8) &&& m8)) fun x =>
  forceN ((x &&& m16) + ((x >>> 16) &&& m16)) fun x =>
  forceN ((x &&& m32) + ((x >>> 32) &&& m32)) fun x =>
  forceN ((x &&& m64) + ((x >>> 64) &&& m64)) fun x =>
  forceN ((x &&& m128) + ((x >>> 128) &&& m128)) fun x =>
  forceN ((x &&& m256) + ((x >>> 256) &&& m256)) fun x =>
    (x &&& m512) + ((x >>> 512) &&& m512)

set_option exponentiation.threshold 1024 in
theorem swar1024_spec {R : Nat} {x : Nat} (hx : x < 2 ^ (1024 * R)) :
    swar1024
      (packLanes 2 (512 * R) (fun _ => 2 ^ 1 - 1))
      (packLanes 4 (256 * R) (fun _ => 2 ^ 2 - 1))
      (packLanes 8 (128 * R) (fun _ => 2 ^ 4 - 1))
      (packLanes 16 (64 * R) (fun _ => 2 ^ 8 - 1))
      (packLanes 32 (32 * R) (fun _ => 2 ^ 16 - 1))
      (packLanes 64 (16 * R) (fun _ => 2 ^ 32 - 1))
      (packLanes 128 (8 * R) (fun _ => 2 ^ 64 - 1))
      (packLanes 256 (4 * R) (fun _ => 2 ^ 128 - 1))
      (packLanes 512 (2 * R) (fun _ => 2 ^ 256 - 1))
      (packLanes 1024 R (fun _ => 2 ^ 512 - 1)) x =
    packLanes 1024 R (fun r => bitPop x (1024 * r) 1024) := by
  unfold swar1024
  simp only [forceN_eq]
  conv_lhs => rw [packLanes_one_bitPop hx]
  have s1 := swar_bitPop_step x 1 (512 * R) (by omega) Nat.lt_two_pow_self
  have s2 := swar_bitPop_step x 2 (256 * R) (by omega) Nat.lt_two_pow_self
  have s3 := swar_bitPop_step x 4 (128 * R) (by omega) Nat.lt_two_pow_self
  have s4 := swar_bitPop_step x 8 (64 * R) (by omega) Nat.lt_two_pow_self
  have s5 := swar_bitPop_step x 16 (32 * R) (by omega) Nat.lt_two_pow_self
  have s6 := swar_bitPop_step x 32 (16 * R) (by omega) Nat.lt_two_pow_self
  have s7 := swar_bitPop_step x 64 (8 * R) (by omega) Nat.lt_two_pow_self
  have s8 := swar_bitPop_step x 128 (4 * R) (by omega) Nat.lt_two_pow_self
  have s9 := swar_bitPop_step x 256 (2 * R) (by omega) Nat.lt_two_pow_self
  have s10 := swar_bitPop_step x 512 R (by omega) Nat.lt_two_pow_self
  have h1 : 2 * (512 * R) = 1024 * R := by ring
  have h2 : 2 * (256 * R) = 512 * R := by ring
  have h3 : 2 * (128 * R) = 256 * R := by ring
  have h4 : 2 * (64 * R) = 128 * R := by ring
  have h5 : 2 * (32 * R) = 64 * R := by ring
  have h6 : 2 * (16 * R) = 32 * R := by ring
  have h7 : 2 * (8 * R) = 16 * R := by ring
  have h8 : 2 * (4 * R) = 8 * R := by ring
  have h9 : 2 * (2 * R) = 4 * R := by ring
  rw [h1] at s1; rw [h2] at s2; rw [h3] at s3; rw [h4] at s4; rw [h5] at s5
  rw [h6] at s6; rw [h7] at s7; rw [h8] at s8; rw [h9] at s9
  simp only [one_mul, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl, show 2 * 4 = 8 by rfl,
    show 2 * 8 = 16 by rfl, show 2 * 16 = 32 by rfl, show 2 * 32 = 64 by rfl,
    show 2 * 64 = 128 by rfl, show 2 * 128 = 256 by rfl, show 2 * 256 = 512 by rfl,
    show 2 * 512 = 1024 by rfl] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

/-- Vectorized 32-bit lane dot product for 9-bit lane counts `c_r < 512` and 32-bit weights `V_r < 2^32`. -/
def laneDot32 (lsbMask V c : Nat) : Nat :=
  let step (b acc : Nat) : Nat :=
    forceN ((c >>> b) &&& lsbMask) fun mb =>
    forceN (((mb <<< 32) - mb) &&& V) fun prod =>
    acc + (prod <<< b)
  forceN (step 0 0) fun a =>
  forceN (step 1 a) fun a =>
  forceN (step 2 a) fun a =>
  forceN (step 3 a) fun a =>
  forceN (step 4 a) fun a =>
  forceN (step 5 a) fun a =>
  forceN (step 6 a) fun a =>
  forceN (step 7 a) fun a =>
    step 8 a

/-- Exact specification of `laneDot32`: lane `r` holds `cf r * Vf r`! -/
theorem laneDot32_spec {L R : Nat} (hL : 48 ≤ L) {cf Vf : Nat → Nat}
    (hc : ∀ r < R, cf r < 2 ^ 9) (hV : ∀ r < R, Vf r < 2 ^ 32) :
    laneDot32 (packLanes L R (fun _ => 1)) (packLanes L R Vf) (packLanes L R cf) =
      packLanes L R (fun r => cf r * Vf r) := by
  have hcfL : ∀ r < R, cf r < 2 ^ L := fun r hr => lt_of_lt_of_le (hc r hr) (Nat.pow_le_pow_right (by omega) (by omega))
  have hVfL : ∀ r < R, Vf r < 2 ^ L := fun r hr => lt_of_lt_of_le (hV r hr) (Nat.pow_le_pow_right (by omega) (by omega))
  have hbit_step : ∀ (b : Nat), b < 9 →
      let mb := (packLanes L R cf >>> b) &&& packLanes L R (fun _ => 1)
      (((mb <<< 32) - mb) &&& packLanes L R Vf) <<< b =
        packLanes L R (fun r => (if Nat.testBit (cf r) b then Vf r else 0) * 2 ^ b) := by
    intro b hb
    dsimp only
    have hmb : (packLanes L R cf >>> b) &&& packLanes L R (fun _ => 1) =
        packLanes L R (fun r => if Nat.testBit (cf r) b then 1 else 0) := by
      rw [packLanes_shiftRight_and (by omega) (by omega) hcfL 1 (by
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (L - b) := Nat.pow_le_pow_right (by omega) (by omega))]
      unfold packLanes; apply Finset.sum_congr rfl; intro r _
      have htb : ((cf r >>> b) &&& 1) = if Nat.testBit (cf r) b then 1 else 0 := by
        rw [Nat.testBit, Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one (cf r >>> b) with h | h <;> simp [h]
      dsimp only; rw [htb]
    rw [hmb]
    have hsub : ((packLanes L R (fun r => if Nat.testBit (cf r) b then 1 else 0)) <<< 32) -
        packLanes L R (fun r => if Nat.testBit (cf r) b then 1 else 0) =
        packLanes L R (fun r => if Nat.testBit (cf r) b then 2 ^ 32 - 1 else 0) := by
      rw [Nat.shiftLeft_eq]
      unfold packLanes
      rw [Finset.sum_mul]
      apply Nat.sub_eq_of_eq_add
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      dsimp only
      split_ifs <;> ring
    rw [hsub]
    have hmaskL : ∀ r < R, (if Nat.testBit (cf r) b then 2 ^ 32 - 1 else 0) < 2 ^ L := by
      intro r _; split_ifs
      · calc 2 ^ 32 - 1 < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      · positivity
    rw [packLanes_and (by omega) hmaskL hVfL]
    have hand_eq : packLanes L R (fun r => (if Nat.testBit (cf r) b then 2 ^ 32 - 1 else 0) &&& Vf r) =
        packLanes L R (fun r => if Nat.testBit (cf r) b then Vf r else 0) := by
      unfold packLanes; apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp hr
      dsimp only
      split_ifs
      · rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hV r hr')]
      · simp
    rw [hand_eq, Nat.shiftLeft_eq]
    unfold packLanes
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _; ring
  unfold laneDot32
  simp only [forceN_eq]
  rw [zero_add]
  have s0 := hbit_step 0 (by omega)
  have s1 := hbit_step 1 (by omega)
  have s2 := hbit_step 2 (by omega)
  have s3 := hbit_step 3 (by omega)
  have s4 := hbit_step 4 (by omega)
  have s5 := hbit_step 5 (by omega)
  have s6 := hbit_step 6 (by omega)
  have s7 := hbit_step 7 (by omega)
  have s8 := hbit_step 8 (by omega)
  dsimp only at s0 s1 s2 s3 s4 s5 s6 s7 s8
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  simp only [packLanes_add]
  unfold packLanes
  apply Finset.sum_congr rfl
  intro r hr
  have hcr : cf r < 2 ^ 9 := hc r (Finset.mem_range.mp hr)
  have hbin : cf r =
      (if Nat.testBit (cf r) 0 then 1 else 0) * 2 ^ 0 +
      (if Nat.testBit (cf r) 1 then 1 else 0) * 2 ^ 1 +
      (if Nat.testBit (cf r) 2 then 1 else 0) * 2 ^ 2 +
      (if Nat.testBit (cf r) 3 then 1 else 0) * 2 ^ 3 +
      (if Nat.testBit (cf r) 4 then 1 else 0) * 2 ^ 4 +
      (if Nat.testBit (cf r) 5 then 1 else 0) * 2 ^ 5 +
      (if Nat.testBit (cf r) 6 then 1 else 0) * 2 ^ 6 +
      (if Nat.testBit (cf r) 7 then 1 else 0) * 2 ^ 7 +
      (if Nat.testBit (cf r) 8 then 1 else 0) * 2 ^ 8 := by
    have hfin : ∀ m : Fin 512,
        m.val = (if m.val.testBit 0 then 1 else 0) * 1 + (if m.val.testBit 1 then 1 else 0) * 2 +
                (if m.val.testBit 2 then 1 else 0) * 4 + (if m.val.testBit 3 then 1 else 0) * 8 +
                (if m.val.testBit 4 then 1 else 0) * 16 + (if m.val.testBit 5 then 1 else 0) * 32 +
                (if m.val.testBit 6 then 1 else 0) * 64 + (if m.val.testBit 7 then 1 else 0) * 128 +
                (if m.val.testBit 8 then 1 else 0) * 256 := by decide +kernel
    simpa using hfin ⟨cf r, hcr⟩
  have hmul :
      (if Nat.testBit (cf r) 0 then Vf r else 0) * 2 ^ 0 +
      (if Nat.testBit (cf r) 1 then Vf r else 0) * 2 ^ 1 +
      (if Nat.testBit (cf r) 2 then Vf r else 0) * 2 ^ 2 +
      (if Nat.testBit (cf r) 3 then Vf r else 0) * 2 ^ 3 +
      (if Nat.testBit (cf r) 4 then Vf r else 0) * 2 ^ 4 +
      (if Nat.testBit (cf r) 5 then Vf r else 0) * 2 ^ 5 +
      (if Nat.testBit (cf r) 6 then Vf r else 0) * 2 ^ 6 +
      (if Nat.testBit (cf r) 7 then Vf r else 0) * 2 ^ 7 +
      (if Nat.testBit (cf r) 8 then Vf r else 0) * 2 ^ 8 = cf r * Vf r := by
    conv_rhs => rw [hbin]
    have hterm : ∀ b : Nat, (if Nat.testBit (cf r) b then Vf r else 0) * 2 ^ b =
        (if Nat.testBit (cf r) b then 1 else 0) * 2 ^ b * Vf r := by
      intro b; split_ifs <;> ring
    simp only [hterm]
    ring
  dsimp only
  rw [hmul]

end LegoMu.BitSIMD
