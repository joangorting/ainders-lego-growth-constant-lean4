/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LowerBoundGeom
public import LegoMu.BitSIMD
public import LegoMu.Limits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace LegoMu.LB

open scoped BigOperators
open LegoMu LegoMu.BitSIMD

/-! ### Balanced Binary Tree Packing (`O(R)` GMP construction = `packLanes`) -/

inductive LBTree (α : Type) where
  | leaf (v : α) : LBTree α
  | node (sz : ℕ) (l r : LBTree α) : LBTree α

namespace LBTree

def size {α : Type} : LBTree α → ℕ
  | .leaf _ => 1
  | .node _ l r => l.size + r.size

def get {α : Type} [Inhabited α] : LBTree α → ℕ → α
  | .leaf v, _ => v
  | .node _ l r, i => if i < l.size then l.get i else r.get (i - l.size)

def wellSized {α : Type} : LBTree α → Bool
  | .leaf _ => true
  | .node sz l r => (sz == l.size) && l.wellSized && r.wellSized

def pack {α : Type} (L : ℕ) (f : α → ℕ) : LBTree α → ℕ
  | .leaf v => f v
  | .node sz l r =>
    forceN (pack L f l) fun vl =>
    forceN (pack L f r) fun vr =>
    vl + (vr <<< (L * sz))

lemma pack_eq_packLanes {α : Type} [Inhabited α] (L : ℕ) (f : α → ℕ) (t : LBTree α)
    (hw : t.wellSized = true) :
    t.pack L f = packLanes L t.size (fun i => f (t.get i)) := by
  induction t with
  | leaf v =>
    simp [pack, packLanes, size, get]
  | node sz l r ihl ihr =>
    simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨⟨hsz, hwl⟩, hwr⟩ := hw
    subst hsz
    simp only [pack, forceN_eq, ihl hwl, ihr hwr, Nat.shiftLeft_eq]
    unfold packLanes
    rw [size, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hlt : i < l.size := Finset.mem_range.mp hi
      simp [get, hlt]
    · apply Finset.sum_congr rfl
      intro i _
      have hge : ¬(l.size + i < l.size) := by omega
      have hsub : l.size + i - l.size = i := by omega
      simp only [get, hge, ↓reduceIte, hsub]
      rw [show L * (l.size + i) = L * i + L * l.size by ring, pow_add]
      ring

end LBTree

/-! ### Bit-Parallel Contact Mask & Exact SIMD Bucket Evaluation -/

/-- Exact base contact mask for `bn` against `(0, 0, oc)` on an `S × S` grid with offset `off`. -/
def baseContactMask (S off : ℕ) (bn : Brick2D) (oc : Bool) : ℕ :=
  ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
    if (Brick2D.mk 0 0 oc).ov (bn.shift ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)))
    then 2 ^ (a * S + b) else 0

/-- Fast recursive kernel evaluator equal to `baseContactMask S off bn oc`. -/
def baseContactMaskFast (S off : ℕ) (bn : Brick2D) (oc : Bool) : ℕ :=
  let bc0 : Brick2D := ⟨0, 0, oc⟩
  (List.range S).foldl (fun accA (a : ℕ) =>
    (List.range S).foldl (fun accB (b : ℕ) =>
      if bc0.ov (bn.shift ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)))
      then accB ||| (1 <<< (a * S + b))
      else accB) accA) 0

lemma testBit_baseContactMask {S off : ℕ} (hS : 0 < S) (bn : Brick2D) (oc : Bool) (i : ℕ) :
    Nat.testBit (baseContactMask S off bn oc) i =
      if i < S * S then
        (Brick2D.mk 0 0 oc).ov (bn.shift ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)))
      else false := by
  have hgrid : baseContactMask S off bn oc =
      packLanes 1 (S * S) (fun k =>
        if (Brick2D.mk 0 0 oc).ov (bn.shift ((k / S : ℕ) - (off : ℤ)) ((k % S : ℕ) - (off : ℤ)))
        then 1 else 0) := by
    unfold baseContactMask packLanes
    have hbij : ∀ (M : ℕ) (g : ℕ → ℕ),
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range S, g (a * S + b) =
          ∑ k ∈ Finset.range (M * S), g k := by
      intro M g
      induction M with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, show (m + 1) * S = m * S + S by ring, Finset.sum_range_add]
    rw [← hbij S (fun k =>
      (if (Brick2D.mk 0 0 oc).ov (bn.shift ((k / S : ℕ) - (off : ℤ)) ((k % S : ℕ) - (off : ℤ)))
       then 1 else 0) * 2 ^ (1 * k))]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : b < S := Finset.mem_range.mp hb
    have hdiv : (a * S + b) / S = a := by
      rw [mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt hb', add_zero]
    have hmod : (a * S + b) % S = b := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
    simp only [hdiv, hmod, one_mul]
    split_ifs <;> simp
  rw [hgrid, testBit_packLanes (fun r _ => by split_ifs <;> omega) (by omega)]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hi : i < S * S
  · simp only [hi, ↓reduceIte]
    cases (Brick2D.mk 0 0 oc).ov (bn.shift ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ))) <;> rfl
  · simp [hi]

lemma baseContactMask_lt {S off : ℕ} (hS : 0 < S) (bn : Brick2D) (oc : Bool) :
    baseContactMask S off bn oc < 2 ^ (S * S) := by
  have h1 : baseContactMask S off bn oc =
      packLanes 1 (S * S) (fun k =>
        if (Brick2D.mk 0 0 oc).ov (bn.shift ((k / S : ℕ) - (off : ℤ)) ((k % S : ℕ) - (off : ℤ)))
        then 1 else 0) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_baseContactMask hS, testBit_packLanes (fun _ _ => by split_ifs <;> omega) (by omega)]
    simp only [Nat.div_one, Nat.mod_one]
    by_cases hi : i < S * S
    · simp only [hi, ↓reduceIte]
      cases (Brick2D.mk 0 0 oc).ov (bn.shift ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ))) <;> rfl
    · simp [hi]
  rw [h1]
  simpa using packLanes_lt (L := 1) (R := S * S) (fun _ _ => by split_ifs <;> omega)

lemma baseContactMaskFast_eq {S off : ℕ} (hS : 0 < S) (bn : Brick2D) (oc : Bool) :
    baseContactMaskFast S off bn oc = baseContactMask S off bn oc := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_baseContactMask hS]
  unfold baseContactMaskFast
  have hfold_or : ∀ (l : List ℕ) (init : ℕ) (p : ℕ → Bool) (pos : ℕ → ℕ),
      Nat.testBit (l.foldl (fun acc x => if p x then acc ||| (1 <<< pos x) else acc) init) i =
        (Nat.testBit init i || l.any (fun x => p x && (pos x == i))) := by
    intro l
    induction l with
    | nil => intro init p pos; simp
    | cons h t ih =>
      intro init p pos
      simp only [List.foldl_cons, ih, List.any_cons]
      split_ifs with hp
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : (decide (pos h ≤ i) && Nat.testBit 1 (i - pos h)) = (pos h == i) := by
          by_cases hle : pos h ≤ i
          · by_cases heq : pos h = i
            · subst heq; simp
            · have hpos : 0 < i - pos h := by omega
              have htb : Nat.testBit 1 (i - pos h) = false :=
                Nat.testBit_eq_false_of_lt (by
                  calc 1 < 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (i - pos h) := Nat.pow_le_pow_right (by omega) (by omega))
              simp [hle, htb, heq]
          · have hne : ¬(pos h = i) := by omega
            simp [hle, hne]
        rw [h1, hp]; cases Nat.testBit init i <;> simp
      · simp [hp]
  have houter : ∀ (la : List ℕ) (init : ℕ),
      Nat.testBit (la.foldl (fun accA (a : ℕ) =>
        (List.range S).foldl (fun accB (b : ℕ) =>
          if (Brick2D.mk 0 0 oc).ov (bn.shift ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)))
          then accB ||| (1 <<< (a * S + b)) else accB) accA) init) i =
      (Nat.testBit init i ||
        la.any (fun a => (List.range S).any (fun b =>
          (Brick2D.mk 0 0 oc).ov (bn.shift ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))) &&
          (a * S + b == i)))) := by
    intro la
    induction la with
    | nil => intro init; simp
    | cons a ta ih =>
      intro init
      simp only [List.foldl_cons, ih, hfold_or, List.any_cons, Bool.or_assoc]
  rw [houter, Nat.zero_testBit, Bool.false_or]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hov, hab⟩
    have hi : i < S * S := by
      have : a * S + b < S * S := by nlinarith
      omega
    have hdiv : i / S = a := by
      rw [← hab, mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt hb, add_zero]
    have hmod : i % S = b := by
      rw [← hab, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    simp [hi, hdiv, hmod, hov]
  · intro h
    by_cases hi : i < S * S
    · simp only [hi, ↓reduceIte] at h
      have ha : i / S < S := by
        rw [Nat.div_lt_iff_lt_mul hS]; exact hi
      have hb : i % S < S := Nat.mod_lt i hS
      have hab : (i / S) * S + i % S = i := by rw [mul_comm]; exact Nat.div_add_mod i S
      exact ⟨i / S, ha, i % S, hb, h, hab⟩
    · simp [hi] at h

/-- **ZERO-WRAPAROUND SHIFT THEOREM:**
Shifting `baseContactMask S off bn oc` left by `bc.x * S + bc.y` produces the EXACT
contact bitmask of `bc` against `bn` on the `S × S` grid, with ZERO Y-wraparound and ZERO overflow! -/
lemma testBit_baseContactMask_shift {S off : ℕ} (hS : S = off + 12)
    {bc bn : Brick2D}
    (hbc : 0 ≤ bc.x ∧ bc.x + bc.lx ≤ 12 ∧ 0 ≤ bc.y ∧ bc.y + bc.ly ≤ 12)
    (hbn : 0 ≤ bn.x ∧ bn.x + bn.lx ≤ (off : ℤ) + 1 ∧ 0 ≤ bn.y ∧ bn.y + bn.ly ≤ (off : ℤ) + 1)
    (i : ℕ) :
    Nat.testBit (baseContactMask S off bn bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) i =
      if i < S * S then
        bc.ov (bn.shift ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)))
      else false := by
  have hSpos : 0 < S := by omega
  rw [Nat.testBit_shiftLeft, testBit_baseContactMask hSpos]
  have hbcx : (bc.x.toNat : ℤ) = bc.x := Int.toNat_of_nonneg hbc.1
  have hbcy : (bc.y.toNat : ℤ) = bc.y := Int.toNat_of_nonneg hbc.2.2.1
  have hlx : 2 ≤ bc.lx := by unfold Brick2D.lx; cases bc.orient <;> decide
  have hly : 2 ≤ bc.ly := by unfold Brick2D.ly; cases bc.orient <;> decide
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, htb⟩
    split_ifs at htb with hlt
    · have hdiv_sub := Nat.div_add_mod (i - (bc.x.toNat * S + bc.y.toNat)) S
      have hmod_sub : (i - (bc.x.toNat * S + bc.y.toNat)) % S < S := Nat.mod_lt _ hSpos
      set a := (i - (bc.x.toNat * S + bc.y.toNat)) / S
      set b := (i - (bc.x.toNat * S + bc.y.toNat)) % S
      rw [Brick2D.ov_eq_true] at htb
      simp only [Brick2D.shift, Brick2D.lx, Brick2D.ly] at htb
      -- Algebraic miracle: `a + bc.x < S` AND `b + bc.y < S`!
      have ha_ub : a + bc.x.toNat < S := by
        have h1 : bn.x + ((a : ℤ) - (off : ℤ)) < bc.lx := by
          simpa [Brick2D.lx] using htb.2.1
        omega
      have hb_ub : b + bc.y.toNat < S := by
        have h1 : bn.y + ((b : ℤ) - (off : ℤ)) < bc.ly := by
          simpa [Brick2D.ly] using htb.2.2.2
        omega
      have hi_eq : i = (a + bc.x.toNat) * S + (b + bc.y.toNat) := by
        have : i = (i - (bc.x.toNat * S + bc.y.toNat)) + (bc.x.toNat * S + bc.y.toNat) := (Nat.sub_add_cancel hle).symm
        nlinarith
      have hi_lt : i < S * S := by nlinarith
      have hi_div : i / S = a + bc.x.toNat := by
        rw [hi_eq, mul_comm (a + bc.x.toNat) S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hb_ub, add_zero]
      have hi_mod : i % S = b + bc.y.toNat := by
        rw [hi_eq, mul_comm (a + bc.x.toNat) S, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_ub]
      simp only [hi_lt, ↓reduceIte, hi_div, hi_mod]
      rw [Brick2D.ov_shift_right, Brick2D.ov_eq_true]
      simp only [Brick2D.shift, Brick2D.lx, Brick2D.ly]
      push_cast
      rw [hbcx, hbcy]
      have hx1 : (a : ℤ) + bc.x - (off : ℤ) - bc.x = (a : ℤ) - (off : ℤ) := by ring
      have hy1 : (b : ℤ) + bc.y - (off : ℤ) - bc.y = (b : ℤ) - (off : ℤ) := by ring
      rw [hx1, hy1]
      exact htb
  · intro hr
    split_ifs at hr with hi_lt
    · rw [Brick2D.ov_shift_right, Brick2D.ov_eq_true] at hr
      simp only [Brick2D.shift] at hr
      have hu_lt : i / S < S := (Nat.div_lt_iff_lt_mul hSpos).mpr hi_lt
      have hv_lt : i % S < S := Nat.mod_lt i hSpos
      -- Since `bc` overlaps shifted `bn`, we MUST have `bc.x.toNat ≤ i / S` AND `bc.y.toNat ≤ i % S`!
      have hx_le : bc.x.toNat ≤ i / S := by
        have : (0 : ℤ) < bn.x + (((i / S : ℕ) : ℤ) - (off : ℤ) - bc.x) + bn.lx := hr.1
        omega
      have hy_le : bc.y.toNat ≤ i % S := by
        have : (0 : ℤ) < bn.y + (((i % S : ℕ) : ℤ) - (off : ℤ) - bc.y) + bn.ly := hr.2.2.1
        omega
      have hi_eq : i = (i / S) * S + i % S := by rw [mul_comm]; exact (Nat.div_add_mod i S).symm
      have hsub_eq : i - (bc.x.toNat * S + bc.y.toNat) = (i / S - bc.x.toNat) * S + (i % S - bc.y.toNat) := by
        have h1 : bc.x.toNat * S ≤ (i / S) * S := Nat.mul_le_mul_right S hx_le
        have h2 : (i / S - bc.x.toNat) * S = (i / S) * S - bc.x.toNat * S := Nat.sub_mul _ _ _
        omega
      have hle : bc.x.toNat * S + bc.y.toNat ≤ i := by
        have h1 : bc.x.toNat * S ≤ (i / S) * S := Nat.mul_le_mul_right S hx_le
        omega
      have hsub_lt : i - (bc.x.toNat * S + bc.y.toNat) < S * S := by omega
      have hsub_y_lt : i % S - bc.y.toNat < S := by omega
      have hsub_div : (i - (bc.x.toNat * S + bc.y.toNat)) / S = i / S - bc.x.toNat := by
        rw [hsub_eq, mul_comm _ S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hsub_y_lt, add_zero]
      have hsub_mod : (i - (bc.x.toNat * S + bc.y.toNat)) % S = i % S - bc.y.toNat := by
        rw [hsub_eq, mul_comm _ S, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_y_lt]
      refine ⟨hle, ?_⟩
      simp only [hsub_lt, ↓reduceIte, hsub_div, hsub_mod]
      rw [Brick2D.ov_eq_true]
      simp only [Brick2D.shift]
      have hcastx : ((i / S - bc.x.toNat : ℕ) : ℤ) = (i / S : ℕ) - bc.x := by
        rw [Nat.cast_sub hx_le, hbcx]
      have hcasty : ((i % S - bc.y.toNat : ℕ) : ℤ) = (i % S : ℕ) - bc.y := by
        rw [Nat.cast_sub hy_le, hbcy]
      rw [hcastx, hcasty]
      have hx_eq : ((i / S : ℕ) : ℤ) - bc.x - (off : ℤ) = ((i / S : ℕ) : ℤ) - (off : ℤ) - bc.x := by ring
      have hy_eq : ((i % S : ℕ) : ℤ) - bc.y - (off : ℤ) = ((i % S : ℕ) : ℤ) - (off : ℤ) - bc.y := by ring
      rw [hx_eq, hy_eq]
      exact hr

lemma baseContactMask_shift_lt {S off L : ℕ} (hS : S = off + 12) (hSL : S * S ≤ L)
    {bc bn : Brick2D}
    (hbc : 0 ≤ bc.x ∧ bc.x + bc.lx ≤ 12 ∧ 0 ≤ bc.y ∧ bc.y + bc.ly ≤ 12)
    (hbn : 0 ≤ bn.x ∧ bn.x + bn.lx ≤ (off : ℤ) + 1 ∧ 0 ≤ bn.y ∧ bn.y + bn.ly ≤ (off : ℤ) + 1) :
    (baseContactMask S off bn bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) < 2 ^ L := by
  by_contra hge
  push Not at hge
  have hlt_all : ∀ i ≥ L, Nat.testBit (baseContactMask S off bn bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) i = false := by
    intro i hi
    rw [testBit_baseContactMask_shift hS hbc hbn]
    have : ¬(i < S * S) := by omega
    simp [this]
  have hlt : (baseContactMask S off bn bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) < 2 ^ L := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    exact hlt_all i hi
  omega

/-- Shifting a packed `Nat` vector left by `sh` distributes into each lane when every shifted lane `< 2^L`! -/
lemma packLanes_shiftLeft_eq {L R sh : ℕ} {f : ℕ → ℕ} :
    (packLanes L R f <<< sh) = packLanes L R (fun r => f r <<< sh) := by
  simp only [Nat.shiftLeft_eq]
  unfold packLanes
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _; ring

/-- Bitwise OR of two packed vectors equals lane-wise bitwise OR. -/
lemma packLanes_or {L R : ℕ} {f g : ℕ → ℕ} (hL : 0 < L)
    (hf : ∀ r < R, f r < 2 ^ L) (hg : ∀ r < R, g r < 2 ^ L) :
    (packLanes L R f ||| packLanes L R g) = packLanes L R (fun r => f r ||| g r) := by
  have hfg : ∀ r < R, (f r ||| g r) < 2 ^ L := fun r hr => Nat.or_lt_two_pow (hf r hr) (hg r hr)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, testBit_packLanes hf hL, testBit_packLanes hg hL, testBit_packLanes hfg hL]
  split_ifs
  · rw [Nat.testBit_or]
  · rfl

/-- Bitwise XOR of two packed vectors equals lane-wise bitwise XOR. -/
lemma packLanes_xor {L R : ℕ} {f g : ℕ → ℕ} (hL : 0 < L)
    (hf : ∀ r < R, f r < 2 ^ L) (hg : ∀ r < R, g r < 2 ^ L) :
    (packLanes L R f ^^^ packLanes L R g) = packLanes L R (fun r => f r ^^^ g r) := by
  have hfg : ∀ r < R, (f r ^^^ g r) < 2 ^ L := fun r hr => Nat.xor_lt_two_pow (hf r hr) (hg r hr)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_packLanes hf hL, testBit_packLanes hg hL, testBit_packLanes hfg hL]
  split_ifs
  · rw [Nat.testBit_xor]
  · rfl

/-- Zero-padding `packLanes L R f` up to `R_pad ≥ R` leaves the integer value unchanged! -/
lemma packLanes_pad {L R R_pad : ℕ} (hR : R ≤ R_pad) (f : ℕ → ℕ) :
    packLanes L R f = packLanes L R_pad (fun r => if r < R then f r else 0) := by
  unfold packLanes
  rw [← Finset.sum_subset (Finset.range_mono hR)]
  · apply Finset.sum_congr rfl
    intro r hr; simp [Finset.mem_range.mp hr]
  · intro r _ hnot
    simp [Finset.mem_range.not.mp hnot]

/-! ### Bucket Structure & Exact SIMD Row Evaluator -/

/-- A raw shape entry in a bucket: the normalized shape `L` (of fixed cardinality `k`)
together with its 32-bit positive integer weights `w : Fin 5 → ℕ` (indexed by partition `pi`). -/
structure RawEntry where
  shape : List Brick2D
  w0 : ℕ
  w1 : ℕ := 0
  w2 : ℕ := 0
  w3 : ℕ := 0
  w4 : ℕ := 0

def RawEntry.weight (e : RawEntry) (pi : ℕ) : ℕ :=
  match pi with
  | 0 => e.w0
  | 1 => e.w1
  | 2 => e.w2
  | 3 => e.w3
  | _ => e.w4

instance : Inhabited RawEntry := ⟨{ shape := [], w0 := 0 }⟩

/-- Pre-built SIMD bit-tables for a bucket of `R ≤ 2^d` shapes of fixed cardinality `kn ∈ {1,2,3}`. -/
structure BucketTables where
  kn : ℕ
  L : ℕ        -- 512 (k=1,3) or 1024 (k=2)
  S : ℕ        -- 21 (k=1,3) or 23 (k=2)
  off : ℕ      -- 9 (k=1,3) or 11 (k=2)
  dPow : ℕ     -- R ≤ 2^dPow
  T00 : ℕ
  T01 : ℕ
  T10 : ℕ
  T11 : ℕ
  T20 : ℕ
  T21 : ℕ
  V0 : ℕ
  V1 : ℕ
  V2 : ℕ
  V3 : ℕ
  V4 : ℕ
  m1 : ℕ
  m2 : ℕ
  m4 : ℕ
  m8 : ℕ
  m16 : ℕ
  m32 : ℕ
  m64 : ℕ
  m128 : ℕ
  m256 : ℕ
  m512 : ℕ
  lsb : ℕ

/-- Build `BucketTables` from a `LBTree RawEntry` in `O(R)` bit ops! -/
def buildBucketTables (kn L S off dPow : ℕ) (t : LBTree RawEntry) : BucketTables :=
  let getB (j : ℕ) (oc : Bool) (e : RawEntry) : ℕ :=
    match e.shape[j]? with
    | some b => baseContactMaskFast S off b oc
    | none => 0
  { kn := kn, L := L, S := S, off := off, dPow := dPow
    T00 := t.pack L (getB 0 false)
    T01 := t.pack L (getB 0 true)
    T10 := if kn ≥ 2 then t.pack L (getB 1 false) else 0
    T11 := if kn ≥ 2 then t.pack L (getB 1 true) else 0
    T20 := if kn ≥ 3 then t.pack L (getB 2 false) else 0
    T21 := if kn ≥ 3 then t.pack L (getB 2 true) else 0
    V0 := t.pack L (fun e => e.w0)
    V1 := if kn ≥ 2 then t.pack L (fun e => e.w1) else 0
    V2 := if kn ≥ 3 then t.pack L (fun e => e.w2) else 0
    V3 := if kn ≥ 3 then t.pack L (fun e => e.w3) else 0
    V4 := if kn ≥ 3 then t.pack L (fun e => e.w4) else 0
    m1   := repMask (2 ^ 1 - 1) 2 (dPow + (if L == 512 then 8 else 9))
    m2   := repMask (2 ^ 2 - 1) 4 (dPow + (if L == 512 then 7 else 8))
    m4   := repMask (2 ^ 4 - 1) 8 (dPow + (if L == 512 then 6 else 7))
    m8   := repMask (2 ^ 8 - 1) 16 (dPow + (if L == 512 then 5 else 6))
    m16  := repMask (2 ^ 16 - 1) 32 (dPow + (if L == 512 then 4 else 5))
    m32  := repMask (2 ^ 32 - 1) 64 (dPow + (if L == 512 then 3 else 4))
    m64  := repMask (2 ^ 64 - 1) 128 (dPow + (if L == 512 then 2 else 3))
    m128 := repMask (2 ^ 128 - 1) 256 (dPow + (if L == 512 then 1 else 2))
    m256 := repMask (2 ^ 256 - 1) 512 (dPow + (if L == 512 then 0 else 1))
    m512 := if L == 512 then 0 else repMask (2 ^ 512 - 1) 1024 dPow
    lsb  := repMask 1 L dPow }

def BucketTables.getT (tb : BucketTables) (j : ℕ) (oc : Bool) : ℕ :=
  match j, oc with
  | 0, false => tb.T00
  | 0, true  => tb.T01
  | 1, false => tb.T10
  | 1, true  => tb.T11
  | 2, false => tb.T20
  | 2, true  => tb.T21
  | _, _     => 0

def BucketTables.swarPop (tb : BucketTables) (x : ℕ) : ℕ :=
  if tb.L == 512 then
    swar512 tb.m1 tb.m2 tb.m4 tb.m8 tb.m16 tb.m32 tb.m64 tb.m128 tb.m256 x
  else
    swar1024 tb.m1 tb.m2 tb.m4 tb.m8 tb.m16 tb.m32 tb.m64 tb.m128 tb.m256 tb.m512 x

/-- Exact bit-parallel SIMD evaluation of one row `(Bc, pc)` against one bucket `tb`! -/
def evalBucketSIMD (tb : BucketTables) (Bc : List Brick2D) (pc : ℕ) : ℕ :=
  let kc := Bc.length
  let nb := numBlocks kc pc
  -- Compute KB[b][j] = OR_{i : partBlock kc pc i = b} (T[j, Bc[i].orient] <<< (Bc[i].x * S + Bc[i].y))
  let getKB (b j : ℕ) : ℕ :=
    (List.range kc).foldl (fun acc i =>
      if partBlock kc pc i == b then
        match Bc[i]? with
        | some bc => acc ||| (tb.getT j bc.orient <<< (bc.x.toNat * tb.S + bc.y.toNat))
        | none => acc
      else acc) 0
  let getV (kn : ℕ) : ℕ :=
    let blockMask (b : ℕ) : ℕ :=
      if kn == 1 then getKB b 0
      else if kn == 2 then getKB b 0 ||| getKB b 1
      else getKB b 0 ||| getKB b 1 ||| getKB b 2
    if nb == 1 then blockMask 0
    else if nb == 2 then blockMask 0 &&& blockMask 1
    else blockMask 0 &&& blockMask 1 &&& blockMask 2
  let popDot (Vmask mask : ℕ) : ℕ :=
    if mask == 0 then 0
    else forceN (tb.swarPop mask) fun c => laneDot32 tb.lsb Vmask c
  if tb.kn == 1 then
    forceN (getV 1) fun v =>
    (popDot tb.V0 v) % (2 ^ tb.L - 1)
  else if tb.kn == 2 then
    forceN (getKB 0 0) fun k00 => forceN (getKB 0 1) fun k01 =>
    forceN (if nb ≥ 2 then getKB 1 0 else 0) fun k10 =>
    forceN (if nb ≥ 2 then getKB 1 1 else 0) fun k11 =>
    forceN (if nb ≥ 3 then getKB 2 0 else 0) fun k20 =>
    forceN (if nb ≥ 3 then getKB 2 1 else 0) fun k21 =>
    let v0 := k00 ||| k01
    let v := if nb == 1 then v0 else if nb == 2 then v0 &&& (k10 ||| k11)
             else v0 &&& (k10 ||| k11) &&& (k20 ||| k21)
    forceN v fun v =>
    let a01 := (k00 &&& k01) ||| (k10 &&& k11) ||| (k20 &&& k21)
    forceN (v &&& a01) fun p0 =>
    forceN (v ^^^ p0) fun p1 =>
    (popDot tb.V0 p0 + popDot tb.V1 p1) % (2 ^ tb.L - 1)
  else
    forceN (getKB 0 0) fun k00 => forceN (getKB 0 1) fun k01 => forceN (getKB 0 2) fun k02 =>
    forceN (if nb ≥ 2 then getKB 1 0 else 0) fun k10 =>
    forceN (if nb ≥ 2 then getKB 1 1 else 0) fun k11 =>
    forceN (if nb ≥ 2 then getKB 1 2 else 0) fun k12 =>
    forceN (if nb ≥ 3 then getKB 2 0 else 0) fun k20 =>
    forceN (if nb ≥ 3 then getKB 2 1 else 0) fun k21 =>
    forceN (if nb ≥ 3 then getKB 2 2 else 0) fun k22 =>
    let v0 := k00 ||| k01 ||| k02
    let v := if nb == 1 then v0 else if nb == 2 then v0 &&& (k10 ||| k11 ||| k12)
             else v0 &&& (k10 ||| k11 ||| k12) &&& (k20 ||| k21 ||| k22)
    forceN v fun v =>
    forceN ((k00 &&& k01) ||| (k10 &&& k11) ||| (k20 &&& k21)) fun a01 =>
    forceN ((k00 &&& k02) ||| (k10 &&& k12) ||| (k20 &&& k22)) fun a02 =>
    forceN ((k01 &&& k02) ||| (k11 &&& k12) ||| (k21 &&& k22)) fun a12 =>
    forceN ((a01 &&& a02) ||| (a01 &&& a12) ||| (a02 &&& a12)) fun maj =>
    forceN (v &&& maj) fun p0 =>
    forceN (v ^^^ p0) fun rem =>
    forceN (rem &&& a01) fun p1 =>
    forceN (rem &&& a02) fun p2 =>
    forceN (rem &&& a12) fun p3 =>
    forceN (rem ^^^ (p1 ||| p2 ||| p3)) fun p4 =>
    (popDot tb.V0 p0 + popDot tb.V1 p1 + popDot tb.V2 p2 + popDot tb.V3 p3 + popDot tb.V4 p4) % (2 ^ tb.L - 1)

/-- Combinatorial transition sum of `(Bc, pc)` into a bucket tree `t` on the `S × S` grid. -/
def bucketCombSum (S off : ℕ) (t : LBTree RawEntry) (Bc : List Brick2D) (pc : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t.size,
    ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
      let ux : ℤ := (a : ℤ) - (off : ℤ)
      let uy : ℤ := (b : ℤ) - (off : ℤ)
      if transValid Bc pc (t.get r).shape ux uy then
        (t.get r).weight (transNextPart Bc pc (t.get r).shape ux uy)
      else 0

/-- Helper: lane-wise contact mask of `Bc` block `b` against raw shape `Bn` brick `j`. -/
def laneKB (S off : ℕ) (Bc : List Brick2D) (pc : ℕ) (Bn : List Brick2D) (b j : ℕ) : ℕ :=
  ∑ a ∈ Finset.range S, ∑ c ∈ Finset.range S,
    if hitBlock Bc pc Bn ((a : ℤ) - (off : ℤ)) ((c : ℤ) - (off : ℤ)) b j
    then 2 ^ (a * S + c) else 0

lemma testBit_laneKB {S off : ℕ} (hS : 0 < S) (Bc : List Brick2D) (pc : ℕ) (Bn : List Brick2D) (b j i : ℕ) :
    Nat.testBit (laneKB S off Bc pc Bn b j) i =
      if i < S * S then
        hitBlock Bc pc Bn ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) b j
      else false := by
  have hgrid : laneKB S off Bc pc Bn b j =
      packLanes 1 (S * S) (fun k =>
        if hitBlock Bc pc Bn ((k / S : ℕ) - (off : ℤ)) ((k % S : ℕ) - (off : ℤ)) b j
        then 1 else 0) := by
    unfold laneKB packLanes
    have hbij : ∀ (M : ℕ) (g : ℕ → ℕ),
        ∑ a ∈ Finset.range M, ∑ c ∈ Finset.range S, g (a * S + c) =
          ∑ k ∈ Finset.range (M * S), g k := by
      intro M g; induction M with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm, show (m + 1) * S = m * S + S by ring, Finset.sum_range_add]
    rw [← hbij S]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c hc
    have hc' : c < S := Finset.mem_range.mp hc
    have hdiv : (a * S + c) / S = a := by rw [mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt hc', add_zero]
    have hmod : (a * S + c) % S = c := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
    simp only [hdiv, hmod, one_mul]; split_ifs <;> simp
  rw [hgrid, testBit_packLanes (fun _ _ => by split_ifs <;> omega) (by omega)]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hi : i < S * S
  · simp only [hi, ↓reduceIte]
    cases hitBlock Bc pc Bn ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) b j <;> rfl
  · simp [hi]

lemma laneKB_lt {S off L : ℕ} (hS : 0 < S) (hSL : S * S ≤ L)
    (Bc : List Brick2D) (pc : ℕ) (Bn : List Brick2D) (b j : ℕ) :
    laneKB S off Bc pc Bn b j < 2 ^ L := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_laneKB hS]
  have : ¬(i < S * S) := by omega
  simp [this]

set_option exponentiation.threshold 1024 in
set_option maxHeartbeats 800000 in
/-- **MASTER SIMD SOUNDNESS THEOREM:**
`evalBucketSIMD (buildBucketTables kn L S off dPow t) Bc pc = bucketCombSum S off t Bc pc`! -/
theorem evalBucketSIMD_eq_combSum {kn L S off dPow : ℕ} {t : LBTree RawEntry}
    (ht_ws : t.wellSized = true)
    (hkn : kn = 1 ∨ kn = 2 ∨ kn = 3)
    (hL : (L = 512 ∧ S = 21 ∧ off = 9) ∨ (L = 1024 ∧ S = 23 ∧ off = 11))
    (hR_le : t.size ≤ 2 ^ dPow)
    (hR_bound : t.size ≤ 32768)
    (ht_valid : ∀ r < t.size,
      (t.get r).shape.length = kn ∧
      (∀ b ∈ (t.get r).shape, 0 ≤ b.x ∧ b.x + b.lx ≤ (off : ℤ) + 1 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ (off : ℤ) + 1) ∧
      (∀ pi < numParts kn, (t.get r).weight pi < 2 ^ 32))
    {Bc : List Brick2D} {pc : ℕ}
    (hkc : 1 ≤ Bc.length ∧ Bc.length ≤ 3) (hpc : pc < numParts Bc.length)
    (hBc : ∀ b ∈ Bc, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12)
    -- For `k_n = 2` (`S = 23, S^2 = 529`), every single 2-brick shape touches `Bc` in `< 512` offsets
    -- (in fact at most `2 * 3 * 25 = 150 < 512` offsets!).
    (hpop_lt : ∀ r < t.size, ∀ pi < numParts kn,
      (∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == pi)
        then 1 else 0) < 2 ^ 9) :
    evalBucketSIMD (buildBucketTables kn L S off dPow t) Bc pc = bucketCombSum S off t Bc pc := by
  set tb := buildBucketTables kn L S off dPow t
  set R := t.size
  set R2 := 2 ^ dPow
  have hS_eq : S = off + 12 := by rcases hL with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega
  have hSpos : 0 < S := by omega
  have hSL : S * S ≤ L := by rcases hL with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  have hLpos : 0 < L := by rcases hL with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
  have hL48 : 48 ≤ L := by rcases hL with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
  -- 1. Show `tb.getT j oc = packLanes L R (fun r => baseContactMask S off (t.get r).shape[j] oc)` for `j < kn`
  have hgetT : ∀ (j : ℕ) (hj : j < kn) (oc : Bool),
      tb.getT j oc = packLanes L R (fun r =>
        match (t.get r).shape[j]? with
        | some b => baseContactMask S off b oc
        | none => 0) := by
    intro j hj oc
    have hEqPack : t.pack L (fun e => match e.shape[j]? with | some b => baseContactMaskFast S off b oc | none => 0) =
        packLanes L R (fun r => match (t.get r).shape[j]? with | some b => baseContactMask S off b oc | none => 0) := by
      rw [LBTree.pack_eq_packLanes L _ t ht_ws]
      unfold packLanes; apply Finset.sum_congr rfl; intro r _
      dsimp only
      cases (t.get r).shape[j]? with
      | none => rfl
      | some b => dsimp only; rw [baseContactMaskFast_eq hSpos]
    rcases hkn with rfl | rfl | rfl
    · have : j = 0 := by omega
      subst this; cases oc <;> simpa [tb, buildBucketTables, BucketTables.getT] using hEqPack
    · interval_cases j <;> cases oc <;> simpa [tb, buildBucketTables, BucketTables.getT] using hEqPack
    · interval_cases j <;> cases oc <;> simpa [tb, buildBucketTables, BucketTables.getT] using hEqPack
  -- 2. Show `getKB b j` equals `packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape b j)`!
  have hgetKB : ∀ (b j : ℕ) (hj : j < kn),
      (List.range Bc.length).foldl (fun acc i =>
        if partBlock Bc.length pc i == b then
          match Bc[i]? with
          | some bc => acc ||| (tb.getT j bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
          | none => acc
        else acc) 0 =
      packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape b j) := by
    intro b j hj
    have hstep_pack : ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < Bc.length),
        l.foldl (fun acc i =>
          if partBlock Bc.length pc i == b then
            match Bc[i]? with
            | some bc => acc ||| (tb.getT j bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
            | none => acc
          else acc) 0 =
        packLanes L R (fun r =>
          l.foldl (fun acc i =>
            if partBlock Bc.length pc i == b then
              match Bc[i]?, (t.get r).shape[j]? with
              | some bc, some bn => acc ||| (baseContactMask S off bn bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
              | _, _ => acc
            else acc) 0) := by
      -- Prove generalized with arbitrary initial packed vector `init`!
      have hgen : ∀ (l : List ℕ) (initF : ℕ → ℕ),
          (∀ r < R, initF r < 2 ^ L) → (∀ i ∈ l, i < Bc.length) →
          l.foldl (fun acc i =>
            if partBlock Bc.length pc i == b then
              match Bc[i]? with
              | some bc => acc ||| (tb.getT j bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
              | none => acc
            else acc) (packLanes L R initF) =
          packLanes L R (fun r =>
            l.foldl (fun acc i =>
              if partBlock Bc.length pc i == b then
                match Bc[i]?, (t.get r).shape[j]? with
                | some bc, some bn => acc ||| (baseContactMask S off bn bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
                | _, _ => acc
              else acc) (initF r)) := by
        intro l
        induction l with
        | nil => intro initF _ _; simp
        | cons idx tl ih =>
          intro initF hinit hl
          have hidx : idx < Bc.length := hl idx (List.mem_cons_self)
          have htl : ∀ i ∈ tl, i < Bc.length := fun i hi => hl i (List.mem_cons_of_mem _ hi)
          simp only [List.foldl_cons]
          by_cases hpb : partBlock Bc.length pc idx == b
          · simp only [hpb, ↓reduceIte, List.getElem?_eq_getElem hidx]
            rw [hgetT j hj Bc[idx].orient, packLanes_shiftLeft_eq]
            have hsh_lt : ∀ r < R, (match (t.get r).shape[j]? with | some bn => baseContactMask S off bn Bc[idx].orient | none => 0) <<<
                (Bc[idx].x.toNat * S + Bc[idx].y.toNat) < 2 ^ L := by
              intro r hr
              have hlen : (t.get r).shape.length = kn := (ht_valid r hr).1
              have hjr : j < (t.get r).shape.length := by omega
              rw [List.getElem?_eq_getElem hjr]
              exact baseContactMask_shift_lt hS_eq hSL (hBc _ (List.getElem_mem hidx))
                ((ht_valid r hr).2.1 _ (List.getElem_mem hjr))
            rw [packLanes_or hLpos hinit hsh_lt]
            have hnext_lt : ∀ r < R, (initF r ||| (match (t.get r).shape[j]? with | some bn => baseContactMask S off bn Bc[idx].orient | none => 0) <<<
                (Bc[idx].x.toNat * S + Bc[idx].y.toNat)) < 2 ^ L :=
              fun r hr => Nat.or_lt_two_pow (hinit r hr) (hsh_lt r hr)
            have heq_f : (fun r => initF r ||| (match (t.get r).shape[j]? with | some bn => baseContactMask S off bn Bc[idx].orient | none => 0) <<<
                (Bc[idx].x.toNat * S + Bc[idx].y.toNat)) =
              (fun r => match (t.get r).shape[j]? with
                | some bn => initF r ||| (baseContactMask S off bn Bc[idx].orient <<< (Bc[idx].x.toNat * S + Bc[idx].y.toNat))
                | none => initF r) := by
              funext r; cases (t.get r).shape[j]? <;> simp
            have hnext_lt' : ∀ r < R, (match (t.get r).shape[j]? with
                | some bn => initF r ||| (baseContactMask S off bn Bc[idx].orient <<< (Bc[idx].x.toNat * S + Bc[idx].y.toNat))
                | none => initF r) < 2 ^ L := fun r hr => by
              rw [← congrFun heq_f r]; exact hnext_lt r hr
            rw [heq_f, ih _ hnext_lt' htl]
            unfold packLanes; apply Finset.sum_congr rfl; intro r _; congr 1; dsimp only
            cases (t.get r).shape[j]? <;> rfl
          · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
            exact ih initF hinit htl
      intro l hl
      have h0 : (0 : ℕ) = packLanes L R (fun _ => 0) := by simp [packLanes]
      conv_lhs => rw [h0]
      exact hgen l (fun _ => 0) (fun _ _ => by positivity) hl
    rw [hstep_pack (List.range Bc.length) (fun i hi => List.mem_range.mp hi)]
    unfold packLanes; apply Finset.sum_congr rfl; intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    congr 1
    apply Nat.eq_of_testBit_eq; intro bit
    rw [testBit_laneKB hSpos]
    have hfold_tb : ∀ (l : List ℕ) (init : ℕ),
        (∀ i ∈ l, i < Bc.length) →
        Nat.testBit (l.foldl (fun acc i =>
          if partBlock Bc.length pc i == b then
            match Bc[i]?, (t.get r).shape[j]? with
            | some bc, some bn => acc ||| (baseContactMask S off bn bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
            | _, _ => acc
          else acc) init) bit =
        (Nat.testBit init bit ||
          if bit < S * S then
            l.any (fun i =>
              (partBlock Bc.length pc i == b) &&
              match Bc[i]?, (t.get r).shape[j]? with
              | some bc, some bn => bc.ov (bn.shift ((bit / S : ℕ) - (off : ℤ)) ((bit % S : ℕ) - (off : ℤ)))
              | _, _ => false)
          else false) := by
      intro l
      induction l with
      | nil => intro init _; split_ifs <;> simp
      | cons idx tl ih =>
        intro init hl
        have hidx : idx < Bc.length := hl idx (List.mem_cons_self)
        have htl : ∀ i ∈ tl, i < Bc.length := fun i hi => hl i (List.mem_cons_of_mem _ hi)
        simp only [List.foldl_cons, ih _ htl]
        by_cases hpb : partBlock Bc.length pc idx == b
        · have hjr : j < (t.get r).shape.length := by have := (ht_valid r hr').1; omega
          simp only [hpb, ↓reduceIte, List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hjr,
            Nat.testBit_or, testBit_baseContactMask_shift hS_eq (hBc _ (List.getElem_mem hidx))
              ((ht_valid r hr').2.1 _ (List.getElem_mem hjr))]
          by_cases hbit : bit < S * S <;> simp [hbit, Bool.or_assoc, hpb, List.getElem?_eq_getElem hidx]
        · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
          by_cases hbit : bit < S * S <;> simp [hbit, hpb]
    rw [hfold_tb (List.range Bc.length) 0 (fun i hi => List.mem_range.mp hi), Nat.zero_testBit, Bool.false_or]
    split_ifs <;> rfl
  -- 3. Generic helper: `popDot (packLanes L R Vf) (packLanes L R maskF) = packLanes L R (fun r => bitPop (maskF r) 0 L * Vf r)`!
  have hpopDot_spec : ∀ (Vf maskF : ℕ → ℕ),
      (∀ r < R, Vf r < 2 ^ 32) →
      (∀ r < R, maskF r < 2 ^ L) →
      (∀ r < R, bitPop (maskF r) 0 L < 2 ^ 9) →
      (if packLanes L R maskF == 0 then 0
       else laneDot32 tb.lsb (packLanes L R Vf) (tb.swarPop (packLanes L R maskF))) =
      packLanes L R (fun r => bitPop (maskF r) 0 L * Vf r) := by
    intro Vf maskF hVf hmaskF hbp_lt
    by_cases hz : packLanes L R maskF = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      have hmz : ∀ r < R, maskF r = 0 := by
        intro r hr
        have hle : maskF r * 2 ^ (L * r) ≤ packLanes L R maskF :=
          Finset.single_le_sum (f := fun r => maskF r * 2 ^ (L * r)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
        have hpos : 0 < 2 ^ (L * r) := by positivity
        nlinarith
      symm; unfold packLanes
      apply Finset.sum_eq_zero; intro r hr
      dsimp only
      rw [hmz r (Finset.mem_range.mp hr)]
      simp [bitPop]
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      let mfP (r : ℕ) : ℕ := if r < R then maskF r else 0
      let vfP (r : ℕ) : ℕ := if r < R then Vf r else 0
      have hmp_lt : ∀ r < R2, mfP r < 2 ^ L := fun r _ => by dsimp [mfP]; split_ifs with h; exact hmaskF r h; positivity
      have hvp_lt : ∀ r < R2, vfP r < 2 ^ 32 := fun r _ => by dsimp [vfP]; split_ifs with h; exact hVf r h; positivity
      have hbp_p : ∀ r < R2, bitPop (mfP r) 0 L < 2 ^ 9 := fun r _ => by
        dsimp [mfP]; split_ifs with h
        · exact hbp_lt r h
        · simp [bitPop]
      have hpack_m : packLanes L R maskF = packLanes L R2 mfP := packLanes_pad hR_le maskF
      have hpack_v : packLanes L R Vf = packLanes L R2 vfP := packLanes_pad hR_le Vf
      have hlsb_eq : tb.lsb = packLanes L R2 (fun _ => 1) := by
        dsimp [tb, buildBucketTables]
        exact repMask_eq_packLanes (by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)) hLpos
      have hswar_eq : tb.swarPop (packLanes L R2 mfP) = packLanes L R2 (fun r => bitPop (mfP r) 0 L) := by
        have hx_lt : packLanes L R2 mfP < 2 ^ (L * R2) := packLanes_lt hmp_lt
        have hbp_lane : ∀ r < R2, bitPop (packLanes L R2 mfP) (L * r) L = bitPop (mfP r) 0 L := by
          intro r hr
          unfold bitPop
          apply Finset.sum_congr rfl; intro i hi
          have hi' : i < L := Finset.mem_range.mp hi
          rw [testBit_packLanes hmp_lt hLpos]
          have hdiv : (L * r + i) / L = r := by rw [Nat.mul_add_div hLpos, Nat.div_eq_of_lt hi', add_zero]
          have hmod : (L * r + i) % L = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
          simp [hdiv, hmod, hr]
        have hrm : ∀ (k w sh c : ℕ) (hk : k < w) (hw : 0 < w) (hc : c = 2 ^ sh),
            repMask (2 ^ k - 1) w (dPow + sh) = packLanes w (c * R2) (fun _ => 2 ^ k - 1) := by
          intro k w sh c hk hw hc
          rw [repMask_eq_packLanes (by
            have : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
            omega) hw, pow_add, mul_comm (2 ^ dPow) (2 ^ sh), ← hc]
        have hrm0 : ∀ (k w : ℕ) (hk : k < w) (hw : 0 < w),
            repMask (2 ^ k - 1) w dPow = packLanes w R2 (fun _ => 2 ^ k - 1) := by
          intro k w hk hw
          exact repMask_eq_packLanes (by
            have : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
            omega) hw
        rcases hL with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · unfold BucketTables.swarPop
          simp only [show tb.L = 512 from rfl, beq_self_eq_true, ↓reduceIte]
          rw [
              show tb.m1 = repMask (2 ^ 1 - 1) 2 (dPow + 8) from rfl,
              show tb.m2 = repMask (2 ^ 2 - 1) 4 (dPow + 7) from rfl,
              show tb.m4 = repMask (2 ^ 4 - 1) 8 (dPow + 6) from rfl,
              show tb.m8 = repMask (2 ^ 8 - 1) 16 (dPow + 5) from rfl,
              show tb.m16 = repMask (2 ^ 16 - 1) 32 (dPow + 4) from rfl,
              show tb.m32 = repMask (2 ^ 32 - 1) 64 (dPow + 3) from rfl,
              show tb.m64 = repMask (2 ^ 64 - 1) 128 (dPow + 2) from rfl,
              show tb.m128 = repMask (2 ^ 128 - 1) 256 (dPow + 1) from rfl,
              show tb.m256 = repMask (2 ^ 256 - 1) 512 dPow from rfl,
              hrm 1 2 8 256 (by omega) (by omega) rfl,
              hrm 2 4 7 128 (by omega) (by omega) rfl,
              hrm 4 8 6 64 (by omega) (by omega) rfl,
              hrm 8 16 5 32 (by omega) (by omega) rfl,
              hrm 16 32 4 16 (by omega) (by omega) rfl,
              hrm 32 64 3 8 (by omega) (by omega) rfl,
              hrm 64 128 2 4 (by omega) (by omega) rfl,
              hrm 128 256 1 2 (by omega) (by omega) rfl,
              hrm0 256 512 (by omega) (by omega),
              swar512_spec hx_lt]
          exact Finset.sum_congr rfl (fun r hr => by dsimp only; rw [hbp_lane r (Finset.mem_range.mp hr)])
        · unfold BucketTables.swarPop
          simp only [show tb.L = 1024 from rfl, show (1024 == 512) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          rw [
              show tb.m1 = repMask (2 ^ 1 - 1) 2 (dPow + 9) from rfl,
              show tb.m2 = repMask (2 ^ 2 - 1) 4 (dPow + 8) from rfl,
              show tb.m4 = repMask (2 ^ 4 - 1) 8 (dPow + 7) from rfl,
              show tb.m8 = repMask (2 ^ 8 - 1) 16 (dPow + 6) from rfl,
              show tb.m16 = repMask (2 ^ 16 - 1) 32 (dPow + 5) from rfl,
              show tb.m32 = repMask (2 ^ 32 - 1) 64 (dPow + 4) from rfl,
              show tb.m64 = repMask (2 ^ 64 - 1) 128 (dPow + 3) from rfl,
              show tb.m128 = repMask (2 ^ 128 - 1) 256 (dPow + 2) from rfl,
              show tb.m256 = repMask (2 ^ 256 - 1) 512 (dPow + 1) from rfl,
              show tb.m512 = repMask (2 ^ 512 - 1) 1024 dPow from rfl,
              hrm 1 2 9 512 (by omega) (by omega) rfl,
              hrm 2 4 8 256 (by omega) (by omega) rfl,
              hrm 4 8 7 128 (by omega) (by omega) rfl,
              hrm 8 16 6 64 (by omega) (by omega) rfl,
              hrm 16 32 5 32 (by omega) (by omega) rfl,
              hrm 32 64 4 16 (by omega) (by omega) rfl,
              hrm 64 128 3 8 (by omega) (by omega) rfl,
              hrm 128 256 2 4 (by omega) (by omega) rfl,
              hrm 256 512 1 2 (by omega) (by omega) rfl,
              hrm0 512 1024 (by omega) (by omega),
              swar1024_spec hx_lt]
          exact Finset.sum_congr rfl (fun r hr => by dsimp only; rw [hbp_lane r (Finset.mem_range.mp hr)])
      rw [hpack_m, hpack_v, hlsb_eq, hswar_eq, laneDot32_spec hL48 hbp_p hvp_lt]
      symm
      rw [packLanes_pad hR_le]
      unfold packLanes; apply Finset.sum_congr rfl; intro r _
      dsimp only [mfP, vfP]
      split_ifs <;> simp [bitPop]
  -- 4. Helper: `bitPop` of a partition mask on `[0, L)` equals the 2D `(a, b)` sum!
  have hbitPop_grid : ∀ (m : ℕ) (p : ℕ → ℕ → Bool),
      (∀ i, Nat.testBit m i = if i < S * S then p (i / S) (i % S) else false) →
      bitPop m 0 L = ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S, if p a b then 1 else 0 := by
    intro m p hm
    have heqL : bitPop m 0 L = bitPop m 0 (S * S) := by
      unfold bitPop
      rw [← Finset.sum_subset (Finset.range_mono hSL)]
      intro i hi hnot
      have hge : ¬(i < S * S) := Finset.mem_range.not.mp hnot
      simp [hm i, hge]
    rw [heqL]
    unfold bitPop
    have hbij : ∀ (M : ℕ) (g : ℕ → ℕ),
        ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range S, g (a * S + b) =
          ∑ k ∈ Finset.range (M * S), g k := by
      intro M g; induction M with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, ihk, show (k + 1) * S = k * S + S by ring, Finset.sum_range_add]
    rw [← hbij S]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    have ha' : a < S := Finset.mem_range.mp ha
    have hb' : b < S := Finset.mem_range.mp hb
    have hlt : a * S + b < S * S := by nlinarith
    have hdiv : (a * S + b) / S = a := by rw [mul_comm, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hb', add_zero]
    have hmod : (a * S + b) % S = b := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
    simp [hm, hlt, hdiv, hmod]
  -- 5. Upper bound `sum < 2^L - 1` for `% (2^L - 1)` horizontal sum!
  have hsum_lt_mod : ∀ (g : ℕ → ℕ),
      (∀ r < R, g r ≤ 5 * 2 ^ 9 * 2 ^ 32) →
      ∑ r ∈ Finset.range R, g r < 2 ^ L - 1 := by
    intro g hg
    have h1 : ∑ r ∈ Finset.range R, g r ≤ R * (5 * 2 ^ 9 * 2 ^ 32) := by
      calc ∑ r ∈ Finset.range R, g r
          ≤ ∑ _r ∈ Finset.range R, (5 * 2 ^ 9 * 2 ^ 32) :=
            Finset.sum_le_sum (fun r hr => hg r (Finset.mem_range.mp hr))
        _ = R * (5 * 2 ^ 9 * 2 ^ 32) := by simp
    have h2 : R * (5 * 2 ^ 9 * 2 ^ 32) < 2 ^ 64 := by
      calc R * (5 * 2 ^ 9 * 2 ^ 32)
          ≤ 32768 * (5 * 2 ^ 9 * 2 ^ 32) := Nat.mul_le_mul_right _ hR_bound
        _ < 2 ^ 64 := by norm_num
    have h3 : 2 ^ 64 < 2 ^ L - 1 := by
      have : 2 ^ 65 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by rcases hL with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega)
      omega
    omega
  -- 6. Now split on `kn ∈ {1, 2, 3}` and close each case cleanly!
  have hnb_range : numBlocks Bc.length pc = 1 ∨ numBlocks Bc.length pc = 2 ∨ numBlocks Bc.length pc = 3 := by
    unfold numParts at hpc; unfold numBlocks
    rcases hkc with ⟨hk1, hk3⟩
    interval_cases Bc.length <;> simp_all <;> interval_cases pc <;> decide
  have hV_pack : ∀ pi < numParts kn,
      (match pi with | 0 => tb.V0 | 1 => tb.V1 | 2 => tb.V2 | 3 => tb.V3 | _ => tb.V4) =
      packLanes L R (fun r => (t.get r).weight pi) := by
    intro pi hpi
    rcases hkn with rfl | rfl | rfl
    · have : pi = 0 := by simp [numParts] at hpi; omega
      subst this; simpa [tb, buildBucketTables, RawEntry.weight] using LBTree.pack_eq_packLanes L (fun e : RawEntry => e.w0) t ht_ws
    · have : pi < 2 := by simp [numParts] at hpi; omega
      interval_cases pi
      · simpa [tb, buildBucketTables, RawEntry.weight] using LBTree.pack_eq_packLanes L (fun e : RawEntry => e.w0) t ht_ws
      · simpa [tb, buildBucketTables, RawEntry.weight] using LBTree.pack_eq_packLanes L (fun e : RawEntry => e.w1) t ht_ws
    · have : pi < 5 := by simp [numParts] at hpi; omega
      interval_cases pi
      · simpa [tb, buildBucketTables, RawEntry.weight] using LBTree.pack_eq_packLanes L (fun e : RawEntry => e.w0) t ht_ws
      · simpa [tb, buildBucketTables, RawEntry.weight] using LBTree.pack_eq_packLanes L (fun e : RawEntry => e.w1) t ht_ws
      · simpa [tb, buildBucketTables, RawEntry.weight] using LBTree.pack_eq_packLanes L (fun e : RawEntry => e.w2) t ht_ws
      · simpa [tb, buildBucketTables, RawEntry.weight] using LBTree.pack_eq_packLanes L (fun e : RawEntry => e.w3) t ht_ws
      · simpa [tb, buildBucketTables, RawEntry.weight] using LBTree.pack_eq_packLanes L (fun e : RawEntry => e.w4) t ht_ws
  rcases hkn with rfl | rfl | rfl
  · -- Case `kn = 1`
    unfold evalBucketSIMD
    simp only [show tb.kn = 1 from rfl, beq_self_eq_true, ↓reduceIte, forceN_eq]
    have hV0 : tb.V0 = packLanes L R (fun r => (t.get r).weight 0) := hV_pack 0 (by decide)
    have hKB0 := hgetKB 0 0 (by omega)
    have hKB1 := hgetKB 1 0 (by omega)
    have hKB2 := hgetKB 2 0 (by omega)
    have hv_pack :
        (if numBlocks Bc.length pc == 1 then
           packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape 0 0)
         else if numBlocks Bc.length pc == 2 then
           packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape 0 0) &&&
           packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape 1 0)
         else
           packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape 0 0) &&&
           packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape 1 0) &&&
           packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape 2 0)) =
        packLanes L R (fun r =>
          if numBlocks Bc.length pc == 1 then laneKB S off Bc pc (t.get r).shape 0 0
          else if numBlocks Bc.length pc == 2 then
            laneKB S off Bc pc (t.get r).shape 0 0 &&& laneKB S off Bc pc (t.get r).shape 1 0
          else
            laneKB S off Bc pc (t.get r).shape 0 0 &&& laneKB S off Bc pc (t.get r).shape 1 0 &&&
            laneKB S off Bc pc (t.get r).shape 2 0) := by
      have hlt0 : ∀ r < R, laneKB S off Bc pc (t.get r).shape 0 0 < 2 ^ L := fun r _ => laneKB_lt hSpos hSL _ _ _ _ _
      have hlt1 : ∀ r < R, laneKB S off Bc pc (t.get r).shape 1 0 < 2 ^ L := fun r _ => laneKB_lt hSpos hSL _ _ _ _ _
      have hlt2 : ∀ r < R, laneKB S off Bc pc (t.get r).shape 2 0 < 2 ^ L := fun r _ => laneKB_lt hSpos hSL _ _ _ _ _
      rcases hnb_range with hnb | hnb | hnb <;> simp only [hnb, beq_self_eq_true, ↓reduceIte,
        show (2 == 1) = false by rfl, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
        Bool.false_eq_true]
      · exact packLanes_and hLpos hlt0 hlt1
      · rw [packLanes_and hLpos hlt0 hlt1, packLanes_and hLpos (fun r hr => lt_of_le_of_lt Nat.and_le_left (hlt0 r hr)) hlt2]
    rw [show tb.S = S from rfl, show tb.L = L from rfl]
    rw [hKB0, hKB1, hKB2, hv_pack, hV0]
    let vF (r : ℕ) : ℕ :=
      if numBlocks Bc.length pc == 1 then laneKB S off Bc pc (t.get r).shape 0 0
      else if numBlocks Bc.length pc == 2 then
        laneKB S off Bc pc (t.get r).shape 0 0 &&& laneKB S off Bc pc (t.get r).shape 1 0
      else
        laneKB S off Bc pc (t.get r).shape 0 0 &&& laneKB S off Bc pc (t.get r).shape 1 0 &&&
        laneKB S off Bc pc (t.get r).shape 2 0
    have hvF_tb : ∀ r < R, ∀ i, Nat.testBit (vF r) i =
        if i < S * S then transValid Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ))
        else false := by
      intro r hr i
      have hlen : (t.get r).shape.length = 1 := (ht_valid r hr).1
      dsimp only [vF]
      rcases hnb_range with hnb | hnb | hnb <;>
        simp only [hnb, beq_self_eq_true, ↓reduceIte, show (2 == 1) = false by rfl,
          show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true,
          Nat.testBit_and, testBit_laneKB hSpos, transValid, hlen]
      · split_ifs <;> simp [List.range_succ]
      · split_ifs <;> simp [List.range_succ, Bool.and_comm]
      · split_ifs <;> simp [List.range_succ, Bool.and_assoc, Bool.and_comm]
    have hvF_bp : ∀ r < R, bitPop (vF r) 0 L =
        ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
          if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) then 1 else 0 := by
      intro r hr
      exact hbitPop_grid (vF r) (fun a b => transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))) (hvF_tb r hr)
    have hvF_lt : ∀ r < R, vF r < 2 ^ L := fun r hr => by
      apply Nat.lt_pow_two_of_testBit; intro i hi
      rw [hvF_tb r hr]; simp [show ¬(i < S * S) by omega]
    have hvF_bplt : ∀ r < R, bitPop (vF r) 0 L < 2 ^ 9 := by
      intro r hr
      rw [hvF_bp r hr]
      have h0 := hpop_lt r hr 0 (by decide)
      have hlen : (t.get r).shape.length = 1 := (ht_valid r hr).1
      simpa [transNextPart, hlen] using h0
    have hpop1 := hpopDot_spec (fun r => (t.get r).weight 0) vF (fun r hr => (ht_valid r hr).2.2 0 (by decide)) hvF_lt hvF_bplt
    dsimp only [vF] at hpop1
    rw [hpop1]
    rw [mod_pow2_sub_one_sum (by omega) (hsum_lt_mod _ (fun r hr => by
      have h1 := hvF_bplt r hr
      have h2 := (ht_valid r hr).2.2 0 (by decide)
      nlinarith))]
    unfold bucketCombSum
    apply Finset.sum_congr rfl; intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    have hlen : (t.get r).shape.length = 1 := (ht_valid r hr').1
    rw [hvF_bp r hr', Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    simp only [transNextPart, hlen, beq_self_eq_true, ↓reduceIte]
    split_ifs <;> simp
  · -- Case `kn = 2`
    unfold evalBucketSIMD
    simp only [show tb.kn = 2 from rfl, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte, forceN_eq, show tb.S = S from rfl, show tb.L = L from rfl]
    have hV0 : tb.V0 = packLanes L R (fun r => (t.get r).weight 0) := hV_pack 0 (by decide)
    have hV1 : tb.V1 = packLanes L R (fun r => (t.get r).weight 1) := hV_pack 1 (by decide)
    have hKB : ∀ b j, j < 2 →
        (List.range Bc.length).foldl (fun acc i =>
          if partBlock Bc.length pc i == b then
            match Bc[i]? with
            | some bc => acc ||| (tb.getT j bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
            | none => acc
          else acc) 0 = packLanes L R (fun r => laneKB S off Bc pc (t.get r).shape b j) := hgetKB
    -- Express `k_bj` as `packLanes L R (kF b j)` where `kF b j r = if b < nb then laneKB ... else 0`
    let nb := numBlocks Bc.length pc
    let kF (b j r : ℕ) : ℕ := if b < nb then laneKB S off Bc pc (t.get r).shape b j else 0
    have hkF_lt : ∀ b j r, r < R → kF b j r < 2 ^ L := fun b j r _ => by
      dsimp only [kF]; split_ifs
      · exact laneKB_lt hSpos hSL _ _ _ _ _
      · positivity
    have hk_eq : ∀ b j, j < 2 →
        (if b < nb then
          (List.range Bc.length).foldl (fun acc i =>
            if partBlock Bc.length pc i == b then
              match Bc[i]? with
              | some bc => acc ||| (tb.getT j bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
              | none => acc
            else acc) 0
         else 0) = packLanes L R (kF b j) := by
      intro b j hj
      by_cases hb : b < nb
      · simp only [hb, ↓reduceIte, hKB b j hj, kF]
      · simp only [hb, ↓reduceIte, kF, packLanes, zero_mul, Finset.sum_const_zero]
    have h0lt : 0 < nb := by rcases hnb_range with h | h | h <;> dsimp [nb] <;> omega
    have h1lt_iff : (nb ≥ 2) ↔ (1 < nb) := by omega
    have h2lt_iff : (nb ≥ 3) ↔ (2 < nb) := by omega
    rw [show (List.range Bc.length).foldl (fun acc i => if partBlock Bc.length pc i == 0 then match Bc[i]? with | some bc => acc ||| (tb.getT 0 bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) | none => acc else acc) 0 = packLanes L R (kF 0 0) by simpa [h0lt] using hk_eq 0 0 (by omega)]
    rw [show (List.range Bc.length).foldl (fun acc i => if partBlock Bc.length pc i == 0 then match Bc[i]? with | some bc => acc ||| (tb.getT 1 bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) | none => acc else acc) 0 = packLanes L R (kF 0 1) by simpa [h0lt] using hk_eq 0 1 (by omega)]
    dsimp only [nb] at h1lt_iff h2lt_iff
    simp only [h1lt_iff, h2lt_iff]
    rw [hk_eq 1 0 (by omega), hk_eq 1 1 (by omega), hk_eq 2 0 (by omega), hk_eq 2 1 (by omega), hV0, hV1]
    -- Push all bitwise operations inside `packLanes L R`!
    let vF (r : ℕ) : ℕ :=
      let v0 := kF 0 0 r ||| kF 0 1 r
      if nb == 1 then v0 else if nb == 2 then v0 &&& (kF 1 0 r ||| kF 1 1 r)
      else v0 &&& (kF 1 0 r ||| kF 1 1 r) &&& (kF 2 0 r ||| kF 2 1 r)
    let a01F (r : ℕ) : ℕ := (kF 0 0 r &&& kF 0 1 r) ||| (kF 1 0 r &&& kF 1 1 r) ||| (kF 2 0 r &&& kF 2 1 r)
    let p0F (r : ℕ) : ℕ := vF r &&& a01F r
    let p1F (r : ℕ) : ℕ := vF r ^^^ p0F r
    have hlt_or : ∀ a b : ℕ → ℕ, (∀ r < R, a r < 2 ^ L) → (∀ r < R, b r < 2 ^ L) → ∀ r < R, (a r ||| b r) < 2 ^ L :=
      fun _ _ ha hb r hr => Nat.or_lt_two_pow (ha r hr) (hb r hr)
    have hlt_and : ∀ a b : ℕ → ℕ, (∀ r < R, a r < 2 ^ L) → ∀ r < R, (a r &&& b r) < 2 ^ L :=
      fun _ _ ha r hr => lt_of_le_of_lt Nat.and_le_left (ha r hr)
    have hvo0 : ∀ r < R, (kF 0 0 r ||| kF 0 1 r) < 2 ^ L := hlt_or _ _ (hkF_lt 0 0) (hkF_lt 0 1)
    have hvo1 : ∀ r < R, (kF 1 0 r ||| kF 1 1 r) < 2 ^ L := hlt_or _ _ (hkF_lt 1 0) (hkF_lt 1 1)
    have hvo2 : ∀ r < R, (kF 2 0 r ||| kF 2 1 r) < 2 ^ L := hlt_or _ _ (hkF_lt 2 0) (hkF_lt 2 1)
    have hvF_lt : ∀ r < R, vF r < 2 ^ L := by
      intro r hr; dsimp only [vF]
      split_ifs
      · exact hvo0 r hr
      · exact lt_of_le_of_lt Nat.and_le_left (hvo0 r hr)
      · exact lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left (hvo0 r hr))
    have ha01F_lt : ∀ r < R, a01F r < 2 ^ L :=
      hlt_or _ _ (hlt_or _ _ (hlt_and _ _ (hkF_lt 0 0)) (hlt_and _ _ (hkF_lt 1 0))) (hlt_and _ _ (hkF_lt 2 0))
    have hp0F_lt : ∀ r < R, p0F r < 2 ^ L := hlt_and _ _ hvF_lt
    have hp1F_lt : ∀ r < R, p1F r < 2 ^ L := fun r hr => Nat.xor_lt_two_pow (hvF_lt r hr) (hp0F_lt r hr)
    have hv_eq : (if nb == 1 then packLanes L R (kF 0 0) ||| packLanes L R (kF 0 1)
        else if nb == 2 then (packLanes L R (kF 0 0) ||| packLanes L R (kF 0 1)) &&& (packLanes L R (kF 1 0) ||| packLanes L R (kF 1 1))
        else (packLanes L R (kF 0 0) ||| packLanes L R (kF 0 1)) &&& (packLanes L R (kF 1 0) ||| packLanes L R (kF 1 1)) &&& (packLanes L R (kF 2 0) ||| packLanes L R (kF 2 1))) =
        packLanes L R vF := by
      rw [packLanes_or hLpos (hkF_lt 0 0) (hkF_lt 0 1), packLanes_or hLpos (hkF_lt 1 0) (hkF_lt 1 1),
          packLanes_or hLpos (hkF_lt 2 0) (hkF_lt 2 1)]
      rcases hnb_range with h | h | h <;> simp only [vF, nb, h, beq_self_eq_true, ↓reduceIte,
        show (2 == 1) = false by rfl, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true]
      · rw [packLanes_and hLpos hvo0 hvo1]
      · rw [packLanes_and hLpos hvo0 hvo1, packLanes_and hLpos (hlt_and _ _ hvo0) hvo2]
    have ha01_eq : ((packLanes L R (kF 0 0) &&& packLanes L R (kF 0 1)) |||
        (packLanes L R (kF 1 0) &&& packLanes L R (kF 1 1)) |||
        (packLanes L R (kF 2 0) &&& packLanes L R (kF 2 1))) = packLanes L R a01F := by
      rw [packLanes_and hLpos (hkF_lt 0 0) (hkF_lt 0 1), packLanes_and hLpos (hkF_lt 1 0) (hkF_lt 1 1),
          packLanes_and hLpos (hkF_lt 2 0) (hkF_lt 2 1),
          packLanes_or hLpos (hlt_and _ _ (hkF_lt 0 0)) (hlt_and _ _ (hkF_lt 1 0)),
          packLanes_or hLpos (hlt_or _ _ (hlt_and _ _ (hkF_lt 0 0)) (hlt_and _ _ (hkF_lt 1 0))) (hlt_and _ _ (hkF_lt 2 0))]
    rw [hv_eq, ha01_eq, packLanes_and hLpos hvF_lt ha01F_lt, packLanes_xor hLpos hvF_lt hp0F_lt]
    -- Characterize `vF` and `a01F` separately (only 2-Boolean split -> instant!)
    have hr1 : List.range 1 = [0] := rfl
    have hr2 : List.range 2 = [0, 1] := rfl
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    have htb_v2 : ∀ r < R, ∀ i, Nat.testBit (vF r) i =
        if i < S * S then transValid Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) else false := by
      intro r hr i
      have hlen : (t.get r).shape.length = 2 := (ht_valid r hr).1
      dsimp only [vF, kF, nb]
      rcases hnb_range with h | h | h
      · simp only [h, show 0 < 1 by omega, ↓reduceIte, beq_self_eq_true, Nat.testBit_or, testBit_laneKB hSpos,
          transValid, hlen, hr1, hr2, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
        split_ifs <;> rfl
      · simp only [h, show 0 < 2 by omega, show 1 < 2 by omega, ↓reduceIte, beq_self_eq_true,
          show (2 == 1) = false by rfl, Bool.false_eq_true, Nat.testBit_and, Nat.testBit_or, testBit_laneKB hSpos,
          transValid, hlen, hr2, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
        split_ifs <;> rfl
      · simp only [h, show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, ↓reduceIte,
          show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true, Nat.testBit_and,
          Nat.testBit_or, testBit_laneKB hSpos, transValid, hlen, hr2, hr3, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
        split_ifs <;> simp [Bool.and_assoc]
    have htb_a01 : ∀ r, ∀ i, Nat.testBit (a01F r) i =
        if i < S * S then pairHit Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) 0 1 else false := by
      intro r i
      dsimp only [a01F, kF, nb]
      rcases hnb_range with h | h | h
      · simp only [h, show 0 < 1 by omega, show ¬(1 < 1) by omega, show ¬(2 < 1) by omega, ↓reduceIte,
          Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, testBit_laneKB hSpos, pairHit, hr1,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_false]
        split_ifs <;> rfl
      · simp only [h, show 0 < 2 by omega, show 1 < 2 by omega, show ¬(2 < 2) by omega, ↓reduceIte,
          Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, testBit_laneKB hSpos, pairHit, hr2,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_false]
        split_ifs <;> rfl
      · simp only [h, show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, ↓reduceIte,
          Nat.testBit_or, Nat.testBit_and, testBit_laneKB hSpos, pairHit, hr3,
          List.any_cons, List.any_nil, Bool.or_false]
        split_ifs <;> simp [Bool.or_assoc]
    have hp_tb : ∀ r < R, ∀ pi < 2, ∀ i,
        Nat.testBit (if pi = 0 then p0F r else p1F r) i =
          if i < S * S then
            transValid Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) &&
            (transNextPart Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) == pi)
          else false := by
      intro r hr pi hpi i
      have hlen : (t.get r).shape.length = 2 := (ht_valid r hr).1
      have hv := htb_v2 r hr i
      have h01 := htb_a01 r i
      interval_cases pi
      · simp only [↓reduceIte, p0F, Nat.testBit_and, hv, h01, transNextPart, hlen,
          show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true]
        by_cases hi : i < S * S
        · simp only [hi, ↓reduceIte]
          cases transValid Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) <;>
          cases pairHit Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) 0 1 <;> rfl
        · simp only [hi, ↓reduceIte]; rfl
      · simp only [show (1 = 0) = False by decide, ↓reduceIte, p1F, p0F, Nat.testBit_xor, Nat.testBit_and, hv, h01,
          transNextPart, hlen, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true]
        by_cases hi : i < S * S
        · simp only [hi, ↓reduceIte]
          cases transValid Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) <;>
          cases pairHit Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) 0 1 <;> rfl
        · simp only [hi, ↓reduceIte]; rfl
    have hp0_bp : ∀ r < R, bitPop (p0F r) 0 L = ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == 0) then 1 else 0 :=
      fun r hr => hbitPop_grid _ _ (by simpa using hp_tb r hr 0 (by omega))
    have hp1_bp : ∀ r < R, bitPop (p1F r) 0 L = ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == 1) then 1 else 0 :=
      fun r hr => hbitPop_grid _ _ (by simpa using hp_tb r hr 1 (by omega))
    have hp0_dot := hpopDot_spec (fun r => (t.get r).weight 0) p0F (fun r hr => (ht_valid r hr).2.2 0 (by decide)) hp0F_lt
          (fun r hr => by rw [hp0_bp r hr]; exact hpop_lt r hr 0 (by decide))
    have hp1_dot := hpopDot_spec (fun r => (t.get r).weight 1) p1F (fun r hr => (ht_valid r hr).2.2 1 (by decide)) hp1F_lt
          (fun r hr => by rw [hp1_bp r hr]; exact hpop_lt r hr 1 (by decide))
    dsimp only [p0F, p1F] at hp0_dot hp1_dot
    rw [hp0_dot, hp1_dot,
        packLanes_add,
        mod_pow2_sub_one_sum (by omega) (hsum_lt_mod _ (fun r hr => by
          have h1 : bitPop (p0F r) 0 L < 2 ^ 9 := by rw [hp0_bp r hr]; exact hpop_lt r hr 0 (by decide)
          have h2 : bitPop (p1F r) 0 L < 2 ^ 9 := by rw [hp1_bp r hr]; exact hpop_lt r hr 1 (by decide)
          have w0 := (ht_valid r hr).2.2 0 (by decide); have w1 := (ht_valid r hr).2.2 1 (by decide)
          nlinarith))]
    unfold bucketCombSum
    apply Finset.sum_congr rfl; intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    have hlen : (t.get r).shape.length = 2 := (ht_valid r hr').1
    rw [hp0_bp r hr', hp1_bp r hr', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    have hnp : transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) < 2 := by
      have := transNextPart_lt Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) (by omega)
      simpa [hlen, numParts] using this
    cases hv : transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))
    · simp [hv]
    · generalize hq : transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) = q at hnp ⊢
      interval_cases q <;> simp [hv, hq]
  · -- Case `kn = 3`
    unfold evalBucketSIMD
    simp only [show tb.kn = 3 from rfl, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
      Bool.false_eq_true, ↓reduceIte, forceN_eq, show tb.S = S from rfl, show tb.L = L from rfl]
    have hV0 : tb.V0 = packLanes L R (fun r => (t.get r).weight 0) := hV_pack 0 (by decide)
    have hV1 : tb.V1 = packLanes L R (fun r => (t.get r).weight 1) := hV_pack 1 (by decide)
    have hV2 : tb.V2 = packLanes L R (fun r => (t.get r).weight 2) := hV_pack 2 (by decide)
    have hV3 : tb.V3 = packLanes L R (fun r => (t.get r).weight 3) := hV_pack 3 (by decide)
    have hV4 : tb.V4 = packLanes L R (fun r => (t.get r).weight 4) := hV_pack 4 (by decide)
    let nb := numBlocks Bc.length pc
    let kF (b j r : ℕ) : ℕ := if b < nb then laneKB S off Bc pc (t.get r).shape b j else 0
    have hkF_lt : ∀ b j r, r < R → kF b j r < 2 ^ L := fun b j r _ => by
      dsimp only [kF]; split_ifs
      · exact laneKB_lt hSpos hSL _ _ _ _ _
      · positivity
    have hk_eq : ∀ b j, j < 3 →
        (if b < nb then
          (List.range Bc.length).foldl (fun acc i =>
            if partBlock Bc.length pc i == b then
              match Bc[i]? with
              | some bc => acc ||| (tb.getT j bc.orient <<< (bc.x.toNat * S + bc.y.toNat))
              | none => acc
            else acc) 0
         else 0) = packLanes L R (kF b j) := by
      intro b j hj
      by_cases hb : b < nb
      · simp only [hb, ↓reduceIte, hgetKB b j hj, kF]
      · simp only [hb, ↓reduceIte, kF, packLanes, zero_mul, Finset.sum_const_zero]
    have h0lt : 0 < nb := by rcases hnb_range with h | h | h <;> dsimp [nb] <;> omega
    have h1lt_iff : (nb ≥ 2) ↔ (1 < nb) := by omega
    have h2lt_iff : (nb ≥ 3) ↔ (2 < nb) := by omega
    rw [show (List.range Bc.length).foldl (fun acc i => if partBlock Bc.length pc i == 0 then match Bc[i]? with | some bc => acc ||| (tb.getT 0 bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) | none => acc else acc) 0 = packLanes L R (kF 0 0) by simpa [h0lt] using hk_eq 0 0 (by omega)]
    rw [show (List.range Bc.length).foldl (fun acc i => if partBlock Bc.length pc i == 0 then match Bc[i]? with | some bc => acc ||| (tb.getT 1 bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) | none => acc else acc) 0 = packLanes L R (kF 0 1) by simpa [h0lt] using hk_eq 0 1 (by omega)]
    rw [show (List.range Bc.length).foldl (fun acc i => if partBlock Bc.length pc i == 0 then match Bc[i]? with | some bc => acc ||| (tb.getT 2 bc.orient <<< (bc.x.toNat * S + bc.y.toNat)) | none => acc else acc) 0 = packLanes L R (kF 0 2) by simpa [h0lt] using hk_eq 0 2 (by omega)]
    dsimp only [nb] at h1lt_iff h2lt_iff
    simp only [h1lt_iff, h2lt_iff]
    rw [hk_eq 1 0 (by omega), hk_eq 1 1 (by omega), hk_eq 1 2 (by omega),
        hk_eq 2 0 (by omega), hk_eq 2 1 (by omega), hk_eq 2 2 (by omega),
        hV0, hV1, hV2, hV3, hV4]
    let vF (r : ℕ) : ℕ :=
      let v0 := kF 0 0 r ||| kF 0 1 r ||| kF 0 2 r
      if nb == 1 then v0 else if nb == 2 then v0 &&& (kF 1 0 r ||| kF 1 1 r ||| kF 1 2 r)
      else v0 &&& (kF 1 0 r ||| kF 1 1 r ||| kF 1 2 r) &&& (kF 2 0 r ||| kF 2 1 r ||| kF 2 2 r)
    let a01F (r : ℕ) : ℕ := (kF 0 0 r &&& kF 0 1 r) ||| (kF 1 0 r &&& kF 1 1 r) ||| (kF 2 0 r &&& kF 2 1 r)
    let a02F (r : ℕ) : ℕ := (kF 0 0 r &&& kF 0 2 r) ||| (kF 1 0 r &&& kF 1 2 r) ||| (kF 2 0 r &&& kF 2 2 r)
    let a12F (r : ℕ) : ℕ := (kF 0 1 r &&& kF 0 2 r) ||| (kF 1 1 r &&& kF 1 2 r) ||| (kF 2 1 r &&& kF 2 2 r)
    let majF (r : ℕ) : ℕ := (a01F r &&& a02F r) ||| (a01F r &&& a12F r) ||| (a02F r &&& a12F r)
    let p0F (r : ℕ) : ℕ := vF r &&& majF r
    let remF (r : ℕ) : ℕ := vF r ^^^ p0F r
    let p1F (r : ℕ) : ℕ := remF r &&& a01F r
    let p2F (r : ℕ) : ℕ := remF r &&& a02F r
    let p3F (r : ℕ) : ℕ := remF r &&& a12F r
    let p4F (r : ℕ) : ℕ := remF r ^^^ (p1F r ||| p2F r ||| p3F r)
    have hlt_or : ∀ a b : ℕ → ℕ, (∀ r < R, a r < 2 ^ L) → (∀ r < R, b r < 2 ^ L) → ∀ r < R, (a r ||| b r) < 2 ^ L :=
      fun _ _ ha hb r hr => Nat.or_lt_two_pow (ha r hr) (hb r hr)
    have hlt_and : ∀ a b : ℕ → ℕ, (∀ r < R, a r < 2 ^ L) → ∀ r < R, (a r &&& b r) < 2 ^ L :=
      fun _ _ ha r hr => lt_of_le_of_lt Nat.and_le_left (ha r hr)
    have hlt_xor : ∀ a b : ℕ → ℕ, (∀ r < R, a r < 2 ^ L) → (∀ r < R, b r < 2 ^ L) → ∀ r < R, (a r ^^^ b r) < 2 ^ L :=
      fun _ _ ha hb r hr => Nat.xor_lt_two_pow (ha r hr) (hb r hr)
    have hvo0 := hlt_or _ _ (hlt_or _ _ (hkF_lt 0 0) (hkF_lt 0 1)) (hkF_lt 0 2)
    have hvo1 := hlt_or _ _ (hlt_or _ _ (hkF_lt 1 0) (hkF_lt 1 1)) (hkF_lt 1 2)
    have hvo2 := hlt_or _ _ (hlt_or _ _ (hkF_lt 2 0) (hkF_lt 2 1)) (hkF_lt 2 2)
    have hvF_lt : ∀ r < R, vF r < 2 ^ L := by
      intro r hr; dsimp only [vF]; split_ifs
      · exact hvo0 r hr
      · exact lt_of_le_of_lt Nat.and_le_left (hvo0 r hr)
      · exact lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left (hvo0 r hr))
    have ha01F_lt : ∀ r < R, a01F r < 2 ^ L := hlt_or _ _ (hlt_or _ _ (hlt_and _ _ (hkF_lt 0 0)) (hlt_and _ _ (hkF_lt 1 0))) (hlt_and _ _ (hkF_lt 2 0))
    have ha02F_lt : ∀ r < R, a02F r < 2 ^ L := hlt_or _ _ (hlt_or _ _ (hlt_and _ _ (hkF_lt 0 0)) (hlt_and _ _ (hkF_lt 1 0))) (hlt_and _ _ (hkF_lt 2 0))
    have ha12F_lt : ∀ r < R, a12F r < 2 ^ L := hlt_or _ _ (hlt_or _ _ (hlt_and _ _ (hkF_lt 0 1)) (hlt_and _ _ (hkF_lt 1 1))) (hlt_and _ _ (hkF_lt 2 1))
    have hmajF_lt : ∀ r < R, majF r < 2 ^ L := hlt_or _ _ (hlt_or _ _ (hlt_and _ _ ha01F_lt) (hlt_and _ _ ha01F_lt)) (hlt_and _ _ ha02F_lt)
    have hp0F_lt : ∀ r < R, p0F r < 2 ^ L := hlt_and _ _ hvF_lt
    have hremF_lt : ∀ r < R, remF r < 2 ^ L := hlt_xor _ _ hvF_lt hp0F_lt
    have hp1F_lt : ∀ r < R, p1F r < 2 ^ L := hlt_and _ _ hremF_lt
    have hp2F_lt : ∀ r < R, p2F r < 2 ^ L := hlt_and _ _ hremF_lt
    have hp3F_lt : ∀ r < R, p3F r < 2 ^ L := hlt_and _ _ hremF_lt
    have hp4F_lt : ∀ r < R, p4F r < 2 ^ L := hlt_xor _ _ hremF_lt (hlt_or _ _ (hlt_or _ _ hp1F_lt hp2F_lt) hp3F_lt)
    have hpack_or3 : ∀ b, packLanes L R (kF b 0) ||| packLanes L R (kF b 1) ||| packLanes L R (kF b 2) =
        packLanes L R (fun r => kF b 0 r ||| kF b 1 r ||| kF b 2 r) := by
      intro b; rw [packLanes_or hLpos (hkF_lt b 0) (hkF_lt b 1), packLanes_or hLpos (hlt_or _ _ (hkF_lt b 0) (hkF_lt b 1)) (hkF_lt b 2)]
    have hv_eq : (if nb == 1 then packLanes L R (kF 0 0) ||| packLanes L R (kF 0 1) ||| packLanes L R (kF 0 2)
        else if nb == 2 then (packLanes L R (kF 0 0) ||| packLanes L R (kF 0 1) ||| packLanes L R (kF 0 2)) &&&
          (packLanes L R (kF 1 0) ||| packLanes L R (kF 1 1) ||| packLanes L R (kF 1 2))
        else (packLanes L R (kF 0 0) ||| packLanes L R (kF 0 1) ||| packLanes L R (kF 0 2)) &&&
          (packLanes L R (kF 1 0) ||| packLanes L R (kF 1 1) ||| packLanes L R (kF 1 2)) &&&
          (packLanes L R (kF 2 0) ||| packLanes L R (kF 2 1) ||| packLanes L R (kF 2 2))) = packLanes L R vF := by
      rw [hpack_or3 0, hpack_or3 1, hpack_or3 2]
      rcases hnb_range with h | h | h <;> simp only [vF, nb, h, beq_self_eq_true, ↓reduceIte,
        show (2 == 1) = false by rfl, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true]
      · rw [packLanes_and hLpos hvo0 hvo1]
      · rw [packLanes_and hLpos hvo0 hvo1, packLanes_and hLpos (hlt_and _ _ hvo0) hvo2]
    have hpair_pack : ∀ j1 j2,
        ((packLanes L R (kF 0 j1) &&& packLanes L R (kF 0 j2)) |||
         (packLanes L R (kF 1 j1) &&& packLanes L R (kF 1 j2)) |||
         (packLanes L R (kF 2 j1) &&& packLanes L R (kF 2 j2))) =
        packLanes L R (fun r => (kF 0 j1 r &&& kF 0 j2 r) ||| (kF 1 j1 r &&& kF 1 j2 r) ||| (kF 2 j1 r &&& kF 2 j2 r)) := by
      intro j1 j2
      rw [packLanes_and hLpos (hkF_lt 0 j1) (hkF_lt 0 j2), packLanes_and hLpos (hkF_lt 1 j1) (hkF_lt 1 j2),
          packLanes_and hLpos (hkF_lt 2 j1) (hkF_lt 2 j2),
          packLanes_or hLpos (hlt_and _ _ (hkF_lt 0 j1)) (hlt_and _ _ (hkF_lt 1 j1)),
          packLanes_or hLpos (hlt_or _ _ (hlt_and _ _ (hkF_lt 0 j1)) (hlt_and _ _ (hkF_lt 1 j1))) (hlt_and _ _ (hkF_lt 2 j1))]
    rw [hv_eq, hpair_pack 0 1, hpair_pack 0 2, hpair_pack 1 2]
    change (let a01 := packLanes L R a01F; let a02 := packLanes L R a02F; let a12 := packLanes L R a12F; _) = _
    dsimp only
    rw [packLanes_and hLpos ha01F_lt ha02F_lt, packLanes_and hLpos ha01F_lt ha12F_lt, packLanes_and hLpos ha02F_lt ha12F_lt,
        packLanes_or hLpos (hlt_and _ _ ha01F_lt) (hlt_and _ _ ha01F_lt),
        packLanes_or hLpos (hlt_or _ _ (hlt_and _ _ ha01F_lt) (hlt_and _ _ ha01F_lt)) (hlt_and _ _ ha02F_lt)]
    change (let maj := packLanes L R majF; _) = _
    dsimp only
    rw [packLanes_and hLpos hvF_lt hmajF_lt, packLanes_xor hLpos hvF_lt hp0F_lt,
        packLanes_and hLpos hremF_lt ha01F_lt, packLanes_and hLpos hremF_lt ha02F_lt, packLanes_and hLpos hremF_lt ha12F_lt,
        packLanes_or hLpos hp1F_lt hp2F_lt, packLanes_or hLpos (hlt_or _ _ hp1F_lt hp2F_lt) hp3F_lt,
        packLanes_xor hLpos hremF_lt (hlt_or _ _ (hlt_or _ _ hp1F_lt hp2F_lt) hp3F_lt)]
    -- Characterize `testBit (p_pi r) i` via 4-Boolean case split on `(v, a01, a02, a12)`!
    have hr1 : List.range 1 = [0] := rfl
    have hr2 : List.range 2 = [0, 1] := rfl
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    have htb_v : ∀ r < R, ∀ i, Nat.testBit (vF r) i =
        if i < S * S then transValid Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) else false := by
      intro r hr i
      have hlen : (t.get r).shape.length = 3 := (ht_valid r hr).1
      dsimp only [vF, kF, nb]
      rcases hnb_range with h | h | h
      · simp only [h, show 0 < 1 by omega, ↓reduceIte, beq_self_eq_true, Nat.testBit_or, testBit_laneKB hSpos,
          transValid, hlen, hr1, hr3, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
        split_ifs <;> simp [Bool.or_assoc]
      · simp only [h, show 0 < 2 by omega, show 1 < 2 by omega, ↓reduceIte, beq_self_eq_true,
          show (2 == 1) = false by rfl, Bool.false_eq_true, Nat.testBit_and, Nat.testBit_or, testBit_laneKB hSpos,
          transValid, hlen, hr2, hr3, List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
        split_ifs <;> simp [Bool.or_assoc]
      · simp only [h, show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, ↓reduceIte,
          show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true, Nat.testBit_and,
          Nat.testBit_or, testBit_laneKB hSpos, transValid, hlen, hr3, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
        split_ifs <;> simp [Bool.or_assoc, Bool.and_assoc]
    have htb_pair : ∀ (j1 j2 : ℕ) (r : ℕ) (i : ℕ),
        Nat.testBit ((kF 0 j1 r &&& kF 0 j2 r) ||| (kF 1 j1 r &&& kF 1 j2 r) ||| (kF 2 j1 r &&& kF 2 j2 r)) i =
        if i < S * S then pairHit Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) j1 j2 else false := by
      intro j1 j2 r i
      dsimp only [kF, nb]
      rcases hnb_range with h | h | h
      · simp only [h, show 0 < 1 by omega, show ¬(1 < 1) by omega, show ¬(2 < 1) by omega, ↓reduceIte,
          Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, testBit_laneKB hSpos, pairHit, hr1,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_false]
        split_ifs <;> rfl
      · simp only [h, show 0 < 2 by omega, show 1 < 2 by omega, show ¬(2 < 2) by omega, ↓reduceIte,
          Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, testBit_laneKB hSpos, pairHit, hr2,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_false]
        split_ifs <;> rfl
      · simp only [h, show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, ↓reduceIte,
          Nat.testBit_or, Nat.testBit_and, testBit_laneKB hSpos, pairHit, hr3,
          List.any_cons, List.any_nil, Bool.or_false]
        split_ifs <;> simp [Bool.or_assoc]
    have hp_tb : ∀ r < R, ∀ pi < 5, ∀ i,
        Nat.testBit (match pi with | 0 => p0F r | 1 => p1F r | 2 => p2F r | 3 => p3F r | _ => p4F r) i =
          if i < S * S then
            transValid Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) &&
            (transNextPart Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) == pi)
          else false := by
      intro r hr pi hpi i
      have hlen : (t.get r).shape.length = 3 := (ht_valid r hr).1
      have hv := htb_v r hr i
      have h01 := htb_pair 0 1 r i
      have h02 := htb_pair 0 2 r i
      have h12 := htb_pair 1 2 r i
      interval_cases pi <;>
        simp only [p0F, p1F, p2F, p3F, p4F, remF, majF, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
          hv, a01F, a02F, a12F, h01, h02, h12, transNextPart, hlen,
          show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      all_goals
        by_cases hi : i < S * S
        · simp only [hi, ↓reduceIte]
          cases transValid Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) <;>
          cases pairHit Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) 0 1 <;>
          cases pairHit Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) 0 2 <;>
          cases pairHit Bc pc (t.get r).shape ((i / S : ℕ) - (off : ℤ)) ((i % S : ℕ) - (off : ℤ)) 1 2 <;> rfl
        · simp only [hi, ↓reduceIte]; rfl
    have hbp : ∀ pi < 5, ∀ r < R,
        bitPop (match pi with | 0 => p0F r | 1 => p1F r | 2 => p2F r | 3 => p3F r | _ => p4F r) 0 L =
        ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
          if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
             (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == pi) then 1 else 0 :=
      fun pi hpi r hr => hbitPop_grid _ _ (hp_tb r hr pi hpi)
    have hbp0 : ∀ r < R, bitPop (p0F r) 0 L = ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == 0) then 1 else 0 := hbp 0 (by omega)
    have hbp1 : ∀ r < R, bitPop (p1F r) 0 L = ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == 1) then 1 else 0 := hbp 1 (by omega)
    have hbp2 : ∀ r < R, bitPop (p2F r) 0 L = ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == 2) then 1 else 0 := hbp 2 (by omega)
    have hbp3 : ∀ r < R, bitPop (p3F r) 0 L = ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == 3) then 1 else 0 := hbp 3 (by omega)
    have hbp4 : ∀ r < R, bitPop (p4F r) 0 L = ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == 4) then 1 else 0 := hbp 4 (by omega)
    have hp0_dot := hpopDot_spec (fun r => (t.get r).weight 0) p0F (fun r hr => (ht_valid r hr).2.2 0 (by decide)) hp0F_lt
          (fun r hr => by rw [hbp0 r hr]; exact hpop_lt r hr 0 (by decide))
    have hp1_dot := hpopDot_spec (fun r => (t.get r).weight 1) p1F (fun r hr => (ht_valid r hr).2.2 1 (by decide)) hp1F_lt
          (fun r hr => by rw [hbp1 r hr]; exact hpop_lt r hr 1 (by decide))
    have hp2_dot := hpopDot_spec (fun r => (t.get r).weight 2) p2F (fun r hr => (ht_valid r hr).2.2 2 (by decide)) hp2F_lt
          (fun r hr => by rw [hbp2 r hr]; exact hpop_lt r hr 2 (by decide))
    have hp3_dot := hpopDot_spec (fun r => (t.get r).weight 3) p3F (fun r hr => (ht_valid r hr).2.2 3 (by decide)) hp3F_lt
          (fun r hr => by rw [hbp3 r hr]; exact hpop_lt r hr 3 (by decide))
    have hp4_dot := hpopDot_spec (fun r => (t.get r).weight 4) p4F (fun r hr => (ht_valid r hr).2.2 4 (by decide)) hp4F_lt
          (fun r hr => by rw [hbp4 r hr]; exact hpop_lt r hr 4 (by decide))
    dsimp only [p0F, p1F, p2F, p3F, p4F, remF, majF] at hp0_dot hp1_dot hp2_dot hp3_dot hp4_dot hbp0 hbp1 hbp2 hbp3 hbp4
    rw [hp0_dot, hp1_dot, hp2_dot, hp3_dot, hp4_dot,
        packLanes_add, packLanes_add, packLanes_add, packLanes_add,
        mod_pow2_sub_one_sum (by omega) (hsum_lt_mod _ (fun r hr => by
          have c0 : bitPop (vF r &&& (a01F r &&& a02F r ||| a01F r &&& a12F r ||| a02F r &&& a12F r)) 0 L < 2 ^ 9 := by rw [hbp0 r hr]; exact hpop_lt r hr 0 (by decide)
          have c1 : bitPop ((vF r ^^^ vF r &&& (a01F r &&& a02F r ||| a01F r &&& a12F r ||| a02F r &&& a12F r)) &&& a01F r) 0 L < 2 ^ 9 := by rw [hbp1 r hr]; exact hpop_lt r hr 1 (by decide)
          have c2 : bitPop ((vF r ^^^ vF r &&& (a01F r &&& a02F r ||| a01F r &&& a12F r ||| a02F r &&& a12F r)) &&& a02F r) 0 L < 2 ^ 9 := by rw [hbp2 r hr]; exact hpop_lt r hr 2 (by decide)
          have c3 : bitPop ((vF r ^^^ vF r &&& (a01F r &&& a02F r ||| a01F r &&& a12F r ||| a02F r &&& a12F r)) &&& a12F r) 0 L < 2 ^ 9 := by rw [hbp3 r hr]; exact hpop_lt r hr 3 (by decide)
          have c4 : bitPop (vF r ^^^ vF r &&& (a01F r &&& a02F r ||| a01F r &&& a12F r ||| a02F r &&& a12F r) ^^^ ((vF r ^^^ vF r &&& (a01F r &&& a02F r ||| a01F r &&& a12F r ||| a02F r &&& a12F r)) &&& a01F r ||| (vF r ^^^ vF r &&& (a01F r &&& a02F r ||| a01F r &&& a12F r ||| a02F r &&& a12F r)) &&& a02F r ||| (vF r ^^^ vF r &&& (a01F r &&& a02F r ||| a01F r &&& a12F r ||| a02F r &&& a12F r)) &&& a12F r)) 0 L < 2 ^ 9 := by rw [hbp4 r hr]; exact hpop_lt r hr 4 (by decide)
          have w0 := (ht_valid r hr).2.2 0 (by decide); have w1 := (ht_valid r hr).2.2 1 (by decide)
          have w2 := (ht_valid r hr).2.2 2 (by decide); have w3 := (ht_valid r hr).2.2 3 (by decide)
          have w4 := (ht_valid r hr).2.2 4 (by decide)
          nlinarith))]
    unfold bucketCombSum
    apply Finset.sum_congr rfl; intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    have hlen : (t.get r).shape.length = 3 := (ht_valid r hr').1
    rw [hbp0 r hr', hbp1 r hr', hbp2 r hr', hbp3 r hr', hbp4 r hr']
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hnp : transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) < 5 := by
      have := transNextPart_lt Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) (by omega)
      simpa [hlen, numParts] using this
    cases hv : transValid Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))
    · simp
    · generalize hq : transNextPart Bc pc (t.get r).shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) = q at hnp ⊢
      interval_cases q <;> simp

/-- **AUTOMATIC POPCOUNT BOUND `< 512`:**
For ANY `Bc` (`|Bc| ≤ 3`) and ANY `Bn` (`|Bn| ≤ 3`) on `S × S` (`S ≤ 23`), the number of
valid offsets `(a, b) ∈ [0, S)²` where `Bc` touches `Bn` is `≤ 3 * 3 * 25 = 225 < 512 = 2^9`! -/
lemma valid_offsets_lt_512 {S off : ℕ} (_hS : S = off + 12) (_hS23 : S ≤ 23)
    {Bc Bn : List Brick2D} {pc : ℕ}
    (hkc : 1 ≤ Bc.length ∧ Bc.length ≤ 3) (hkn : 1 ≤ Bn.length ∧ Bn.length ≤ 3)
    (hpc : pc < numParts Bc.length) (pi : ℕ) :
    (∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
      if transValid Bc pc Bn ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
         (transNextPart Bc pc Bn ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == pi)
      then 1 else 0) < 2 ^ 9 := by
  -- Every valid offset `(a, b)` has `hitBlock 0 j = true` for some `j < Bn.length`, hence some `bc ∈ Bc, bn ∈ Bn` overlap!
  -- Actually for `S = 21`, `21 * 21 = 441 < 512` trivially! For `S = 23`, even ONE overlapping brick pair
  -- has `|ux + bn.x - bc.x| ≤ 3` (at most 7 values of `a`) and `|uy + bn.y - bc.y| ≤ 3` (at most 7 values of `b`),
  -- i.e. at most `7 * 7 = 49` offsets per `(bc, bn)` pair -> `3 * 3 * 49 = 441 < 512`!
  have hsingle : ∀ (bc bn : Brick2D),
      (∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if bc.ov (bn.shift ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))) then 1 else 0) ≤ 49 := by
    intro bc bn
    -- `a` must satisfy `bc.x - bn.x - bn.lx + off < a < bc.x + bc.lx - bn.x + off` (length `≤ 7`)
    let px (a : ℕ) : Prop := bc.x < bn.x + ((a : ℤ) - (off : ℤ)) + bn.lx ∧ bn.x + ((a : ℤ) - (off : ℤ)) < bc.x + bc.lx
    let py (b : ℕ) : Prop := bc.y < bn.y + ((b : ℤ) - (off : ℤ)) + bn.ly ∧ bn.y + ((b : ℤ) - (off : ℤ)) < bc.y + bc.ly
    have ha_card : ((Finset.range S).filter px).card ≤ 7 := by
      have hsub : (Finset.range S).filter px ⊆
          Finset.Ico ((bc.x - bn.x - bn.lx + (off : ℤ) + 1).toNat)
                     ((bc.x - bn.x - bn.lx + (off : ℤ) + 1).toNat + 7) := by
        intro a ha
        simp only [Finset.mem_filter, px] at ha
        rw [Finset.mem_Ico]
        have h1 : bc.lx ≤ 4 := by unfold Brick2D.lx; cases bc.orient <;> decide
        have h2 : bn.lx ≤ 4 := by unfold Brick2D.lx; cases bn.orient <;> decide
        omega
      calc _ ≤ (Finset.Ico _ _).card := Finset.card_le_card hsub
        _ = 7 := by simp
    have hb_card : ((Finset.range S).filter py).card ≤ 7 := by
      have hsub : (Finset.range S).filter py ⊆
          Finset.Ico ((bc.y - bn.y - bn.ly + (off : ℤ) + 1).toNat)
                     ((bc.y - bn.y - bn.ly + (off : ℤ) + 1).toNat + 7) := by
        intro b hb
        simp only [Finset.mem_filter, py] at hb
        rw [Finset.mem_Ico]
        have h1 : bc.ly ≤ 4 := by unfold Brick2D.ly; cases bc.orient <;> decide
        have h2 : bn.ly ≤ 4 := by unfold Brick2D.ly; cases bn.orient <;> decide
        omega
      calc _ ≤ (Finset.Ico _ _).card := Finset.card_le_card hsub
        _ = 7 := by simp
    calc ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
          (if bc.ov (bn.shift ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))) then 1 else 0)
        ≤ ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
          (if px a then 1 else 0) * (if py b then 1 else 0) := by
          apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
          by_cases hov : bc.ov (bn.shift ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))) = true
          · rw [Brick2D.ov_eq_true] at hov
            simp only [Brick2D.shift, Brick2D.lx, Brick2D.ly] at hov
            have hx : px a := ⟨hov.1, hov.2.1⟩
            have hy : py b := ⟨hov.2.2.1, hov.2.2.2⟩
            simp [hx, hy]; split_ifs <;> omega
          · simp [hov]
      _ = ((Finset.range S).filter px).card * ((Finset.range S).filter py).card := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]
      _ ≤ 7 * 7 := Nat.mul_le_mul ha_card hb_card
      _ = 49 := by norm_num
  have hnb0 : 0 < numBlocks Bc.length pc := by
    unfold numParts at hpc; unfold numBlocks; rcases hkc with ⟨h1, h3⟩
    interval_cases Bc.length <;> simp_all <;> interval_cases pc <;> decide
  let ind (i j a b : ℕ) : ℕ :=
    if match Bc[i]?, Bn[j]? with
       | some bc, some bn => bc.ov (bn.shift ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)))
       | _, _ => false
    then 1 else 0
  have hbound :
      (∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc Bn ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc Bn ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == pi)
        then 1 else 0) ≤
      ∑ i ∈ Finset.range Bc.length, ∑ j ∈ Finset.range Bn.length,
        ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S, ind i j a b := by
    have h1 : (∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        if transValid Bc pc Bn ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) &&
           (transNextPart Bc pc Bn ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) == pi)
        then 1 else 0) ≤
      ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        ∑ i ∈ Finset.range Bc.length, ∑ j ∈ Finset.range Bn.length, ind i j a b := by
      apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
      split_ifs with hcond
      · simp only [Bool.and_eq_true] at hcond
        have hv := hcond.1
        simp only [transValid, List.all_eq_true, List.mem_range, List.any_eq_true] at hv
        obtain ⟨j, hj, hhit⟩ := hv 0 hnb0
        simp only [hitBlock, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hhit
        obtain ⟨i, hi, _, hov⟩ := hhit
        have hind1 : ind i j a b = 1 := by dsimp only [ind]; split_ifs; rfl; contradiction
        have hterm : ind i j a b ≤ ∑ j' ∈ Finset.range Bn.length, ind i j' a b :=
          Finset.single_le_sum (f := fun j' => ind i j' a b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
        have hterm2 : (∑ j' ∈ Finset.range Bn.length, ind i j' a b) ≤
            ∑ i' ∈ Finset.range Bc.length, ∑ j' ∈ Finset.range Bn.length, ind i' j' a b :=
          Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range Bn.length, ind i' j' a b)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
        omega
      · exact Nat.zero_le _
    have hswap : (∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S,
        ∑ i ∈ Finset.range Bc.length, ∑ j ∈ Finset.range Bn.length, ind i j a b) =
        ∑ i ∈ Finset.range Bc.length, ∑ j ∈ Finset.range Bn.length,
        ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S, ind i j a b := by
      trans (∑ a ∈ Finset.range S, ∑ i ∈ Finset.range Bc.length, ∑ b ∈ Finset.range S, ∑ j ∈ Finset.range Bn.length, ind i j a b)
      · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      trans (∑ a ∈ Finset.range S, ∑ j ∈ Finset.range Bn.length, ∑ b ∈ Finset.range S, ind i j a b)
      · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      exact Finset.sum_comm
    omega
  have hle_tot : (∑ i ∈ Finset.range Bc.length, ∑ j ∈ Finset.range Bn.length,
      ∑ a ∈ Finset.range S, ∑ b ∈ Finset.range S, ind i j a b) ≤ Bc.length * Bn.length * 49 := by
    calc _ ≤ ∑ i ∈ Finset.range Bc.length, ∑ _j ∈ Finset.range Bn.length, 49 := by
          apply Finset.sum_le_sum; intro i hi
          apply Finset.sum_le_sum; intro j hj
          have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
          simp only [ind, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
          exact hsingle Bc[i] Bn[j]
      _ = Bc.length * Bn.length * 49 := by simp [mul_assoc]
  have h441 : Bc.length * Bn.length * 49 ≤ 3 * 3 * 49 := by nlinarith
  omega

end LegoMu.LB
