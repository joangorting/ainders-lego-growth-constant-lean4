/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LowerBoundChain
public import Mathlib.Tactic

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

/-! ### Fast O(1) `baseContactMaskO1` + Strict CBV `forceBT` + `StateEquiv.comp` -/

/-- Strict CBV forcing for `BucketTables`: guarantees `buildBucketTables` evaluates ONCE per shard! -/
def forceBT {α : Type} (tb : BucketTables) (k : BucketTables → α) : α :=
  forceN tb.T00 fun t00 => forceN tb.T01 fun t01 =>
  forceN tb.T10 fun t10 => forceN tb.T11 fun t11 =>
  forceN tb.T20 fun t20 => forceN tb.T21 fun t21 =>
  forceN tb.V0 fun v0 => forceN tb.V1 fun v1 => forceN tb.V2 fun v2 =>
  forceN tb.V3 fun v3 => forceN tb.V4 fun v4 =>
  forceN tb.m1 fun m1 => forceN tb.m2 fun m2 => forceN tb.m4 fun m4 =>
  forceN tb.m8 fun m8 => forceN tb.m16 fun m16 => forceN tb.m32 fun m32 =>
  forceN tb.m64 fun m64 => forceN tb.m128 fun m128 => forceN tb.m256 fun m256 =>
  forceN tb.m512 fun m512 => forceN tb.lsb fun lsb =>
  k { tb with
      T00 := t00, T01 := t01, T10 := t10, T11 := t11, T20 := t20, T21 := t21,
      V0 := v0, V1 := v1, V2 := v2, V3 := v3, V4 := v4,
      m1 := m1, m2 := m2, m4 := m4, m8 := m8, m16 := m16, m32 := m32,
      m64 := m64, m128 := m128, m256 := m256, m512 := m512, lsb := lsb }

lemma forceBT_eq {α : Type} (tb : BucketTables) (k : BucketTables → α) : forceBT tb k = k tb := by
  cases tb; simp [forceBT, forceN_eq]

/-- O(1) closed-form base contact mask for valid `bn` (`0 ≤ x, x+lx ≤ off+1, 0 ≤ y, y+ly ≤ off+1`):
only `w_x ∈ {3, 5, 7}` bit-shifts (100x faster than `S × S` nested loops)! -/
def baseContactMaskO1 (S off : ℕ) (bn : Brick2D) (oc : Bool) : ℕ :=
  let lxn : ℕ := if bn.orient then 2 else 4
  let lyn : ℕ := if bn.orient then 4 else 2
  let lxc : ℕ := if oc then 2 else 4
  let lyc : ℕ := if oc then 4 else 2
  let a0 : ℕ := off + 1 - bn.x.toNat - lxn
  let b0 : ℕ := off + 1 - bn.y.toNat - lyn
  let wx : ℕ := lxn + lxc - 1
  let wy : ℕ := lyn + lyc - 1
  let row : ℕ := ((1 <<< wy) - 1) <<< b0
  -- Sum `row <<< ((a0 + t) * S)` for `t = 0 .. wx - 1` (`wx ∈ {3, 5, 7}`)
  let baseShift := a0 * S
  let r0 := row <<< baseShift
  let r1 := r0 ||| (row <<< (baseShift + S))
  let r2 := r1 ||| (row <<< (baseShift + 2 * S))
  if wx == 3 then r2
  else
    let r3 := r2 ||| (row <<< (baseShift + 3 * S))
    let r4 := r3 ||| (row <<< (baseShift + 4 * S))
    if wx == 5 then r4
    else
      let r5 := r4 ||| (row <<< (baseShift + 5 * S))
      r5 ||| (row <<< (baseShift + 6 * S))

private lemma testBit_row_shift (row a S i : ℕ) (hS : 0 < S) (hrow : row < 2 ^ S) :
    Nat.testBit (row <<< (a * S)) i = (decide (i / S = a) && Nat.testBit row (i % S)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hge : a * S ≤ i
  · simp only [decide_eq_true hge, Bool.true_and]
    by_cases hq : i / S = a
    · simp only [decide_eq_true hq, Bool.true_and]
      have hsub : i - a * S = i % S := by
        have hdm := Nat.div_add_mod i S
        rw [hq, mul_comm] at hdm; omega
      rw [hsub]
    · simp only [decide_eq_false hq, Bool.false_and]
      have hgt : S ≤ i - a * S := by
        have hdm := Nat.div_add_mod i S
        have hlt : i % S < S := Nat.mod_lt i hS
        have hqgt : a + 1 ≤ i / S := by
          have : a * S ≤ (i / S) * S + i % S := by rw [mul_comm (i / S), hdm]; exact hge
          by_contra hlt2
          have : i / S ≤ a := by omega
          have : i / S < a := by omega
          have : (i / S + 1) * S ≤ a * S := Nat.mul_le_mul_right S (by omega)
          have : (i / S) * S + i % S < (i / S + 1) * S := by rw [add_mul, one_mul]; omega
          omega
        have : (a + 1) * S ≤ (i / S) * S := Nat.mul_le_mul_right S hqgt
        rw [add_mul, one_mul] at this
        have : a * S + S ≤ i := by rw [mul_comm (i / S)] at this; omega
        omega
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hrow (Nat.pow_le_pow_right (by omega) hgt))
  · simp only [decide_eq_false hge, Bool.false_and]
    have hq : i / S ≠ a := by
      intro heq
      have hdm := Nat.div_add_mod i S
      rw [heq, mul_comm] at hdm; omega
    simp [hq]

private lemma testBit_ones_shift (b0 wy k : ℕ) :
    Nat.testBit (((1 <<< wy) - 1) <<< b0) k = decide (b0 ≤ k ∧ k < b0 + wy) := by
  rw [Nat.testBit_shiftLeft, show (1 <<< wy) = 2 ^ wy by rw [Nat.shiftLeft_eq, one_mul]]
  by_cases h1 : b0 ≤ k
  · simp only [decide_eq_true h1, Bool.true_and, Nat.testBit_two_pow_sub_one]
    by_cases h2 : k - b0 < wy
    · simp [h2, show b0 ≤ k ∧ k < b0 + wy by omega]
    · simp [h2, show ¬(b0 ≤ k ∧ k < b0 + wy) by omega]
  · simp [h1]

lemma baseContactMaskO1_eq_baseContactMask {S off : ℕ} (hS : S = off + 12)
    {bn : Brick2D} (hbn : 0 ≤ bn.x ∧ bn.x + bn.lx ≤ (off : ℤ) + 1 ∧ 0 ≤ bn.y ∧ bn.y + bn.ly ≤ (off : ℤ) + 1)
    (oc : Bool) :
    baseContactMaskO1 S off bn oc = baseContactMask S off bn oc := by
  have hSpos : 0 < S := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_baseContactMask hSpos]
  unfold baseContactMaskO1
  set lxn : ℕ := if bn.orient then 2 else 4
  set lyn : ℕ := if bn.orient then 4 else 2
  set lxc : ℕ := if oc then 2 else 4
  set lyc : ℕ := if oc then 4 else 2
  set a0 : ℕ := off + 1 - bn.x.toNat - lxn
  set b0 : ℕ := off + 1 - bn.y.toNat - lyn
  set wx : ℕ := lxn + lxc - 1
  set wy : ℕ := lyn + lyc - 1
  set row : ℕ := ((1 <<< wy) - 1) <<< b0
  have hlxn : (lxn : ℤ) = bn.lx := by cases h : bn.orient <;> simp [lxn, Brick2D.lx, h]
  have hlyn : (lyn : ℤ) = bn.ly := by cases h : bn.orient <;> simp [lyn, Brick2D.ly, h]
  have hxn : (bn.x.toNat : ℤ) = bn.x := Int.toNat_of_nonneg hbn.1
  have hyn : (bn.y.toNat : ℤ) = bn.y := Int.toNat_of_nonneg hbn.2.2.1
  have haw : a0 + wx ≤ S := by
    cases h : bn.orient <;> cases oc <;>
      simp only [lxn, lyn, lxc, a0, wx, h, ↓reduceIte, Bool.false_eq_true] at * <;> omega
  have hbw : b0 + wy ≤ S := by
    cases h : bn.orient <;> cases oc <;>
      simp only [lxn, lyn, lyc, b0, wy, h, ↓reduceIte, Bool.false_eq_true] at * <;> omega
  have hrow_lt : row < 2 ^ S := by
    have h1 : (1 <<< wy) - 1 < 2 ^ wy := by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos wy) (by omega)
    calc row = ((1 <<< wy) - 1) * 2 ^ b0 := Nat.shiftLeft_eq _ _
      _ < 2 ^ wy * 2 ^ b0 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos b0)
      _ = 2 ^ (wy + b0) := (pow_add 2 wy b0).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (by omega)
  have ht_row : ∀ t : ℕ, Nat.testBit (row <<< (a0 * S + t * S)) i =
      (decide (i / S = a0 + t) && decide (b0 ≤ i % S ∧ i % S < b0 + wy)) := by
    intro t
    rw [show a0 * S + t * S = (a0 + t) * S by ring, testBit_row_shift row (a0 + t) S i hSpos hrow_lt,
        testBit_ones_shift]
  have ht_row0 : Nat.testBit (row <<< (a0 * S)) i =
      (decide (i / S = a0) && decide (b0 ≤ i % S ∧ i % S < b0 + wy)) := by
    rw [testBit_row_shift row a0 S i hSpos hrow_lt, testBit_ones_shift]
  have ht_row1 : Nat.testBit (row <<< (a0 * S + S)) i =
      (decide (i / S = a0 + 1) && decide (b0 ≤ i % S ∧ i % S < b0 + wy)) := by
    simpa [one_mul] using ht_row 1
  have h_lhs : Nat.testBit (
      let baseShift := a0 * S
      let r0 := row <<< baseShift
      let r1 := r0 ||| (row <<< (baseShift + S))
      let r2 := r1 ||| (row <<< (baseShift + 2 * S))
      if wx == 3 then r2
      else
        let r3 := r2 ||| (row <<< (baseShift + 3 * S))
        let r4 := r3 ||| (row <<< (baseShift + 4 * S))
        if wx == 5 then r4
        else
          let r5 := r4 ||| (row <<< (baseShift + 5 * S))
          r5 ||| (row <<< (baseShift + 6 * S))) i =
      decide (a0 ≤ i / S ∧ i / S < a0 + wx ∧ b0 ≤ i % S ∧ i % S < b0 + wy) := by
    cases ho : bn.orient <;> cases oc
    · have hwx : wx = 7 := by simp [wx, lxn, lxc, ho]
      rw [hwx]; dsimp only
      simp only [show (7 == 3) = false by rfl, show (7 == 5) = false by rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.testBit_lor, ht_row0, ht_row1, ht_row 2, ht_row 3, ht_row 4, ht_row 5, ht_row 6]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hwx : wx = 5 := by simp [wx, lxn, lxc, ho]
      rw [hwx]; dsimp only
      simp only [show (5 == 3) = false by rfl, show (5 == 5) = true by rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.testBit_lor, ht_row0, ht_row1, ht_row 2, ht_row 3, ht_row 4]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hwx : wx = 5 := by simp [wx, lxn, lxc, ho]
      rw [hwx]; dsimp only
      simp only [show (5 == 3) = false by rfl, show (5 == 5) = true by rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.testBit_lor, ht_row0, ht_row1, ht_row 2, ht_row 3, ht_row 4]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hwx : wx = 3 := by simp [wx, lxn, lxc, ho]
      rw [hwx]; dsimp only
      simp only [show (3 == 3) = true by rfl, ↓reduceIte,
        Nat.testBit_lor, ht_row0, ht_row1, ht_row 2]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
  rw [h_lhs]
  by_cases hi : i < S * S
  · simp only [hi, ↓reduceIte]
    unfold Brick2D.ov Brick2D.shift Brick2D.lx Brick2D.ly
    cases ho : bn.orient <;> cases oc <;>
      simp only [lxn, lyn, lxc, lyc, a0, b0, wx, wy, ho, ↓reduceIte, Bool.false_eq_true] at * <;>
      (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)
  · simp only [hi, ↓reduceIte]
    have hq_ge : S ≤ i / S := by
      by_contra hlt
      have : i / S < S := by omega
      have hdm := Nat.div_add_mod i S
      have hmod := Nat.mod_lt i hSpos
      have : (i / S + 1) * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
      rw [add_mul, one_mul] at this
      have : i < S * S := by rw [mul_comm (i / S)] at this; omega
      exact hi this
    simp only [decide_eq_false_iff_not]; omega

/-- O(1)-mask version of `buildBucketTables` proven strictly equal to `buildBucketTables`! -/
def buildBucketTablesFast (kn L S off dPow : ℕ) (t : LBTree RawEntry) : BucketTables :=
  { kn := kn, L := L, S := S, off := off, dPow := dPow
    T00 := t.pack L (fun e => match e.shape[0]? with | some b => baseContactMaskO1 S off b false | none => 0)
    T01 := t.pack L (fun e => match e.shape[0]? with | some b => baseContactMaskO1 S off b true  | none => 0)
    T10 := if kn ≥ 2 then t.pack L (fun e => match e.shape[1]? with | some b => baseContactMaskO1 S off b false | none => 0) else 0
    T11 := if kn ≥ 2 then t.pack L (fun e => match e.shape[1]? with | some b => baseContactMaskO1 S off b true  | none => 0) else 0
    T20 := if kn ≥ 3 then t.pack L (fun e => match e.shape[2]? with | some b => baseContactMaskO1 S off b false | none => 0) else 0
    T21 := if kn ≥ 3 then t.pack L (fun e => match e.shape[2]? with | some b => baseContactMaskO1 S off b true  | none => 0) else 0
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

lemma buildBucketTablesFast_eq {kn L S off dPow : ℕ} {t : LBTree RawEntry}
    (ht_ws : t.wellSized = true)
    (hS : S = off + 12)
    (hvalid : ∀ r < t.size, ∀ b ∈ (t.get r).shape,
      0 ≤ b.x ∧ b.x + b.lx ≤ (off : ℤ) + 1 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ (off : ℤ) + 1) :
    buildBucketTablesFast kn L S off dPow t = buildBucketTables kn L S off dPow t := by
  have hSpos : 0 < S := by omega
  have hpack_eq : ∀ (j : ℕ) (oc : Bool),
      t.pack L (fun e => match e.shape[j]? with | some b => baseContactMaskO1 S off b oc | none => 0) =
      t.pack L (fun e => match e.shape[j]? with | some b => baseContactMaskFast S off b oc | none => 0) := by
    intro j oc
    rw [LBTree.pack_eq_packLanes L _ t ht_ws, LBTree.pack_eq_packLanes L _ t ht_ws]
    unfold packLanes; apply Finset.sum_congr rfl; intro r hr
    have hr' := Finset.mem_range.mp hr
    congr 1; dsimp only
    cases hget : (t.get r).shape[j]? with
    | none => rfl
    | some b =>
      dsimp only
      have hb_mem : b ∈ (t.get r).shape := List.mem_of_getElem? hget
      rw [baseContactMaskO1_eq_baseContactMask hS (hvalid r hr' b hb_mem), baseContactMaskFast_eq hSpos]
  unfold buildBucketTablesFast buildBucketTables
  dsimp only
  simp only [hpack_eq]
  rfl

/-- Composition of `StateEquiv` along `isomComp I₂ I₁`. -/
lemma StateEquiv.comp {I₂ I₁ : Isom2D} {B₁ B₂ B₃ : List Brick2D} {p₁ p₂ p₃ : ℕ}
    (h₂ : StateEquiv I₂ B₂ p₂ B₃ p₃) (h₁ : StateEquiv I₁ B₁ p₁ B₂ p₂) :
    StateEquiv (isomComp I₂ I₁) B₁ p₁ B₃ p₃ := by
  obtain ⟨hlen₁, sx₁, sy₁, σ₁, τ₁, hτσ₁, hστ₁, hmap₁, hiff₁⟩ := h₁
  obtain ⟨hlen₂, sx₂, sy₂, σ₂, τ₂, hτσ₂, hστ₂, hmap₂, hiff₂⟩ := h₂
  let σ (i : Fin B₁.length) : Fin B₁.length :=
    ⟨(σ₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩).val,
     Nat.lt_of_lt_of_eq (σ₂ ⟨(σ₁ i).val, _⟩).isLt hlen₁.symm⟩
  let τ (j : Fin B₁.length) : Fin B₁.length :=
    τ₁ ⟨(τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (τ₂ ⟨j.val, _⟩).isLt hlen₁.symm⟩
  refine ⟨hlen₁.trans hlen₂, I₂.fx sx₁ sy₁ + sx₂, I₂.fy sx₁ sy₁ + sy₂, σ, τ, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [σ, τ]
    have h2 : τ₂ (σ₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩) =
        ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩ := hτσ₂ _
    have h2v : (τ₂ ⟨(σ₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq (σ₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩).isLt hlen₁.symm) hlen₁⟩).val = (σ₁ i).val :=
      congrArg Fin.val h2
    have hfin : (⟨(τ₂ ⟨(σ₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq (σ₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩).isLt hlen₁.symm) hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (τ₂ ⟨(σ₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq (σ₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩).isLt hlen₁.symm) hlen₁⟩).isLt hlen₁.symm⟩ : Fin B₁.length) = σ₁ i :=
      Fin.ext h2v
    rw [hfin, hτσ₁]
  · intro j; apply Fin.ext; dsimp only [σ, τ]
    have h1 : σ₁ (τ₁ ⟨(τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).isLt hlen₁.symm⟩) =
        ⟨(τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).isLt hlen₁.symm⟩ := hστ₁ _
    have h1v : (σ₁ (τ₁ ⟨(τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).isLt hlen₁.symm⟩)).val =
        (τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).val := congrArg Fin.val h1
    have hfin : (⟨(σ₁ (τ₁ ⟨(τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).isLt hlen₁.symm⟩)).val,
        Nat.lt_of_lt_of_eq (σ₁ (τ₁ ⟨(τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).val,
        Nat.lt_of_lt_of_eq (τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩).isLt hlen₁.symm⟩)).isLt hlen₁⟩ : Fin B₂.length) =
        τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩ :=
      Fin.ext h1v
    have h2 : (σ₂ (τ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩)).val = j.val :=
      congrArg Fin.val (hστ₂ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen₁⟩)
    rw [hfin]
    exact h2
  · intro i
    have hm1 := hmap₁ i
    have hm2 := hmap₂ ⟨(σ₁ i).val, Nat.lt_of_lt_of_eq (σ₁ i).isLt hlen₁⟩
    dsimp only [σ, isomComp, Function.comp_apply] at hm2 ⊢
    rw [hm2, hm1, I₂.shift_f]
    ext <;> simp [Brick2D.shift] <;> ring
  · intro i₁ i₂
    have h2 := hiff₂ ⟨(σ₁ i₁).val, Nat.lt_of_lt_of_eq (σ₁ i₁).isLt hlen₁⟩
                     ⟨(σ₁ i₂).val, Nat.lt_of_lt_of_eq (σ₁ i₂).isLt hlen₁⟩
    exact h2.trans (hiff₁ i₁ i₂)

/-! ### Compact Encoding & Fast Tree-Traversal Checkers for `LBCertData` -/

/-- Decode a 9-bit packed 2D brick `c = x * 32 + y * 2 + o` (`0 ≤ x, y < 16`). -/
def decB2 (c : ℕ) : Brick2D :=
  ⟨((c / 32 : ℕ) : ℤ), (((c / 2) % 16 : ℕ) : ℤ), c % 2 == 1⟩

def mkE1 (b0 w0 : ℕ) : RawEntry := { shape := [decB2 b0], w0 := w0 }
def mkE2 (b0 b1 w0 w1 : ℕ) : RawEntry := { shape := [decB2 b0, decB2 b1], w0 := w0, w1 := w1 }
def mkE3 (b0 b1 b2 w0 w1 w2 w3 w4 : ℕ) : RawEntry :=
  { shape := [decB2 b0, decB2 b1, decB2 b2], w0 := w0, w1 := w1, w2 := w2, w3 := w3, w4 := w4 }

/-- O(log N) cached-size lookup using `sz` stored in `.node sz l r` (proven equal to `t.get` when `t.wellSized = true`). -/
def LBTree.getFast {α : Type} [Inhabited α] : LBTree α → ℕ → α
  | .leaf v, _ => v
  | .node sz l r, i => if i < sz then l.getFast i else r.getFast (i - sz)

lemma LBTree.getFast_eq_get {α : Type} [Inhabited α] {t : LBTree α} (hw : t.wellSized = true) :
    ∀ i, t.getFast i = t.get i := by
  induction t with
  | leaf v => intro _; rfl
  | node sz l r ihl ihr =>
    simp only [wellSized, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨⟨hsz, hwl⟩, hwr⟩ := hw
    subst hsz
    intro i
    simp only [getFast, get]
    split_ifs
    · exact ihl hwl i
    · exact ihr hwr (i - l.size)

/-- O(log N) leftmost leaf (proven equal to `t.get 0`, zero `l.size` recomputation!). -/
def LBTree.firstLeaf {α : Type} : LBTree α → α
  | .leaf v => v
  | .node _ l _ => l.firstLeaf

lemma LBTree.firstLeaf_eq_get0 {α : Type} [Inhabited α] (t : LBTree α) :
    t.firstLeaf = t.get 0 := by
  induction t with
  | leaf v => rfl
  | node sz l r ihl _ =>
    have hpos : 0 < l.size := by
      clear * - l
      induction l with
      | leaf _ => exact Nat.zero_lt_one
      | node _ l1 r1 ih1 _ => simp only [size]; omega
    simp only [firstLeaf, get, hpos, ↓reduceIte, ihl]

/-- Strictly increasing lexicographic comparison on `List Brick2D`. -/
def lexLtShape : List Brick2D → List Brick2D → Bool
  | [], _ :: _ => true
  | a :: t₁, b :: t₂ => if a == b then lexLtShape t₁ t₂ else a.lexLt b
  | _, _ => false

lemma lexLtShape_irrefl (s : List Brick2D) : lexLtShape s s = false := by
  induction s with
  | nil => rfl
  | cons a t ih => simp [lexLtShape, ih]

lemma lexLtShape_trans {s₁ s₂ s₃ : List Brick2D}
    (h1 : lexLtShape s₁ s₂ = true) (h2 : lexLtShape s₂ s₃ = true) :
    lexLtShape s₁ s₃ = true := by
  induction s₁ generalizing s₂ s₃ with
  | nil =>
    cases s₂ with
    | nil => simp [lexLtShape] at h1
    | cons _ _ => cases s₃ with | nil => simp [lexLtShape] at h2 | cons _ _ => rfl
  | cons a t₁ ih =>
    cases s₂ with
    | nil => simp [lexLtShape] at h1
    | cons b t₂ =>
      cases s₃ with
      | nil => simp [lexLtShape] at h2
      | cons c t₃ =>
        simp only [lexLtShape] at h1 h2 ⊢
        by_cases hab : a == b
        · simp only [hab, ↓reduceIte] at h1
          have heq1 : a = b := beq_iff_eq.mp hab
          subst heq1
          by_cases hbc : a == c
          · simp only [hbc, ↓reduceIte] at h2 ⊢; exact ih h1 h2
          · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h2
        · simp only [hab, Bool.false_eq_true, ↓reduceIte] at h1
          by_cases hbc : b == c
          · have heq2 : b = c := beq_iff_eq.mp hbc
            subst heq2; simp [hab, h1]
          · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h2
            have hac : a.lexLt c = true := Brick2D.lexLt_trans h1 h2
            have hne : (a == c) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [Brick2D.lexLt_irrefl] at hac
            simp [hne, hac]

/-- Check every leaf of an `LBTree` satisfies predicate `p` in depth `≤ 15` (zero deep linear recursion!). -/
def LBTree.allLeaves {α : Type} (p : α → Bool) : LBTree α → Bool
  | .leaf v => p v
  | .node _ l r => l.allLeaves p && r.allLeaves p

lemma LBTree.allLeaves_spec {α : Type} [Inhabited α] {p : α → Bool} {t : LBTree α}
    (h : t.allLeaves p = true) : ∀ r < t.size, p (t.get r) = true := by
  induction t with
  | leaf v => intro r _; simpa [allLeaves, get] using h
  | node sz l r ihl ihr =>
    simp only [allLeaves, Bool.and_eq_true] at h
    intro i hi
    simp only [size] at hi
    unfold get
    split_ifs with hlt
    · exact ihl h.1 i hlt
    · exact ihr h.2 (i - l.size) (by omega)

/-- Check an `LBTree RawEntry` has strictly increasing `shape` across all leaves (returning `(ok, first, last)`). -/
def LBTree.strictlyIncAux : LBTree RawEntry → Bool × List Brick2D × List Brick2D
  | .leaf e => (true, e.shape, e.shape)
  | .node _ l r =>
    let (okL, minL, maxL) := l.strictlyIncAux
    let (okR, minR, maxR) := r.strictlyIncAux
    (okL && okR && lexLtShape maxL minR, minL, maxR)

lemma LBTree.size_pos {α : Type} (t : LBTree α) : 0 < t.size := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node _ l r ihl ihr => simp only [size]; omega

lemma LBTree.strictlyInc_spec {t : LBTree RawEntry} (h : t.strictlyIncAux.1 = true) :
    (∀ i < t.size, i = 0 ∨ lexLtShape t.strictlyIncAux.2.1 (t.get i).shape = true) ∧
    (∀ i < t.size, i + 1 = t.size ∨ lexLtShape (t.get i).shape t.strictlyIncAux.2.2 = true) ∧
    (t.get 0).shape = t.strictlyIncAux.2.1 ∧
    (t.get (t.size - 1)).shape = t.strictlyIncAux.2.2 ∧
    (∀ i j, i < j → j < t.size → lexLtShape (t.get i).shape (t.get j).shape = true) := by
  induction t with
  | leaf e =>
    refine ⟨fun i hi => Or.inl (by change i < 1 at hi; omega),
            fun i hi => Or.inl (by change i < 1 at hi; change i + 1 = 1; omega),
            rfl, rfl, fun i j hij hj => by change j < 1 at hj; omega⟩
  | node sz l r ihl ihr =>
    simp only [strictlyIncAux, Bool.and_eq_true] at h
    obtain ⟨⟨hokL, hokR⟩, hmid⟩ := h
    obtain ⟨hminL, hmaxL, hfL, hlL, hordL⟩ := ihl hokL
    obtain ⟨hminR, hmaxR, hfR, hlR, hordR⟩ := ihr hokR
    have hszL_pos : 0 < l.size := l.size_pos
    have hszR_pos : 0 < r.size := r.size_pos
    have hlt_cross : ∀ i < l.size, ∀ j < r.size, lexLtShape (l.get i).shape (r.get j).shape = true := by
      intro i hi j hj
      have h1 : (l.get i).shape = l.strictlyIncAux.2.2 ∨ lexLtShape (l.get i).shape l.strictlyIncAux.2.2 = true := by
        rcases hmaxL i hi with heq | hlt
        · left; have : i = l.size - 1 := by omega
          rw [this, hlL]
        · right; exact hlt
      have h2 : r.strictlyIncAux.2.1 = (r.get j).shape ∨ lexLtShape r.strictlyIncAux.2.1 (r.get j).shape = true := by
        rcases hminR j hj with rfl | hlt
        · left; exact hfR.symm
        · right; exact hlt
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, ← h2]; exact hmid
      · rw [h1]; exact lexLtShape_trans hmid h2
      · rw [← h2]; exact lexLtShape_trans h1 hmid
      · exact lexLtShape_trans (lexLtShape_trans h1 hmid) h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp only [size] at hi; simp only [strictlyIncAux, get]
      split_ifs with hlt
      · exact hminL i hlt
      · right
        have h0lt : 0 < l.size := hszL_pos
        rw [← hfL]; exact hlt_cross 0 h0lt (i - l.size) (by omega)
    · intro i hi; simp only [size] at hi; simp only [strictlyIncAux, get]
      split_ifs with hlt
      · right
        rw [← hlR]; exact hlt_cross i hlt (r.size - 1) (by omega)
      · rcases hmaxR (i - l.size) (by omega) with heq | hlt2
        · left; simp [size]; omega
        · right; exact hlt2
    · simp [strictlyIncAux, get, hszL_pos, hfL]
    · simp only [strictlyIncAux, size, get]
      have hge : ¬(l.size + r.size - 1 < l.size) := by omega
      have hsub : l.size + r.size - 1 - l.size = r.size - 1 := by omega
      simp [hge, hsub, hlR]
    · intro i j hij hj; simp only [size] at hj; simp only [get]
      split_ifs with hi hj'
      · exact hordL i j hij hj'
      · exact hlt_cross i hi (j - l.size) (by omega)
      · omega
      · exact hordR (i - l.size) (j - l.size) (by omega) (by omega)

lemma LBTree.nodup_of_strictlyInc {t : LBTree RawEntry} (h : t.strictlyIncAux.1 = true) :
    ∀ r₁ < t.size, ∀ r₂ < t.size, (t.get r₁).shape = (t.get r₂).shape → r₁ = r₂ := by
  have hord := (LBTree.strictlyInc_spec h).2.2.2.2
  intro r₁ hr₁ r₂ hr₂ heq
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have h1 := hord r₁ r₂ hlt hr₂; rw [heq, lexLtShape_irrefl] at h1; contradiction
  · rfl
  · have h1 := hord r₂ r₁ hgt hr₁; rw [heq, lexLtShape_irrefl] at h1; contradiction

/-- Fast `O(R)` BST-search membership test on a strictly-increasing `LBTree RawEntry`! -/
def LBTree.memSorted (s : List Brick2D) : LBTree RawEntry → Bool
  | .leaf e => e.shape == s
  | .node _ l r =>
    if lexLtShape s r.firstLeaf.shape then l.memSorted s else r.memSorted s

lemma LBTree.memSorted_spec {t : LBTree RawEntry} (h : t.strictlyIncAux.1 = true) (s : List Brick2D) :
    t.memSorted s = false → ∀ r < t.size, (t.get r).shape ≠ s := by
  induction t with
  | leaf e =>
    intro hm r hr heq
    simp only [memSorted, beq_eq_false_iff_ne] at hm
    simp only [get] at heq
    exact hm heq
  | node sz l r ihl ihr =>
    simp only [strictlyIncAux, Bool.and_eq_true] at h
    obtain ⟨⟨hokL, hokR⟩, hmid⟩ := h
    have hspL := LBTree.strictlyInc_spec hokL
    have hspR := LBTree.strictlyInc_spec hokR
    intro hm i hi heq
    simp only [size] at hi
    simp only [memSorted, LBTree.firstLeaf_eq_get0] at hm
    split_ifs at hm with hlt
    · unfold get at heq
      split_ifs at heq with hiL
      · exact ihl hokL hm i hiL heq
      · -- `s < (r.get 0).shape`, yet `(r.get (i - l.size)).shape = s`! Contradiction with sortedness of `r`!
        rcases hspR.1 (i - l.size) (by omega) with hz | hgt
        · rw [hz] at heq; rw [heq, lexLtShape_irrefl] at hlt; contradiction
        · rw [← hspR.2.2.1, heq] at hgt
          have hcontra := lexLtShape_trans hlt hgt
          rw [lexLtShape_irrefl] at hcontra; contradiction
    · unfold get at heq
      split_ifs at heq with hiL
      · -- `¬(s < (r.get 0).shape)`, yet `(l.get i).shape = s ≤ maxL < minR = (r.get 0).shape`!
        have hlt_r0 : lexLtShape (l.get i).shape (r.get 0).shape = true := by
          rw [hspR.2.2.1]
          rcases hspL.2.1 i hiL with hlast | hltL
          · have : i = l.size - 1 := by omega
            rw [this, hspL.2.2.2.1]; exact hmid
          · exact lexLtShape_trans hltL hmid
        rw [heq] at hlt_r0; exact hlt hlt_r0
      · exact ihr hokR hm (i - l.size) (by omega) heq

/-- Fast `O(R₁ log R₂)` disjointness check between two sorted `LBTree RawEntry`s! -/
def LBTree.disjointSorted (t₁ t₂ : LBTree RawEntry) : Bool :=
  t₁.allLeaves (fun e => !t₂.memSorted e.shape)

lemma LBTree.disjointSorted_spec {t₁ t₂ : LBTree RawEntry}
    (h₂ : t₂.strictlyIncAux.1 = true) (hd : t₁.disjointSorted t₂ = true) :
    ∀ r₁ < t₁.size, ∀ r₂ < t₂.size, (t₁.get r₁).shape ≠ (t₂.get r₂).shape := by
  intro r₁ hr₁ r₂ hr₂ heq
  have hm := LBTree.allLeaves_spec hd r₁ hr₁
  simp only [Bool.not_eq_true'] at hm
  exact LBTree.memSorted_spec h₂ (t₁.get r₁).shape hm r₂ hr₂ heq.symm

/-! ### Fast O(R) Witness Verification for `BucketClosed` and `StateEquiv`! -/

/-- Decode a permutation of `Fin k` (`k ∈ {1, 2, 3}`) from a code `∈ 0..5` (`S₃` has 6 elements!). -/
def permFn (k code i : ℕ) : ℕ :=
  if k == 1 then 0
  else if k == 2 then (if code == 0 then i else 1 - i)
  else
    match code with
    | 0 => i
    | 1 => if i == 0 then 0 else if i == 1 then 2 else 1
    | 2 => if i == 0 then 1 else if i == 1 then 0 else 2
    | 3 => if i == 0 then 1 else if i == 1 then 2 else 0
    | 4 => if i == 0 then 2 else if i == 1 then 0 else 1
    | _ => if i == 0 then 2 else if i == 1 then 1 else 0

def invPermCode (k code : ℕ) : ℕ :=
  if k == 1 then 0
  else if k == 2 then (if code == 0 then 0 else 1)
  else match code with | 3 => 4 | 4 => 3 | c => c

lemma permFn_lt {k code i : ℕ} (hk : 1 ≤ k ∧ k ≤ 3) (hi : i < k) : permFn k code i < k := by
  rcases hk with ⟨h1, h3⟩
  interval_cases k
  · simp [permFn]
  · simp only [permFn, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · rcases code with _ | _ | _ | _ | _ | _ <;>
    simp only [permFn, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte] <;>
    (try split_ifs) <;> omega

lemma permFn_inv {k code i : ℕ} (hk : 1 ≤ k ∧ k ≤ 3) (hcode : code < 6) (hi : i < k) :
    permFn k (invPermCode k code) (permFn k code i) = i ∧
    permFn k code (permFn k (invPermCode k code) i) = i := by
  rcases hk with ⟨h1, h3⟩
  interval_cases k <;> interval_cases code <;> interval_cases i <;> decide

/-- Explicit computational `pushPart` matching `exists_pushPart` for `k ∈ {1, 2, 3}`! -/
def pushPartCode (k code p1 : ℕ) : ℕ :=
  if k == 1 then 0
  else if k == 2 then p1
  else
    let inv := invPermCode 3 code
    let a := partBlock 3 p1 (permFn 3 inv 0)
    let b := partBlock 3 p1 (permFn 3 inv 1)
    let c := partBlock 3 p1 (permFn 3 inv 2)
    if a == b && a == c then 0
    else if a == b then 1
    else if a == c then 2
    else if b == c then 3
    else 4

lemma pushPartCode_spec {k code p1 : ℕ} (hk : 1 ≤ k ∧ k ≤ 3) (hcode : code < 6) (hp1 : p1 < numParts k) :
    pushPartCode k code p1 < numParts k ∧
    ∀ j1 j2 : Fin k,
      partBlock k (pushPartCode k code p1) (permFn k code j1.val) =
        partBlock k (pushPartCode k code p1) (permFn k code j2.val) ↔
      partBlock k p1 j1.val = partBlock k p1 j2.val := by
  rcases hk with ⟨h1, h3⟩
  interval_cases k
  · simp [numParts] at hp1; subst hp1; interval_cases code <;> refine ⟨by decide, fun j1 j2 => ?_⟩ <;> fin_cases j1 <;> fin_cases j2 <;> decide
  · simp [numParts] at hp1; interval_cases code <;> interval_cases p1 <;> refine ⟨by decide, fun j1 j2 => ?_⟩ <;> fin_cases j1 <;> fin_cases j2 <;> decide
  · simp [numParts] at hp1; interval_cases code <;> interval_cases p1 <;> refine ⟨by decide, fun j1 j2 => ?_⟩ <;> fin_cases j1 <;> fin_cases j2 <;> decide

/-- Compact packed witness `w = r' * 32768 + (tx + 32) * 512 + (ty + 32) * 8 + code`
for one generator image of `t.get r` (`tx, ty ∈ [-32, 31]`, `code ∈ 0..5`). -/
def checkGenEntry (I : Isom2D) (kn szT : ℕ) (t : LBTree RawEntry) (e : RawEntry) (w : ℕ) : Bool :=
  let r' : ℕ := w / 32768
  let tx : ℤ := (((w / 512) % 64 : ℕ) : ℤ) - 32
  let ty : ℤ := (((w / 8) % 64 : ℕ) : ℤ) - 32
  let code : ℕ := w % 8
  decide (r' < szT ∧ code < 6) &&
  let e' := t.getFast r'
  (List.range kn).all (fun j => e'.shape[permFn kn code j]? == (e.shape[j]?).map (fun b => (I.f b).shift tx ty)) &&
  (List.range (numParts kn)).all (fun p1 => e'.weight (pushPartCode kn code p1) == e.weight p1)

/-- Zip-check an `LBTree RawEntry` against a same-shaped witness `LBTree`! -/
def LBTree.zipAll {α β : Type} (p : α → β → Bool) : LBTree α → LBTree β → Bool
  | .leaf a, .leaf b => p a b
  | .node _ l1 r1, .node _ l2 r2 => l1.zipAll p l2 && r1.zipAll p r2
  | _, _ => false

lemma LBTree.zipAll_spec {α β : Type} [Inhabited α] [Inhabited β] {p : α → β → Bool}
    {t1 : LBTree α} {t2 : LBTree β} (h : t1.zipAll p t2 = true) :
    t1.size = t2.size ∧ ∀ r < t1.size, p (t1.get r) (t2.get r) = true := by
  induction t1 generalizing t2 with
  | leaf a =>
    cases t2 with
    | leaf b => exact ⟨rfl, fun r _ => by simpa [zipAll, get] using h⟩
    | node _ _ _ => simp [zipAll] at h
  | node _ l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => simp [zipAll] at h
    | node _ l2 r2 =>
      simp only [zipAll, Bool.and_eq_true] at h
      obtain ⟨hszL, hL⟩ := ihl h.1
      obtain ⟨hszR, hR⟩ := ihr h.2
      refine ⟨by simp [size, hszL, hszR], fun i hi => ?_⟩
      simp only [size] at hi; unfold get
      split_ifs with h1 h2
      · exact hL i h1
      · omega
      · omega
      · rw [← hszL]; exact hR (i - l1.size) (by omega)

/-- Proves `BucketClosed I kn t` directly from a single `decide +kernel` call on `t.zipAll (checkGenEntry I kn t) wits`! -/
lemma bucketClosed_of_zipAll {I : Isom2D} {kn szT : ℕ} (hkn : 1 ≤ kn ∧ kn ≤ 3)
    {t : LBTree RawEntry} {wits : LBTree ℕ}
    (hws : t.wellSized = true) (hsz : t.size = szT)
    (h : t.zipAll (checkGenEntry I kn szT t) wits = true) :
    BucketClosed I kn t := by
  have hspec := (LBTree.zipAll_spec h).2
  intro r hr
  have hc := hspec r hr
  set w : ℕ := wits.get r
  set r' : ℕ := w / 32768
  set tx : ℤ := (((w / 512) % 64 : ℕ) : ℤ) - 32
  set ty : ℤ := (((w / 8) % 64 : ℕ) : ℤ) - 32
  set code : ℕ := w % 8
  simp only [checkGenEntry, LBTree.getFast_eq_get hws, ← hsz, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  obtain ⟨⟨hr', hcode⟩, hsh, hw⟩ := hc
  let π (j : Fin kn) : Fin kn := ⟨permFn kn code j.val, permFn_lt hkn j.isLt⟩
  let ρ (j : Fin kn) : Fin kn := ⟨permFn kn (invPermCode kn code) j.val, permFn_lt hkn j.isLt⟩
  refine ⟨r', hr', tx, ty, π, ρ,
    fun j => Fin.ext (permFn_inv hkn hcode j.isLt).1,
    fun j => Fin.ext (permFn_inv hkn hcode j.isLt).2,
    fun j => hsh j.val j.isLt, ?_⟩
  intro p1 p2 hp1 hp2 hiff
  have hpp := pushPartCode_spec hkn hcode hp1
  have hpeq : p2 = pushPartCode kn code p1 := by
    apply part_eq_of_partBlock_iff hkn hpp.1 hp2
    intro a b
    have h1 := hiff (ρ a) (ρ b)
    have h2 := hpp.2 (ρ a) (ρ b)
    have hπρa : permFn kn code (ρ a).val = a.val := (permFn_inv hkn hcode a.isLt).2
    have hπρb : permFn kn code (ρ b).val = b.val := (permFn_inv hkn hcode b.isLt).2
    dsimp only [π] at h1
    rw [hπρa, hπρb] at h1 h2
    exact h1.trans h2.symm
  rw [hpeq]
  exact hw p1 hp1

/-- Check `StateEquiv (isomD4 g)` from `(B1, p1)` to `(B2, p2)` with witness `(g, sx, sy, code)`! -/
def checkStateEquiv (B1 : List Brick2D) (p1 : ℕ) (B2 : List Brick2D) (p2 : ℕ) (g : ℕ) (sx sy : ℤ) (code : ℕ) : Bool :=
  let k := B1.length
  decide (1 ≤ k ∧ k ≤ 3 ∧ B2.length = k ∧ code < 6 ∧ p1 < numParts k ∧ p2 = pushPartCode k code p1) &&
  (List.range k).all (fun i => B2[permFn k code i]? == (B1[i]?).map (fun b => (Brick2D.d4 g b).shift sx sy))

lemma stateEquiv_of_check {B1 B2 : List Brick2D} {p1 p2 g : ℕ} {sx sy : ℤ} {code : ℕ}
    (h : checkStateEquiv B1 p1 B2 p2 g sx sy code = true) :
    StateEquiv (isomD4 g) B1 p1 B2 p2 := by
  simp only [checkStateEquiv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨hk1, hk3, hlen2, hcode, hp1, hp2⟩, hsh⟩ := h
  have hk : 1 ≤ B1.length ∧ B1.length ≤ 3 := ⟨hk1, hk3⟩
  let σ (i : Fin B1.length) : Fin B1.length := ⟨permFn B1.length code i.val, permFn_lt hk i.isLt⟩
  let τ (i : Fin B1.length) : Fin B1.length := ⟨permFn B1.length (invPermCode B1.length code) i.val, permFn_lt hk i.isLt⟩
  refine ⟨hlen2.symm, sx, sy, σ, τ,
    fun i => Fin.ext (permFn_inv hk hcode i.isLt).1,
    fun i => Fin.ext (permFn_inv hk hcode i.isLt).2, ?_, ?_⟩
  · intro i
    have hsi := hsh i.val i.isLt
    have hσlt : (σ i).val < B2.length := by rw [hlen2]; exact (σ i).isLt
    rw [List.getElem?_eq_getElem hσlt, List.getElem?_eq_getElem i.isLt, Option.map_some, Option.some.injEq] at hsi
    rw [isomD4_f]
    exact hsi
  · intro i1 i2
    rw [hlen2, hp2]
    exact (pushPartCode_spec hk hcode hp1).2 i1 i2

end LegoMu.LB
