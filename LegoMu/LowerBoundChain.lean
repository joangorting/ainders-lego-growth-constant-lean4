/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LowerBoundCore
public import LegoMu.Limits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace LegoMu.LB

open scoped BigOperators
open LegoMu

/-! ### Part 1: Isometric Symmetry (`D₄`) and One-Sided Bucket Sum Invariance -/

/-- A 2D rigid isometry of brick coordinates (e.g. `rot90`, `reflX`, or any `d4 g`). -/
structure Isom2D where
  f : Brick2D → Brick2D
  fx : ℤ → ℤ → ℤ
  fy : ℤ → ℤ → ℤ
  ov_f : ∀ a b, (f a).ov (f b) = a.ov b
  shift_f : ∀ dx dy c, f (c.shift dx dy) = (f c).shift (fx dx dy) (fy dx dy)
  inj_f : Function.Injective f
  inj_shift : Function.Injective (fun p : ℤ × ℤ => (fx p.1 p.2, fy p.1 p.2))
  surj_shift : ∀ sx sy : ℤ, ∃ dx dy : ℤ, fx dx dy = sx ∧ fy dx dy = sy

def isomId : Isom2D where
  f := id
  fx := fun dx _ => dx
  fy := fun _ dy => dy
  ov_f := fun _ _ => rfl
  shift_f := fun _ _ _ => rfl
  inj_f := Function.injective_id
  inj_shift := Function.injective_id
  surj_shift := fun sx sy => ⟨sx, sy, rfl, rfl⟩

def isomComp (I₂ I₁ : Isom2D) : Isom2D where
  f := I₂.f ∘ I₁.f
  fx := fun dx dy => I₂.fx (I₁.fx dx dy) (I₁.fy dx dy)
  fy := fun dx dy => I₂.fy (I₁.fx dx dy) (I₁.fy dx dy)
  ov_f := fun a b => by simp [I₂.ov_f, I₁.ov_f]
  shift_f := fun dx dy c => by simp [Function.comp, I₁.shift_f, I₂.shift_f]
  inj_f := I₂.inj_f.comp I₁.inj_f
  inj_shift := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => I₁.inj_shift (I₂.inj_shift h)
  surj_shift := fun sx sy => by
    obtain ⟨mx, my, hm1, hm2⟩ := I₂.surj_shift sx sy
    obtain ⟨dx, dy, hd1, hd2⟩ := I₁.surj_shift mx my
    exact ⟨dx, dy, by rw [hd1, hd2, hm1], by rw [hd1, hd2, hm2]⟩

def isomRot90 : Isom2D where
  f := Brick2D.rot90
  fx := fun _ dy => -dy
  fy := fun dx _ => dx
  ov_f := Brick2D.ov_rot90
  shift_f := Brick2D.rot90_shift
  inj_f := Brick2D.rot90_inj
  inj_shift := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by simp only [Prod.mk.injEq] at h ⊢; omega
  surj_shift := fun sx sy => ⟨sy, -sx, by omega, rfl⟩

def isomReflX : Isom2D where
  f := Brick2D.reflX
  fx := fun dx _ => -dx
  fy := fun _ dy => dy
  ov_f := Brick2D.ov_reflX
  shift_f := Brick2D.reflX_shift
  inj_f := Brick2D.reflX_inj
  inj_shift := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by simp only [Prod.mk.injEq] at h ⊢; omega
  surj_shift := fun sx sy => ⟨-sx, sy, by omega, rfl⟩

def isomRotPow : ℕ → Isom2D
  | 0 => isomId
  | k + 1 => isomComp isomRot90 (isomRotPow k)

def isomD4 (g : ℕ) : Isom2D :=
  isomComp (isomRotPow (g % 4)) (if (g / 4) % 2 == 1 then isomReflX else isomId)

lemma isomD4_f (g : ℕ) (b : Brick2D) : (isomD4 g).f b = Brick2D.d4 g b := by
  have hpow : ∀ n c, (isomRotPow n).f c = Brick2D.rot90^[n] c := by
    intro n; induction n with
    | zero => intro c; rfl
    | succ k ih => intro c; simp [isomRotPow, isomComp, isomRot90, ih, Function.iterate_succ_apply']
  unfold isomD4 Brick2D.d4
  split_ifs with h <;> simp [isomComp, isomReflX, isomId, hpow]

/-- Two layer states `(Bc₁, pc₁)` and `(Bc₂, pc₂)` are equivalent under isometry `I`. -/
def StateEquiv (I : Isom2D) (Bc₁ : List Brick2D) (pc₁ : ℕ) (Bc₂ : List Brick2D) (pc₂ : ℕ) : Prop :=
  ∃ (hlen : Bc₁.length = Bc₂.length) (sx sy : ℤ) (σ τ : Fin Bc₁.length → Fin Bc₁.length),
    (∀ i, τ (σ i) = i) ∧
    (∀ j, σ (τ j) = j) ∧
    (∀ i : Fin Bc₁.length,
      Bc₂[(σ i).val]'(Nat.lt_of_lt_of_eq (σ i).isLt hlen) = (I.f Bc₁[i.val]).shift sx sy) ∧
    (∀ i₁ i₂ : Fin Bc₁.length,
      partBlock Bc₂.length pc₂ (σ i₁).val = partBlock Bc₂.length pc₂ (σ i₂).val ↔
      partBlock Bc₁.length pc₁ i₁.val = partBlock Bc₁.length pc₁ i₂.val)

/-- A bucket `t` (with fixed shape cardinality `kn`) is closed under isometry `I` preserving weights. -/
def BucketClosed (I : Isom2D) (kn : ℕ) (t : LBTree RawEntry) : Prop :=
  ∀ r < t.size, ∃ r' < t.size, ∃ (tx ty : ℤ) (π ρ : Fin kn → Fin kn),
    (∀ j, ρ (π j) = j) ∧
    (∀ j, π (ρ j) = j) ∧
    (∀ j : Fin kn, (t.get r').shape[(π j).val]? = ((t.get r).shape[j.val]?).map (fun b => (I.f b).shift tx ty)) ∧
    (∀ p₁ p₂, p₁ < numParts kn → p₂ < numParts kn →
      (∀ j₁ j₂ : Fin kn,
        partBlock kn p₂ (π j₁).val = partBlock kn p₂ (π j₂).val ↔
        partBlock kn p₁ j₁.val = partBlock kn p₁ j₂.val) →
      (t.get r').weight p₂ = (t.get r).weight p₁)

/-- Key finite fact: for `k ∈ {1, 2, 3}`, a partition `p < numParts k` is uniquely determined
by the equivalence relation `partBlock k p j₁ = partBlock k p j₂`! -/
lemma part_eq_of_partBlock_iff {k p₁ p₂ : ℕ} (hk : 1 ≤ k ∧ k ≤ 3)
    (hp₁ : p₁ < numParts k) (hp₂ : p₂ < numParts k)
    (h : ∀ j₁ j₂ : Fin k, partBlock k p₂ j₁.val = partBlock k p₂ j₂.val ↔
                          partBlock k p₁ j₁.val = partBlock k p₁ j₂.val) :
    p₂ = p₁ := by
  rcases hk with ⟨hk1, hk3⟩
  interval_cases k
  · simp [numParts] at hp₁ hp₂; omega
  · simp [numParts] at hp₁ hp₂
    have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩
    interval_cases p₁ <;> interval_cases p₂ <;> simp [partBlock] at h01 ⊢
  · simp [numParts] at hp₁ hp₂
    have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩
    have h02 := h ⟨0, by omega⟩ ⟨2, by omega⟩
    have h12 := h ⟨1, by omega⟩ ⟨2, by omega⟩
    interval_cases p₁ <;> interval_cases p₂ <;> simp [partBlock] at h01 h02 h12 ⊢

/-- For `k ∈ {1, 2, 3}`, ANY bijection `π : Fin k → Fin k` pushes any partition `p₁ < numParts k`
to a unique partition `p₂ < numParts k` preserving `partBlock` equivalence! -/
lemma exists_pushPart {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 3) (π ρ : Fin k → Fin k)
    (hρπ : ∀ j, ρ (π j) = j) (_hπρ : ∀ j, π (ρ j) = j) (p₁ : ℕ) (hp₁ : p₁ < numParts k) :
    ∃ p₂ < numParts k, ∀ j₁ j₂ : Fin k,
      partBlock k p₂ (π j₁).val = partBlock k p₂ (π j₂).val ↔
      partBlock k p₁ j₁.val = partBlock k p₁ j₂.val := by
  rcases hk with ⟨hk1, hk3⟩
  interval_cases k
  · refine ⟨0, by decide, fun j₁ j₂ => ?_⟩
    simp [partBlock]
  · refine ⟨p₁, hp₁, fun j₁ j₂ => ?_⟩
    simp [numParts] at hp₁
    have hπ_inj : ∀ a b : Fin 2, π a = π b ↔ a = b := fun a b =>
      ⟨fun h => by simpa [hρπ] using congrArg ρ h, fun h => by rw [h]⟩
    interval_cases p₁
    · simp [partBlock]
    · simp only [partBlock, show (2 == 1) = false by rfl, beq_self_eq_true, show (1 == 0) = false by rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [← Fin.ext_iff, ← Fin.ext_iff]
      exact hπ_inj j₁ j₂
  · let e01 : Bool := decide (partBlock 3 p₁ (ρ ⟨0, by omega⟩).val = partBlock 3 p₁ (ρ ⟨1, by omega⟩).val)
    let e02 : Bool := decide (partBlock 3 p₁ (ρ ⟨0, by omega⟩).val = partBlock 3 p₁ (ρ ⟨2, by omega⟩).val)
    let e12 : Bool := decide (partBlock 3 p₁ (ρ ⟨1, by omega⟩).val = partBlock 3 p₁ (ρ ⟨2, by omega⟩).val)
    let p₂ : ℕ :=
      if e01 && e02 then 0
      else if e01 then 1
      else if e02 then 2
      else if e12 then 3
      else 4
    refine ⟨p₂, by dsimp [p₂, numParts]; split_ifs <;> omega, fun j₁ j₂ => ?_⟩
    have htri : ∀ (a b c : ℕ),
        let q := if (decide (a = b) && decide (a = c)) then 0
                 else if decide (a = b) then 1
                 else if decide (a = c) then 2
                 else if decide (b = c) then 3
                 else 4
        (partBlock 3 q 0 = partBlock 3 q 1 ↔ a = b) ∧
        (partBlock 3 q 0 = partBlock 3 q 2 ↔ a = c) ∧
        (partBlock 3 q 1 = partBlock 3 q 2 ↔ b = c) := by
      intro a b c; dsimp only
      by_cases c01 : a = b <;> by_cases c02 : a = c <;> by_cases c12 : b = c <;>
        simp_all [partBlock]
    have h3 := htri (partBlock 3 p₁ (ρ ⟨0, by omega⟩).val) (partBlock 3 p₁ (ρ ⟨1, by omega⟩).val) (partBlock 3 p₁ (ρ ⟨2, by omega⟩).val)
    have h01_eq : (partBlock 3 p₂ 0 = partBlock 3 p₂ 1) ↔
        (partBlock 3 p₁ (ρ ⟨0, by omega⟩).val = partBlock 3 p₁ (ρ ⟨1, by omega⟩).val) := h3.1
    have h02_eq : (partBlock 3 p₂ 0 = partBlock 3 p₂ 2) ↔
        (partBlock 3 p₁ (ρ ⟨0, by omega⟩).val = partBlock 3 p₁ (ρ ⟨2, by omega⟩).val) := h3.2.1
    have h12_eq : (partBlock 3 p₂ 1 = partBlock 3 p₂ 2) ↔
        (partBlock 3 p₁ (ρ ⟨1, by omega⟩).val = partBlock 3 p₁ (ρ ⟨2, by omega⟩).val) := h3.2.2
    have hall : ∀ a b : Fin 3, (partBlock 3 p₂ a.val = partBlock 3 p₂ b.val) ↔
        (partBlock 3 p₁ (ρ a).val = partBlock 3 p₁ (ρ b).val) := by
      intro a b
      fin_cases a <;> fin_cases b
      · simp
      · exact h01_eq
      · exact h02_eq
      · exact (Iff.trans eq_comm (h01_eq.trans eq_comm))
      · simp
      · exact h12_eq
      · exact (Iff.trans eq_comm (h02_eq.trans eq_comm))
      · exact (Iff.trans eq_comm (h12_eq.trans eq_comm))
      · simp
    simpa [hρπ] using hall (π j₁) (π j₂)

lemma BucketClosed.id' {kn : ℕ} (hkn : 1 ≤ kn ∧ kn ≤ 3) (t : LBTree RawEntry) : BucketClosed isomId kn t := by
  intro r hr
  refine ⟨r, hr, 0, 0, id, id, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro j; dsimp only [id]
    cases (t.get r).shape[j.val]? with
    | none => rfl
    | some b => simp [isomId, Brick2D.shift]
  · intro p₁ p₂ hp₁ hp₂ hpart
    rw [part_eq_of_partBlock_iff hkn hp₁ hp₂ hpart]

lemma BucketClosed.comp {I₂ I₁ : Isom2D} {kn : ℕ} (hkn : 1 ≤ kn ∧ kn ≤ 3) {t : LBTree RawEntry}
    (h₂ : BucketClosed I₂ kn t) (h₁ : BucketClosed I₁ kn t) :
    BucketClosed (isomComp I₂ I₁) kn t := by
  intro r hr
  obtain ⟨r₁, hr₁, tx₁, ty₁, π₁, ρ₁, hρπ₁, hπρ₁, hsh₁, hw₁⟩ := h₁ r hr
  obtain ⟨r₂, hr₂, tx₂, ty₂, π₂, ρ₂, hρπ₂, hπρ₂, hsh₂, hw₂⟩ := h₂ r₁ hr₁
  refine ⟨r₂, hr₂, I₂.fx tx₁ ty₁ + tx₂, I₂.fy tx₁ ty₁ + ty₂, π₂ ∘ π₁, ρ₁ ∘ ρ₂,
    fun j => by simp [hρπ₂, hρπ₁], fun j => by simp [hπρ₁, hπρ₂], ?_, ?_⟩
  · intro j
    simp only [Function.comp_apply, hsh₂ (π₁ j), hsh₁ j, Option.map_map]
    cases (t.get r).shape[j.val]? with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.some.injEq, Function.comp_apply, isomComp]
      rw [I₂.shift_f]
      ext <;> simp [Brick2D.shift] <;> ring
  · intro p₁ p₂ hp₁ hp₂ hpart
    obtain ⟨pm, hpm, hpm_iff⟩ := exists_pushPart hkn π₁ ρ₁ hρπ₁ hπρ₁ p₁ hp₁
    have h1 := hw₁ p₁ pm hp₁ hpm hpm_iff
    have h2 := hw₂ pm p₂ hpm hp₂ (fun j₁ j₂ => by
      have := hpart (ρ₁ j₁) (ρ₁ j₂)
      have hm := hpm_iff (ρ₁ j₁) (ρ₁ j₂)
      simp only [Function.comp_apply, hπρ₁] at this hm
      exact this.trans hm.symm)
    omega

lemma BucketClosed.d4 {kn : ℕ} (hkn : 1 ≤ kn ∧ kn ≤ 3) {t : LBTree RawEntry}
    (hrot : BucketClosed isomRot90 kn t) (hrefl : BucketClosed isomReflX kn t) (g : ℕ) :
    BucketClosed (isomD4 g) kn t := by
  have hpow : ∀ n, BucketClosed (isomRotPow n) kn t := by
    intro n; induction n with
    | zero => exact BucketClosed.id' hkn t
    | succ k ih => exact BucketClosed.comp hkn hrot ih
  unfold isomD4
  split_ifs
  · exact BucketClosed.comp hkn (hpow (g % 4)) hrefl
  · exact BucketClosed.comp hkn (hpow (g % 4)) (BucketClosed.id' hkn t)

private lemma partBlock_transNextPart_iff {kn : ℕ} (hkn : 1 ≤ kn ∧ kn ≤ 3)
    (B : List Brick2D) (p : ℕ) (Bn : List Brick2D) (ux uy : ℤ) (hBn : Bn.length = kn)
    (a b : Fin kn) :
    (partBlock kn (transNextPart B p Bn ux uy) a.val = partBlock kn (transNextPart B p Bn ux uy) b.val) ↔
    (a = b ∨ pairHit B p Bn ux uy a.val b.val = true ∨
      ∃ c : Fin kn, pairHit B p Bn ux uy a.val c.val = true ∧ pairHit B p Bn ux uy c.val b.val = true) := by
  have hpair_symm : ∀ x y : ℕ, pairHit B p Bn ux uy x y = pairHit B p Bn ux uy y x :=
    fun _ _ => by simp only [pairHit, Bool.and_comm]
  have hex3 : ∀ P : Fin 3 → Prop, (∃ c : Fin 3, P c) ↔ P 0 ∨ P 1 ∨ P 2 := fun P =>
    ⟨fun ⟨c, hc⟩ => by fin_cases c; exact Or.inl hc; exact Or.inr (Or.inl hc); exact Or.inr (Or.inr hc),
     fun h => by rcases h with h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩⟩
  rcases hkn with ⟨hk1, hk3⟩
  interval_cases kn
  · fin_cases a; fin_cases b; simp [partBlock]
  · fin_cases a <;> fin_cases b
    · simp [partBlock]
    · simp only [transNextPart, hBn, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, Fin.exists_fin_two, Fin.isValue, Fin.val_zero, Fin.val_one]
      cases h01 : pairHit B p Bn ux uy 0 1 <;> simp [partBlock]
    · simp only [transNextPart, hBn, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, Fin.exists_fin_two, Fin.isValue, Fin.val_zero, Fin.val_one]
      rw [hpair_symm 1 0]
      cases h01 : pairHit B p Bn ux uy 0 1 <;> simp [partBlock]
    · simp [partBlock]
  · fin_cases a <;> fin_cases b
    · simp [partBlock]
    · simp only [transNextPart, hBn, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, hex3, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hpair_symm 2 1]
      cases h01 : pairHit B p Bn ux uy 0 1 <;> cases h02 : pairHit B p Bn ux uy 0 2 <;>
      cases h12 : pairHit B p Bn ux uy 1 2 <;> simp [partBlock]
    · simp only [transNextPart, hBn, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, hex3, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      cases h01 : pairHit B p Bn ux uy 0 1 <;> cases h02 : pairHit B p Bn ux uy 0 2 <;>
      cases h12 : pairHit B p Bn ux uy 1 2 <;> simp [partBlock]
    · simp only [transNextPart, hBn, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, hex3, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hpair_symm 1 0, hpair_symm 2 0]
      cases h01 : pairHit B p Bn ux uy 0 1 <;> cases h02 : pairHit B p Bn ux uy 0 2 <;>
      cases h12 : pairHit B p Bn ux uy 1 2 <;> simp [partBlock]
    · simp [partBlock]
    · simp only [transNextPart, hBn, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, hex3, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hpair_symm 1 0]
      cases h01 : pairHit B p Bn ux uy 0 1 <;> cases h02 : pairHit B p Bn ux uy 0 2 <;>
      cases h12 : pairHit B p Bn ux uy 1 2 <;> simp [partBlock]
    · simp only [transNextPart, hBn, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, hex3, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hpair_symm 2 0, hpair_symm 2 1, hpair_symm 1 0]
      cases h01 : pairHit B p Bn ux uy 0 1 <;> cases h02 : pairHit B p Bn ux uy 0 2 <;>
      cases h12 : pairHit B p Bn ux uy 1 2 <;> simp [partBlock]
    · simp only [transNextPart, hBn, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, hex3, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hpair_symm 2 1, hpair_symm 2 0]
      cases h01 : pairHit B p Bn ux uy 0 1 <;> cases h02 : pairHit B p Bn ux uy 0 2 <;>
      cases h12 : pairHit B p Bn ux uy 1 2 <;> simp [partBlock]
    · simp [partBlock]

private lemma numBlocks_pos {k p : ℕ} (hk : 1 ≤ k ∧ k ≤ 3) (hp : p < numParts k) : 0 < numBlocks k p := by
  unfold numParts at hp; unfold numBlocks
  rcases hk with ⟨h1, h3⟩
  interval_cases k <;> simp_all <;> interval_cases p <;> decide

private lemma exists_index_of_lt_numBlocks {k p b : ℕ} (hk : 1 ≤ k ∧ k ≤ 3) (hp : p < numParts k)
    (hb : b < numBlocks k p) : ∃ i : Fin k, partBlock k p i.val = b := by
  unfold numParts at hp; unfold numBlocks at hb
  rcases hk with ⟨h1, h3⟩
  interval_cases k
  · simp at hb; exact ⟨⟨0, by omega⟩, by simp [partBlock, hb]⟩
  · simp at hp hb
    interval_cases p
    · simp at hb; exact ⟨⟨0, by omega⟩, by simp [partBlock, hb]⟩
    · simp at hb; interval_cases b
      · exact ⟨⟨0, by omega⟩, by simp [partBlock]⟩
      · exact ⟨⟨1, by omega⟩, by simp [partBlock]⟩
  · simp at hp hb
    interval_cases p
    · simp at hb; exact ⟨⟨0, by omega⟩, by simp [partBlock, hb]⟩
    · simp at hb; interval_cases b
      · exact ⟨⟨0, by omega⟩, by simp [partBlock]⟩
      · exact ⟨⟨2, by omega⟩, by simp [partBlock]⟩
    · simp at hb; interval_cases b
      · exact ⟨⟨0, by omega⟩, by simp [partBlock]⟩
      · exact ⟨⟨1, by omega⟩, by simp [partBlock]⟩
    · simp at hb; interval_cases b
      · exact ⟨⟨0, by omega⟩, by simp [partBlock]⟩
      · exact ⟨⟨1, by omega⟩, by simp [partBlock]⟩
    · simp at hb; interval_cases b
      · exact ⟨⟨0, by omega⟩, by simp [partBlock]⟩
      · exact ⟨⟨1, by omega⟩, by simp [partBlock]⟩
      · exact ⟨⟨2, by omega⟩, by simp [partBlock]⟩

set_option maxHeartbeats 400000 in
/-- **ONE-SIDED ISOMETRY MONOTONICITY:**
If `(Bc₁, pc₁)` is mapped to `(Bc₂, pc₂)` by `I` and bucket `t` is closed under `I`,
then `bucketCombSum S off t Bc₁ pc₁ ≤ bucketCombSum S off t Bc₂ pc₂`! -/
theorem bucketCombSum_le_of_isom {I : Isom2D} {kn S off : ℕ} {t : LBTree RawEntry}
    (hS : S = off + 12) (hkn : 1 ≤ kn ∧ kn ≤ 3)
    (ht_valid : ∀ r < t.size, validRawShape (off + 1) (t.get r).shape = true ∧ (t.get r).shape.length = kn)
    (ht_nodup : ∀ r₁ < t.size, ∀ r₂ < t.size, (t.get r₁).shape = (t.get r₂).shape → r₁ = r₂)
    (hclosed : BucketClosed I kn t)
    {Bc₁ Bc₂ : List Brick2D} {pc₁ pc₂ : ℕ}
    (hkc₁ : 1 ≤ Bc₁.length ∧ Bc₁.length ≤ 3) (hpc₁ : pc₁ < numParts Bc₁.length)
    (hpc₂ : pc₂ < numParts Bc₂.length)
    (hBc₂ : ∀ b ∈ Bc₂, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12)
    (heq : StateEquiv I Bc₁ pc₁ Bc₂ pc₂) :
    bucketCombSum S off t Bc₁ pc₁ ≤ bucketCombSum S off t Bc₂ pc₂ := by
  obtain ⟨hlen, sx, sy, σ, τ, hτσ, hστ, hBc_map, hpc_iff⟩ := heq
  have hkc₂ : 1 ≤ Bc₂.length ∧ Bc₂.length ≤ 3 := by omega
  set Dom := (Finset.range t.size) ×ˢ ((Finset.range S) ×ˢ (Finset.range S))
  let F₁ (q : ℕ × ℕ × ℕ) : ℕ :=
    let ux : ℤ := (q.2.1 : ℤ) - (off : ℤ)
    let uy : ℤ := (q.2.2 : ℤ) - (off : ℤ)
    if transValid Bc₁ pc₁ (t.get q.1).shape ux uy then
      (t.get q.1).weight (transNextPart Bc₁ pc₁ (t.get q.1).shape ux uy)
    else 0
  let F₂ (q : ℕ × ℕ × ℕ) : ℕ :=
    let ux : ℤ := (q.2.1 : ℤ) - (off : ℤ)
    let uy : ℤ := (q.2.2 : ℤ) - (off : ℤ)
    if transValid Bc₂ pc₂ (t.get q.1).shape ux uy then
      (t.get q.1).weight (transNextPart Bc₂ pc₂ (t.get q.1).shape ux uy)
    else 0
  have hsum1 : bucketCombSum S off t Bc₁ pc₁ = ∑ q ∈ Dom, F₁ q := by
    unfold bucketCombSum; simp only [Dom, Finset.sum_product, F₁]
  have hsum2 : bucketCombSum S off t Bc₂ pc₂ = ∑ q ∈ Dom, F₂ q := by
    unfold bucketCombSum; simp only [Dom, Finset.sum_product, F₂]
  rw [hsum1, hsum2]
  set Dom₁ := Dom.filter (fun q => transValid Bc₁ pc₁ (t.get q.1).shape ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ)) = true)
  have hfilt1 : ∑ q ∈ Dom, F₁ q = ∑ q ∈ Dom₁, F₁ q := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro q _
    dsimp only [F₁]; split_ifs <;> rfl
  rw [hfilt1]
  have hchoice : ∀ r : ℕ, ∃ (r' : ℕ) (tx ty : ℤ) (π ρ : Fin kn → Fin kn),
      r < t.size →
      r' < t.size ∧ (∀ j, ρ (π j) = j) ∧ (∀ j, π (ρ j) = j) ∧
      (∀ j : Fin kn, (t.get r').shape[(π j).val]? = ((t.get r).shape[j.val]?).map (fun b => (I.f b).shift tx ty)) ∧
      (∀ p₁ p₂, p₁ < numParts kn → p₂ < numParts kn →
        (∀ j₁ j₂ : Fin kn,
          partBlock kn p₂ (π j₁).val = partBlock kn p₂ (π j₂).val ↔
          partBlock kn p₁ j₁.val = partBlock kn p₁ j₂.val) →
        (t.get r').weight p₂ = (t.get r).weight p₁) := by
    intro r
    by_cases hr : r < t.size
    · obtain ⟨r', hr', tx, ty, π, ρ, h1, h2, h3, h4⟩ := hclosed r hr
      exact ⟨r', tx, ty, π, ρ, fun _ => ⟨hr', h1, h2, h3, h4⟩⟩
    · exact ⟨0, 0, 0, id, id, fun h => (hr h).elim⟩
  let r'Of (r : ℕ) : ℕ := (hchoice r).choose
  let txOf (r : ℕ) : ℤ := (hchoice r).choose_spec.choose
  let tyOf (r : ℕ) : ℤ := (hchoice r).choose_spec.choose_spec.choose
  let πOf (r : ℕ) : Fin kn → Fin kn := (hchoice r).choose_spec.choose_spec.choose_spec.choose
  let ρOf (r : ℕ) : Fin kn → Fin kn := (hchoice r).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ r, r < t.size →
      r'Of r < t.size ∧ (∀ j, ρOf r (πOf r j) = j) ∧ (∀ j, πOf r (ρOf r j) = j) ∧
      (∀ j : Fin kn, (t.get (r'Of r)).shape[(πOf r j).val]? =
        ((t.get r).shape[j.val]?).map (fun b => (I.f b).shift (txOf r) (tyOf r))) ∧
      (∀ p₁ p₂, p₁ < numParts kn → p₂ < numParts kn →
        (∀ j₁ j₂ : Fin kn,
          partBlock kn p₂ (πOf r j₁).val = partBlock kn p₂ (πOf r j₂).val ↔
          partBlock kn p₁ j₁.val = partBlock kn p₁ j₂.val) →
        (t.get (r'Of r)).weight p₂ = (t.get r).weight p₁) :=
    fun r hr => (hchoice r).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec hr
  let ux'Of (q : ℕ × ℕ × ℕ) : ℤ := I.fx ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ)) - txOf q.1 + sx
  let uy'Of (q : ℕ × ℕ × ℕ) : ℤ := I.fy ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ)) - tyOf q.1 + sy
  let Φ (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (r'Of q.1, (ux'Of q + (off : ℤ)).toNat, (uy'Of q + (off : ℤ)).toNat)
  have hov_eq : ∀ (q : ℕ × ℕ × ℕ) (hq : q.1 < t.size) (i : Fin Bc₁.length) (j : Fin kn),
      (Bc₂[(σ i).val]'(Nat.lt_of_lt_of_eq (σ i).isLt hlen)).ov
        (((t.get (r'Of q.1)).shape[(πOf q.1 j).val]'(Nat.lt_of_lt_of_eq (πOf q.1 j).isLt (ht_valid (r'Of q.1) (hspec q.1 hq).1).2.symm)).shift
          (ux'Of q) (uy'Of q)) =
      Bc₁[i.val].ov
        (((t.get q.1).shape[j.val]'(Nat.lt_of_lt_of_eq j.isLt (ht_valid q.1 hq).2.symm)).shift
          ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ))) := by
    intro q hq i j
    have hs := hspec q.1 hq
    have hsh := hs.2.2.2.1 j
    have hj_len : j.val < (t.get q.1).shape.length := Nat.lt_of_lt_of_eq j.isLt (ht_valid q.1 hq).2.symm
    have hπj_len : (πOf q.1 j).val < (t.get (r'Of q.1)).shape.length := Nat.lt_of_lt_of_eq (πOf q.1 j).isLt (ht_valid (r'Of q.1) hs.1).2.symm
    rw [List.getElem?_eq_getElem hπj_len, List.getElem?_eq_getElem hj_len, Option.map_some, Option.some.injEq] at hsh
    rw [hBc_map i, hsh]
    have hsh2 : ((I.f (t.get q.1).shape[j.val]).shift (txOf q.1) (tyOf q.1)).shift (ux'Of q) (uy'Of q) =
        (I.f ((t.get q.1).shape[j.val].shift ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ)))).shift sx sy := by
      rw [I.shift_f]
      ext <;> simp [Brick2D.shift, ux'Of, uy'Of] <;> ring
    rw [hsh2, Brick2D.ov_shift, I.ov_f]
  have hux_uy_bounds : ∀ q ∈ Dom₁, -(off : ℤ) ≤ ux'Of q ∧ ux'Of q ≤ 11 ∧ -(off : ℤ) ≤ uy'Of q ∧ uy'Of q ≤ 11 := by
    intro q hq
    simp only [Dom₁, Finset.mem_filter, Dom, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨hr, _, _⟩, hval⟩ := hq
    have hs := hspec q.1 hr
    have hlen_r : (t.get q.1).shape.length = kn := (ht_valid q.1 hr).2
    have hlen_r' : (t.get (r'Of q.1)).shape.length = kn := (ht_valid (r'Of q.1) hs.1).2
    have hnb0 : 0 < numBlocks Bc₁.length pc₁ := numBlocks_pos hkc₁ hpc₁
    simp only [transValid, List.all_eq_true, List.mem_range, List.any_eq_true] at hval
    obtain ⟨j0, hj0, hhit0⟩ := hval 0 hnb0
    simp only [hitBlock, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hhit0
    obtain ⟨i0, hi0, _, hov0⟩ := hhit0
    rw [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hj0] at hov0
    have hov0' := hov_eq q hr ⟨i0, hi0⟩ ⟨j0, Nat.lt_of_lt_of_eq hj0 hlen_r⟩
    dsimp only at hov0 hov0'
    rw [hov0, Brick2D.ov_eq_true] at hov0'
    have hbc2_bb := hBc₂ _ (List.getElem_mem (Nat.lt_of_lt_of_eq (σ ⟨i0, hi0⟩).isLt hlen))
    have hbn2_valid := (ht_valid (r'Of q.1) hs.1).1
    simp only [validRawShape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbn2_valid
    have hbn2_bb := hbn2_valid.1.1.2 _ (List.getElem_mem (Nat.lt_of_lt_of_eq (πOf q.1 ⟨j0, Nat.lt_of_lt_of_eq hj0 hlen_r⟩).isLt hlen_r'.symm))
    have hlx_sh : ∀ (b : Brick2D) (dx dy : ℤ), (b.shift dx dy).lx = b.lx := fun _ _ _ => rfl
    have hly_sh : ∀ (b : Brick2D) (dx dy : ℤ), (b.shift dx dy).ly = b.ly := fun _ _ _ => rfl
    rw [hlx_sh, hly_sh] at hov0'
    simp only [Brick2D.shift] at hov0' hbn2_bb hbc2_bb
    have h1 := hbn2_bb.1; have h2 := hbn2_bb.2.2.1
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hΦ_mem : ∀ q ∈ Dom₁, Φ q ∈ Dom ∧ F₁ q = F₂ (Φ q) := by
    intro q hq
    have hbd := hux_uy_bounds q hq
    simp only [Dom₁, Finset.mem_filter, Dom, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨hr, _, _⟩, hval⟩ := hq
    have hs := hspec q.1 hr
    have hlen_r : (t.get q.1).shape.length = kn := (ht_valid q.1 hr).2
    have hlen_r' : (t.get (r'Of q.1)).shape.length = kn := (ht_valid (r'Of q.1) hs.1).2
    have ha'_lt : (ux'Of q + (off : ℤ)).toNat < S := by omega
    have hb'_lt : (uy'Of q + (off : ℤ)).toNat < S := by omega
    have hcast_x : (((ux'Of q + (off : ℤ)).toNat : ℕ) : ℤ) - (off : ℤ) = ux'Of q := by omega
    have hcast_y : (((uy'Of q + (off : ℤ)).toNat : ℕ) : ℤ) - (off : ℤ) = uy'Of q := by omega
    have hval_ex := hval
    simp only [transValid, List.all_eq_true, List.mem_range, List.any_eq_true] at hval_ex
    have hval₂ : transValid Bc₂ pc₂ (t.get (r'Of q.1)).shape (ux'Of q) (uy'Of q) = true := by
      simp only [transValid, List.all_eq_true, List.mem_range, List.any_eq_true]
      intro b₂ hb₂
      have hex_i₂ : ∃ i₂ : Fin Bc₂.length, partBlock Bc₂.length pc₂ i₂.val = b₂ := exists_index_of_lt_numBlocks hkc₂ hpc₂ hb₂
      obtain ⟨i₂, hi₂_b⟩ := hex_i₂
      let i₁ : Fin Bc₁.length := τ ⟨i₂.val, Nat.lt_of_lt_of_eq i₂.isLt hlen.symm⟩
      have hσi₁ : (σ i₁).val = i₂.val := congrArg Fin.val (hστ ⟨i₂.val, Nat.lt_of_lt_of_eq i₂.isLt hlen.symm⟩)
      have hb₁_lt : partBlock Bc₁.length pc₁ i₁.val < numBlocks Bc₁.length pc₁ :=
        partBlock_lt_numBlocks hkc₁ hpc₁ i₁.isLt
      obtain ⟨j₁, hj₁, hhit₁⟩ := hval_ex (partBlock Bc₁.length pc₁ i₁.val) hb₁_lt
      simp only [hitBlock, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hhit₁
      obtain ⟨i₁', hi₁', hpb₁', hov₁'⟩ := hhit₁
      rw [List.getElem?_eq_getElem hi₁', List.getElem?_eq_getElem hj₁] at hov₁'
      let j₂ : Fin kn := πOf q.1 ⟨j₁, Nat.lt_of_lt_of_eq hj₁ hlen_r⟩
      refine ⟨j₂.val, Nat.lt_of_lt_of_eq j₂.isLt hlen_r'.symm, ?_⟩
      simp only [hitBlock, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      refine ⟨(σ ⟨i₁', hi₁'⟩).val, Nat.lt_of_lt_of_eq (σ ⟨i₁', hi₁'⟩).isLt hlen, ?_, ?_⟩
      · have hiff := (hpc_iff ⟨i₁', hi₁'⟩ i₁).mpr hpb₁'
        rw [hσi₁, hi₂_b] at hiff
        exact hiff
      · rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq (σ ⟨i₁', hi₁'⟩).isLt hlen),
            List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq j₂.isLt hlen_r'.symm)]
        have h := hov_eq q hr ⟨i₁', hi₁'⟩ ⟨j₁, Nat.lt_of_lt_of_eq hj₁ hlen_r⟩
        dsimp only at h; dsimp only [j₂]; rw [h]; exact hov₁'
    have hpair_eq : ∀ j₁ j₂ : Fin kn,
        pairHit Bc₂ pc₂ (t.get (r'Of q.1)).shape (ux'Of q) (uy'Of q) (πOf q.1 j₁).val (πOf q.1 j₂).val =
        pairHit Bc₁ pc₁ (t.get q.1).shape ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ)) j₁.val j₂.val := by
      intro j₁ j₂
      rw [Bool.eq_iff_iff]
      simp only [pairHit, hitBlock, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨b₂, _, ⟨a₂, ha₂, hba₂, hova₂⟩, ⟨c₂, hc₂, hbc₂, hovc₂⟩⟩
        let a₁ : Fin Bc₁.length := τ ⟨a₂, Nat.lt_of_lt_of_eq ha₂ hlen.symm⟩
        let c₁ : Fin Bc₁.length := τ ⟨c₂, Nat.lt_of_lt_of_eq hc₂ hlen.symm⟩
        have hσa : (σ a₁).val = a₂ := congrArg Fin.val (hστ ⟨a₂, Nat.lt_of_lt_of_eq ha₂ hlen.symm⟩)
        have hσc : (σ c₁).val = c₂ := congrArg Fin.val (hστ ⟨c₂, Nat.lt_of_lt_of_eq hc₂ hlen.symm⟩)
        have hsame : partBlock Bc₁.length pc₁ a₁.val = partBlock Bc₁.length pc₁ c₁.val :=
          (hpc_iff a₁ c₁).mp (by rw [hσa, hσc, hba₂, hbc₂])
        refine ⟨partBlock Bc₁.length pc₁ a₁.val, partBlock_lt_numBlocks hkc₁ hpc₁ a₁.isLt,
          ⟨a₁.val, a₁.isLt, rfl, ?_⟩, ⟨c₁.val, c₁.isLt, hsame.symm, ?_⟩⟩
        · rw [List.getElem?_eq_getElem a₁.isLt, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq j₁.isLt hlen_r.symm)]
          dsimp only; rw [← hov_eq q hr a₁ j₁]
          rw [List.getElem?_eq_getElem ha₂, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq (πOf q.1 j₁).isLt hlen_r'.symm)] at hova₂
          simpa [hσa] using hova₂
        · rw [List.getElem?_eq_getElem c₁.isLt, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq j₂.isLt hlen_r.symm)]
          dsimp only; rw [← hov_eq q hr c₁ j₂]
          rw [List.getElem?_eq_getElem hc₂, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq (πOf q.1 j₂).isLt hlen_r'.symm)] at hovc₂
          simpa [hσc] using hovc₂
      · rintro ⟨b₁, _, ⟨a₁, ha₁, hba₁, hova₁⟩, ⟨c₁, hc₁, hbc₁, hovc₁⟩⟩
        let a₂ : Fin Bc₂.length := ⟨(σ ⟨a₁, ha₁⟩).val, Nat.lt_of_lt_of_eq (σ ⟨a₁, ha₁⟩).isLt hlen⟩
        let c₂ : Fin Bc₂.length := ⟨(σ ⟨c₁, hc₁⟩).val, Nat.lt_of_lt_of_eq (σ ⟨c₁, hc₁⟩).isLt hlen⟩
        have hsame : partBlock Bc₂.length pc₂ a₂.val = partBlock Bc₂.length pc₂ c₂.val :=
          (hpc_iff ⟨a₁, ha₁⟩ ⟨c₁, hc₁⟩).mpr (hba₁.trans hbc₁.symm)
        refine ⟨partBlock Bc₂.length pc₂ a₂.val, partBlock_lt_numBlocks hkc₂ hpc₂ a₂.isLt,
          ⟨a₂.val, a₂.isLt, rfl, ?_⟩, ⟨c₂.val, c₂.isLt, hsame.symm, ?_⟩⟩
        · rw [List.getElem?_eq_getElem a₂.isLt, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq (πOf q.1 j₁).isLt hlen_r'.symm)]
          have h := hov_eq q hr ⟨a₁, ha₁⟩ j₁; dsimp only at h; dsimp only [a₂]; rw [h]
          rw [List.getElem?_eq_getElem ha₁, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq j₁.isLt hlen_r.symm)] at hova₁
          exact hova₁
        · rw [List.getElem?_eq_getElem c₂.isLt, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq (πOf q.1 j₂).isLt hlen_r'.symm)]
          have h := hov_eq q hr ⟨c₁, hc₁⟩ j₂; dsimp only at h; dsimp only [c₂]; rw [h]
          rw [List.getElem?_eq_getElem hc₁, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq j₂.isLt hlen_r.symm)] at hovc₁
          exact hovc₁
    set p₁ := transNextPart Bc₁ pc₁ (t.get q.1).shape ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ))
    set p₂ := transNextPart Bc₂ pc₂ (t.get (r'Of q.1)).shape (ux'Of q) (uy'Of q)
    have hp₁_lt : p₁ < numParts kn := by
      have := transNextPart_lt Bc₁ pc₁ (t.get q.1).shape ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ)) (by omega)
      rwa [hlen_r] at this
    have hp₂_lt : p₂ < numParts kn := by
      have := transNextPart_lt Bc₂ pc₂ (t.get (r'Of q.1)).shape (ux'Of q) (uy'Of q) (by omega)
      rwa [hlen_r'] at this
    have hpart_trans : ∀ j₁ j₂ : Fin kn,
        partBlock kn p₂ (πOf q.1 j₁).val = partBlock kn p₂ (πOf q.1 j₂).val ↔
        partBlock kn p₁ j₁.val = partBlock kn p₁ j₂.val := by
      intro j₁ j₂
      rw [partBlock_transNextPart_iff hkn Bc₂ pc₂ (t.get (r'Of q.1)).shape (ux'Of q) (uy'Of q) hlen_r' (πOf q.1 j₁) (πOf q.1 j₂),
          partBlock_transNextPart_iff hkn Bc₁ pc₁ (t.get q.1).shape ((q.2.1 : ℤ) - (off : ℤ)) ((q.2.2 : ℤ) - (off : ℤ)) hlen_r j₁ j₂]
      have hπ_inj : (πOf q.1 j₁ = πOf q.1 j₂) ↔ (j₁ = j₂) :=
        ⟨fun h => by simpa [hs.2.1] using congrArg (ρOf q.1) h, fun h => by rw [h]⟩
      rw [hπ_inj, hpair_eq j₁ j₂]
      constructor
      · rintro (h | h | ⟨c₂, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨ρOf q.1 c₂, ?_, ?_⟩)
          · rw [← hpair_eq j₁ (ρOf q.1 c₂), hs.2.2.1]; exact h1
          · rw [← hpair_eq (ρOf q.1 c₂) j₂, hs.2.2.1]; exact h2
      · rintro (h | h | ⟨c₁, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨πOf q.1 c₁, ?_, ?_⟩)
          · rw [hpair_eq j₁ c₁]; exact h1
          · rw [hpair_eq c₁ j₂]; exact h2
    have hw_eq := hs.2.2.2.2 p₁ p₂ hp₁_lt hp₂_lt hpart_trans
    refine ⟨?_, ?_⟩
    · simp only [Φ, Dom, Finset.mem_product, Finset.mem_range]
      exact ⟨hs.1, ha'_lt, hb'_lt⟩
    · simp only [F₁, F₂, Φ, hcast_x, hcast_y, hval, hval₂, ↓reduceIte]
      exact hw_eq.symm
  have hΦ_inj : Set.InjOn Φ ↑Dom₁ := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hbd1 := hux_uy_bounds q₁ hq₁
    have hbd2 := hux_uy_bounds q₂ hq₂
    have hq1' := hq₁; have hq2' := hq₂
    simp only [Finset.mem_coe, Dom₁, Finset.mem_filter, Dom, Finset.mem_product, Finset.mem_range] at hq1' hq2'
    have hr1 : q₁.1 < t.size := hq1'.1.1
    have hr2 : q₂.1 < t.size := hq2'.1.1
    have hEq_r : r'Of q₁.1 = r'Of q₂.1 := congrArg Prod.fst hEq
    have hq1_eq_q2 : q₁.1 = q₂.1 := by
      have hs1 := hspec q₁.1 hr1
      have hs2 := hspec q₂.1 hr2
      have hv1 := (ht_valid q₁.1 hr1).1; have hv2 := (ht_valid q₂.1 hr2).1
      have hl1 := (ht_valid q₁.1 hr1).2; have hl2 := (ht_valid q₂.1 hr2).2
      obtain ⟨dx, dy, hfx, hfy⟩ := I.surj_shift (txOf q₁.1 - txOf q₂.1) (tyOf q₁.1 - tyOf q₂.1)
      have hpl : placeLayer dx dy 0 (t.get q₁.1).shape = placeLayer 0 0 0 (t.get q₂.1).shape := by
        ext u
        simp only [mem_placeLayer]
        constructor
        · rintro ⟨b₁, hb₁, rfl⟩
          obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem hb₁
          have hsh1 := hs1.2.2.2.1 ⟨j₁, Nat.lt_of_lt_of_eq hj₁ hl1⟩
          have hπ1_lt : (πOf q₁.1 ⟨j₁, Nat.lt_of_lt_of_eq hj₁ hl1⟩).val < (t.get (r'Of q₁.1)).shape.length :=
            Nat.lt_of_lt_of_eq (πOf q₁.1 ⟨j₁, Nat.lt_of_lt_of_eq hj₁ hl1⟩).isLt (ht_valid (r'Of q₁.1) hs1.1).2.symm
          rw [List.getElem?_eq_getElem hπ1_lt, List.getElem?_eq_getElem hj₁, Option.map_some, Option.some.injEq] at hsh1
          let j2' : Fin kn := ρOf q₂.1 (πOf q₁.1 ⟨j₁, Nat.lt_of_lt_of_eq hj₁ hl1⟩)
          have hj2_lt : j2'.val < (t.get q₂.1).shape.length := Nat.lt_of_lt_of_eq j2'.isLt hl2.symm
          have hsh2 := hs2.2.2.2.1 j2'
          have hπ2 : (πOf q₂.1 j2').val = (πOf q₁.1 ⟨j₁, Nat.lt_of_lt_of_eq hj₁ hl1⟩).val := congrArg Fin.val (hs2.2.2.1 _)
          rw [hπ2, ← hEq_r, List.getElem?_eq_getElem hπ1_lt, List.getElem?_eq_getElem hj2_lt,
              Option.map_some, Option.some.injEq] at hsh2
          have hf_eq : I.f ((t.get q₁.1).shape[j₁].shift dx dy) = I.f (t.get q₂.1).shape[j2'.val] := by
            rw [I.shift_f, hfx, hfy]
            have h12 : (I.f (t.get q₁.1).shape[j₁]).shift (txOf q₁.1) (tyOf q₁.1) =
                (I.f (t.get q₂.1).shape[j2'.val]).shift (txOf q₂.1) (tyOf q₂.1) := hsh1.symm.trans hsh2
            ext
            · have := congrArg Brick2D.x h12; simp [Brick2D.shift] at this ⊢; omega
            · have := congrArg Brick2D.y h12; simp [Brick2D.shift] at this ⊢; omega
            · have := congrArg Brick2D.orient h12; simpa [Brick2D.shift] using this
          have hb_eq := I.inj_f hf_eq
          refine ⟨(t.get q₂.1).shape[j2'.val], List.getElem_mem hj2_lt, ?_⟩
          rw [← hb_eq]; ext <;> simp [Brick2D.shift, Brick2D.toBrick]
        · rintro ⟨b₂, hb₂, rfl⟩
          obtain ⟨j₂, hj₂, rfl⟩ := List.getElem_of_mem hb₂
          have hsh2 := hs2.2.2.2.1 ⟨j₂, Nat.lt_of_lt_of_eq hj₂ hl2⟩
          have hπ2_lt : (πOf q₂.1 ⟨j₂, Nat.lt_of_lt_of_eq hj₂ hl2⟩).val < (t.get (r'Of q₂.1)).shape.length :=
            Nat.lt_of_lt_of_eq (πOf q₂.1 ⟨j₂, Nat.lt_of_lt_of_eq hj₂ hl2⟩).isLt (ht_valid (r'Of q₂.1) hs2.1).2.symm
          rw [List.getElem?_eq_getElem hπ2_lt, List.getElem?_eq_getElem hj₂, Option.map_some, Option.some.injEq] at hsh2
          let j1' : Fin kn := ρOf q₁.1 (πOf q₂.1 ⟨j₂, Nat.lt_of_lt_of_eq hj₂ hl2⟩)
          have hj1_lt : j1'.val < (t.get q₁.1).shape.length := Nat.lt_of_lt_of_eq j1'.isLt hl1.symm
          have hsh1 := hs1.2.2.2.1 j1'
          have hπ1 : (πOf q₁.1 j1').val = (πOf q₂.1 ⟨j₂, Nat.lt_of_lt_of_eq hj₂ hl2⟩).val := congrArg Fin.val (hs1.2.2.1 _)
          rw [hπ1, hEq_r, List.getElem?_eq_getElem hπ2_lt, List.getElem?_eq_getElem hj1_lt,
              Option.map_some, Option.some.injEq] at hsh1
          have hf_eq : I.f ((t.get q₁.1).shape[j1'.val].shift dx dy) = I.f (t.get q₂.1).shape[j₂] := by
            rw [I.shift_f, hfx, hfy]
            have h12 : (I.f (t.get q₁.1).shape[j1'.val]).shift (txOf q₁.1) (tyOf q₁.1) =
                (I.f (t.get q₂.1).shape[j₂]).shift (txOf q₂.1) (tyOf q₂.1) := hsh1.symm.trans hsh2
            ext
            · have := congrArg Brick2D.x h12; simp [Brick2D.shift] at this ⊢; omega
            · have := congrArg Brick2D.y h12; simp [Brick2D.shift] at this ⊢; omega
            · have := congrArg Brick2D.orient h12; simpa [Brick2D.shift] using this
          have hb_eq := I.inj_f hf_eq
          refine ⟨(t.get q₁.1).shape[j1'.val], List.getElem_mem hj1_lt, ?_⟩
          rw [hb_eq]; ext <;> simp [Brick2D.shift, Brick2D.toBrick]
      exact ht_nodup q₁.1 hr1 q₂.1 hr2 (placeLayer_injective hv1 hv2 hpl).2.2
    have hEq_a : (ux'Of q₁ + (off : ℤ)).toNat = (ux'Of q₂ + (off : ℤ)).toNat := congrArg (fun p => p.2.1) hEq
    have hEq_b : (uy'Of q₁ + (off : ℤ)).toNat = (uy'Of q₂ + (off : ℤ)).toNat := congrArg (fun p => p.2.2) hEq
    have hux_eq : ux'Of q₁ = ux'Of q₂ := by omega
    have huy_eq : uy'Of q₁ = uy'Of q₂ := by omega
    dsimp only [ux'Of, uy'Of] at hux_eq huy_eq
    rw [hq1_eq_q2] at hux_eq huy_eq
    have hsh_eq : (I.fx ((q₁.2.1 : ℤ) - (off : ℤ)) ((q₁.2.2 : ℤ) - (off : ℤ)),
                   I.fy ((q₁.2.1 : ℤ) - (off : ℤ)) ((q₁.2.2 : ℤ) - (off : ℤ))) =
                  (I.fx ((q₂.2.1 : ℤ) - (off : ℤ)) ((q₂.2.2 : ℤ) - (off : ℤ)),
                   I.fy ((q₂.2.1 : ℤ) - (off : ℤ)) ((q₂.2.2 : ℤ) - (off : ℤ))) :=
      Prod.ext (by omega) (by omega)
    have hp_eq := @I.inj_shift ((q₁.2.1 : ℤ) - (off : ℤ), (q₁.2.2 : ℤ) - (off : ℤ)) ((q₂.2.1 : ℤ) - (off : ℤ), (q₂.2.2 : ℤ) - (off : ℤ)) hsh_eq
    simp only [Prod.mk.injEq] at hp_eq
    have ha_eq : q₁.2.1 = q₂.2.1 := by omega
    have hb_eq : q₁.2.2 = q₂.2.2 := by omega
    exact Prod.ext hq1_eq_q2 (Prod.ext ha_eq hb_eq)
  calc ∑ q ∈ Dom₁, F₁ q
      = ∑ q ∈ Dom₁, F₂ (Φ q) := Finset.sum_congr rfl (fun q hq => (hΦ_mem q hq).2)
    _ = ∑ q' ∈ Dom₁.image Φ, F₂ q' := (Finset.sum_image (fun x hx y hy h => hΦ_inj hx hy h)).symm
    _ ≤ ∑ q' ∈ Dom, F₂ q' := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr (fun q hq => (hΦ_mem q hq).1))

/-! ### Part 2: Tiered Transfer-Matrix Certificate, Chain Induction, and `μ ≥ P / Q` -/

/-- Fixed brick count per bucket: `0 -> 1`, `1 -> 2`, `2 -> 3 (core)`, `3 -> 3 (tail)`. -/
def kOfBkt (bkt : Fin 4) : ℕ :=
  match bkt.val with
  | 0 => 1
  | 1 => 2
  | _ => 3

/-- Fixed bounding box width per bucket: `10` for `k = 1, 3` (`off = 9, S = 21`) and `12` for `k = 2` (`off = 11, S = 23`). -/
def offOfBkt (bkt : Fin 4) : ℕ := if bkt.val == 1 then 11 else 9
def sOfBkt (bkt : Fin 4) : ℕ := offOfBkt bkt + 12

/-- Complete tiered lower-bound transfer-matrix certificate (`W₂ = 12, W₃ = 10`). -/
structure LBCert where
  P : ℕ
  Q : ℕ
  hP : 0 < P
  hQ : 0 < Q
  t1 : LBTree RawEntry
  t2 : LBTree RawEntry
  t3c : LBTree RawEntry
  t3t : LBTree RawEntry
  h_valid : ∀ (bkt : Fin 4) (r : ℕ), r < (match bkt.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).size →
    let e := (match bkt.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).get r
    validRawShape (offOfBkt bkt + 1) e.shape = true ∧
    e.shape.length = kOfBkt bkt ∧
    (∀ pi < numParts (kOfBkt bkt), 0 < e.weight pi ∧ e.weight pi < 2 ^ 32)
  h_disj_shapes : ∀ (b₁ b₂ : Fin 4) (r₁ r₂ : ℕ),
    r₁ < (match b₁.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).size →
    r₂ < (match b₂.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).size →
    ((match b₁.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).get r₁).shape =
    ((match b₂.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).get r₂).shape →
    b₁ = b₂ ∧ r₁ = r₂
  h_base : 0 < t1.size ∧ (t1.get 0).shape = [⟨0, 0, false⟩]
  h_cw : ∀ (bkt : Fin 4) (r : ℕ) (pi : ℕ),
    r < (match bkt.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).size →
    pi < numParts (kOfBkt bkt) →
    let e := (match bkt.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).get r
    P ^ 3 * e.weight pi ≤
      P ^ 2 * Q * bucketCombSum 21 9 t1 e.shape pi +
      P * Q ^ 2 * bucketCombSum 23 11 t2 e.shape pi +
      Q ^ 3 * (bucketCombSum 21 9 t3c e.shape pi +
        if bkt.val ≠ 3 then bucketCombSum 21 9 t3t e.shape pi else 0)

def LBCert.tree (C : LBCert) (bkt : Fin 4) : LBTree RawEntry :=
  match bkt.val with | 0 => C.t1 | 1 => C.t2 | 2 => C.t3c | _ => C.t3t

def LBCert.allowedNext (bkt : Fin 4) : Finset (Fin 4) :=
  if bkt.val ≠ 3 then Finset.univ else {0, 1, 2}

/-- A single layer record in a concrete chain: `(bkt, r, dx, dy, part)`. -/
abbrev LayerRec := Fin 4 × ℕ × ℤ × ℤ × ℕ

/-- Concrete chain of height `H`: a list of length `H + 1` with head = top layer `z = H` and last = base `z = 0`. -/
def validExts (C : LBCert) (c : List LayerRec) : Finset (List LayerRec) :=
  match c with
  | [] => ∅
  | (bkt, r, dx, dy, pc) :: _ =>
    let Bc := ((C.tree bkt).get r).shape
    (LBCert.allowedNext bkt).biUnion fun bkt' =>
      let t' := C.tree bkt'
      let S := sOfBkt bkt'
      let off := offOfBkt bkt'
      (Finset.range t'.size).biUnion fun r' =>
        let Bn := (t'.get r').shape
        (Finset.range S).biUnion fun a =>
          (Finset.range S).biUnion fun b =>
            let ux : ℤ := (a : ℤ) - (off : ℤ)
            let uy : ℤ := (b : ℤ) - (off : ℤ)
            if transValid Bc pc Bn ux uy then
              {(bkt', r', dx + ux, dy + uy, transNextPart Bc pc Bn ux uy) :: c}
            else ∅

/-- Finite set of all valid concrete chains of height `H` (layers `z = 0, ..., H`). -/
def chains (C : LBCert) : ℕ → Finset (List LayerRec)
  | 0 => {[(0, 0, 0, 0, 0)]}
  | H + 1 => (chains C H).biUnion (validExts C)

/-- Total brick count of a chain. -/
def chainBricks : List LayerRec → ℕ
  | [] => 0
  | (bkt, _, _, _, _) :: rest => kOfBkt bkt + chainBricks rest

/-- Concrete 3D brick building of a chain (layers placed at `z = 0, 1, ..., length - 1`). -/
def chainBuilding (C : LBCert) : List LayerRec → Finset Brick
  | [] => ∅
  | (bkt, r, dx, dy, _) :: rest =>
    chainBuilding C rest ∪ placeLayer dx dy (rest.length : ℤ) ((C.tree bkt).get r).shape

/-- Full rooted building formed by attaching the 46-brick wall `topCap` at `z = H + 1, H + 2`. -/
def chainRootedBuilding (C : LBCert) (c : List LayerRec) : Finset Brick :=
  match c with
  | [] => ∅
  | (_, _, dx, dy, _) :: rest =>
    chainBuilding C c ∪ topCap dx dy ((rest.length : ℤ) + 1)

/-- End weight of a chain. -/
def chainWeight (C : LBCert) : List LayerRec → ℕ
  | [] => 0
  | (bkt, r, _, _, pc) :: _ => ((C.tree bkt).get r).weight pc

/-- Structural invariants of every chain `c ∈ chains C H`! -/
lemma chains_invariants (C : LBCert) : ∀ (H : ℕ) (c : List LayerRec), c ∈ chains C H →
    c.length = H + 1 ∧
    H + 1 ≤ chainBricks c ∧ chainBricks c ≤ 3 * H + 1 ∧
    (∃ bkt r dx dy pc rest,
      c = (bkt, r, dx, dy, pc) :: rest ∧
      r < (C.tree bkt).size ∧
      pc < numParts (kOfBkt bkt) ∧
      Brick.base ∈ chainBuilding C c ∧
      (∀ u ∈ chainBuilding C c, 0 ≤ u.z ∧ u.z ≤ (H : ℤ)) ∧
      (∀ u ∈ chainBuilding C c, u.z = 0 → u = Brick.base) ∧
      (∀ u ∈ chainBuilding C c, ∀ v ∈ chainBuilding C c, u ≠ v → Brick.disjoint3D u v) ∧
      (chainBuilding C c).card = chainBricks c ∧
      (∀ u ∈ chainBuilding C c, ∃ v ∈ placeLayer dx dy (H : ℤ) ((C.tree bkt).get r).shape, ConnIn (chainBuilding C c) u v) ∧
      (∀ i₁ i₂ (hi₁ : i₁ < ((C.tree bkt).get r).shape.length) (hi₂ : i₂ < ((C.tree bkt).get r).shape.length),
        partBlock ((C.tree bkt).get r).shape.length pc i₁ = partBlock ((C.tree bkt).get r).shape.length pc i₂ →
        ConnIn (chainBuilding C c)
          ((((C.tree bkt).get r).shape[i₁].shift dx dy).toBrick (H : ℤ))
          ((((C.tree bkt).get r).shape[i₂].shift dx dy).toBrick (H : ℤ)))) := by
  intro H
  induction H with
  | zero =>
    intro c hc
    simp only [chains, Finset.mem_singleton] at hc
    subst hc
    have hbase := C.h_base
    have hbl : chainBuilding C [(0, 0, 0, 0, 0)] = {Brick.base} := by
      simp [chainBuilding, LBCert.tree, hbase.2, placeLayer, Brick2D.shift, Brick2D.toBrick, Brick.base]
    refine ⟨rfl, by simp [chainBricks, kOfBkt], by simp [chainBricks, kOfBkt],
      0, 0, 0, 0, 0, [], rfl, hbase.1, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbl]; simp
    · intro u hu; rw [hbl, Finset.mem_singleton] at hu; subst hu; simp [Brick.base]
    · intro u hu _; rw [hbl, Finset.mem_singleton] at hu; exact hu
    · intro u hu v hv huv; rw [hbl, Finset.mem_singleton] at hu hv; subst hu; subst hv; exact (huv rfl).elim
    · rw [hbl]; simp [chainBricks, kOfBkt]
    · intro u hu; rw [hbl, Finset.mem_singleton] at hu; subst hu
      refine ⟨Brick.base, ?_, Relation.ReflTransGen.refl⟩
      simp [LBCert.tree, hbase.2, placeLayer, Brick2D.shift, Brick2D.toBrick, Brick.base]
    · intro i₁ i₂ hi₁ hi₂ _
      have hlen : ((C.tree 0).get 0).shape.length = 1 := by simp [LBCert.tree, hbase.2]
      have : i₁ = i₂ := by omega
      subst this; exact Relation.ReflTransGen.refl
  | succ H ih =>
    intro c hc
    simp only [chains, Finset.mem_biUnion] at hc
    obtain ⟨c₀, hc₀, hcext⟩ := hc
    obtain ⟨hlen₀, hlo₀, hhi₀, bkt₀, r₀, dx₀, dy₀, pc₀, rest₀, hc₀_eq, hr₀, hpc₀,
      hbase₀, hz₀, hz0_eq, hdisj₀, hcard₀, hI1₀, hI2₀⟩ := ih c₀ hc₀
    rw [hc₀_eq] at hcext
    simp only [validExts, Finset.mem_biUnion, Finset.mem_range] at hcext
    obtain ⟨bkt', _, r', hr', a, _, b, _, hstep⟩ := hcext
    split_ifs at hstep with hval
    · simp only [Finset.mem_singleton] at hstep
      subst hstep
      have hrest_len : c₀.length = H + 1 := hlen₀
      have hk' : 1 ≤ kOfBkt bkt' ∧ kOfBkt bkt' ≤ 3 := by
        unfold kOfBkt; fin_cases bkt' <;> decide
      have hv_bkt0 := C.h_valid bkt₀ r₀ hr₀
      have hv_bkt' := C.h_valid bkt' r' hr'
      have hlen_c : ((C.tree bkt₀).get r₀).shape.length = kOfBkt bkt₀ := hv_bkt0.2.1
      have hlen_n : ((C.tree bkt').get r').shape.length = kOfBkt bkt' := hv_bkt'.2.1
      have hk0 : 1 ≤ kOfBkt bkt₀ ∧ kOfBkt bkt₀ ≤ 3 := by
        unfold kOfBkt; fin_cases bkt₀ <;> decide
      set ux : ℤ := (a : ℤ) - (offOfBkt bkt' : ℤ)
      set uy : ℤ := (b : ℤ) - (offOfBkt bkt' : ℤ)
      set dx' := dx₀ + ux
      set dy' := dy₀ + uy
      set pc' := transNextPart ((C.tree bkt₀).get r₀).shape pc₀ ((C.tree bkt').get r').shape ux uy
      set Lnew := placeLayer dx' dy' ((H + 1 : ℕ) : ℤ) ((C.tree bkt').get r').shape
      have hB_eq : chainBuilding C ((bkt', r', dx', dy', pc') :: (bkt₀, r₀, dx₀, dy₀, pc₀) :: rest₀) =
          chainBuilding C c₀ ∪ Lnew := by
        rw [← hc₀_eq]; simp [chainBuilding, hrest_len, Lnew]
      have hdisj_new : Disjoint (chainBuilding C c₀) Lnew := by
        rw [Finset.disjoint_left]
        intro u hu0 huN
        have h1 := (hz₀ u hu0).2
        obtain ⟨_, _, hEq⟩ := mem_placeLayer.mp huN
        have h2 : u.z = ((H + 1 : ℕ) : ℤ) := by rw [← hEq]; rfl
        omega
      have htop_sub : placeLayer dx₀ dy₀ (H : ℤ) ((C.tree bkt₀).get r₀).shape ⊆ chainBuilding C c₀ := by
        rw [hc₀_eq]
        have hrl : rest₀.length = H := by rw [hc₀_eq] at hlen₀; simp at hlen₀; omega
        simp [chainBuilding, hrl]
      have hstep_conn := step_connectivity_sound
        (Bprev := chainBuilding C c₀) (Bc := ((C.tree bkt₀).get r₀).shape)
        (Bn := ((C.tree bkt').get r').shape) (pc := pc₀) (dx := dx₀) (dy := dy₀) (ux := ux) (uy := uy) (z := (H : ℤ))
        (by omega) (by omega) (by rwa [hlen_c]) htop_sub hI1₀ hI2₀ hval
      have hcastH : (H : ℤ) + 1 = ((H + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcastH] at hstep_conn
      refine ⟨by rw [← hc₀_eq]; simp [hlen₀], by rw [← hc₀_eq]; simp [chainBricks]; omega,
        by rw [← hc₀_eq]; simp [chainBricks]; omega,
        bkt', r', dx', dy', pc', c₀, by rw [hc₀_eq], hr',
        by rw [← hlen_n]; exact transNextPart_lt _ _ _ _ _ (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hB_eq]; exact Finset.mem_union_left _ hbase₀
      · intro u hu; rw [hB_eq, Finset.mem_union] at hu
        rcases hu with hu0 | huN
        · have := hz₀ u hu0; omega
        · obtain ⟨_, _, hEq⟩ := mem_placeLayer.mp huN
          have : u.z = ((H + 1 : ℕ) : ℤ) := by rw [← hEq]; rfl
          omega
      · intro u hu huz; rw [hB_eq, Finset.mem_union] at hu
        rcases hu with hu0 | huN
        · exact hz0_eq u hu0 huz
        · obtain ⟨_, _, hEq⟩ := mem_placeLayer.mp huN
          have : u.z = ((H + 1 : ℕ) : ℤ) := by rw [← hEq]; rfl
          omega
      · intro u hu v hv huv; rw [hB_eq, Finset.mem_union] at hu hv
        rcases hu with hu0 | huN <;> rcases hv with hv0 | hvN
        · exact hdisj₀ u hu0 v hv0 huv
        · left; have := (hz₀ u hu0).2
          obtain ⟨_, _, hEq⟩ := mem_placeLayer.mp hvN
          have : v.z = ((H + 1 : ℕ) : ℤ) := by rw [← hEq]; rfl
          omega
        · left; have := (hz₀ v hv0).2
          obtain ⟨_, _, hEq⟩ := mem_placeLayer.mp huN
          have : u.z = ((H + 1 : ℕ) : ℤ) := by rw [← hEq]; rfl
          omega
        · exact placeLayer_disjoint3D hv_bkt'.1 dx' dy' ((H + 1 : ℕ) : ℤ) u huN v hvN huv
      · have hv1 : validRawShape (offOfBkt bkt' + 1) ((C.tree bkt').get r').shape = true := hv_bkt'.1
        rw [hB_eq, Finset.card_union_of_disjoint hdisj_new, hcard₀]; dsimp only [Lnew]; rw [placeLayer_card hv1, hlen_n]
        rw [← hc₀_eq]; simp [chainBricks]; omega
      · rw [hB_eq]; exact hstep_conn.1
      · rw [hB_eq]; exact hstep_conn.2
    · simp at hstep

/-- Every chain in `chains C H` maps to a valid `IsRootedBuilding` of cardinality `chainBricks c + 46`! -/
lemma chainRootedBuilding_valid (C : LBCert) {H : ℕ} {c : List LayerRec} (hc : c ∈ chains C H) :
    IsRootedBuilding (chainRootedBuilding C c) ∧
    (chainRootedBuilding C c).card = chainBricks c + 46 := by
  obtain ⟨hlen, _, _, bkt, r, dx, dy, pc, rest, hc_eq, hr, _, hbase, hz, hz0, hdisj, hcard, hI1, _⟩ :=
    chains_invariants C H c hc
  have hrl : rest.length = H := by rw [hc_eq] at hlen; simp at hlen; omega
  have hv := (C.h_valid bkt r hr).1
  have hW12 : offOfBkt bkt + 1 ≤ 12 := by unfold offOfBkt; split_ifs <;> omega
  have htop_sub : placeLayer dx dy (H : ℤ) ((C.tree bkt).get r).shape ⊆ chainBuilding C c := by
    rw [hc_eq]; simp [chainBuilding, hrl]
  have hrb_eq : chainRootedBuilding C c = chainBuilding C c ∪ topCap dx dy ((H : ℤ) + 1) := by
    conv_lhs => rw [hc_eq]
    simp [chainRootedBuilding, hrl, ← hc_eq]
  rw [hrb_eq, ← hcard]
  exact attach_topCap_rooted hW12 hv hbase hz hz0 hdisj htop_sub hI1

/-- **CHAIN-TO-BUILDING INJECTIVITY:** Distinct chains in `chains C H` produce distinct rooted buildings! -/
lemma chainRootedBuilding_inj (C : LBCert) (H : ℕ) :
    Set.InjOn (chainRootedBuilding C) ↑(chains C H) := by
  -- First prove `chainBuilding C` is injective on `chains C H` by induction on `H`!
  have h_layer_filter : ∀ (k : ℕ) (c : List LayerRec), c ∈ chains C k →
      ∀ (bkt : Fin 4) (r : ℕ) (dx dy : ℤ) (pc : ℕ) (rest : List LayerRec),
        c = (bkt, r, dx, dy, pc) :: rest →
        (chainBuilding C c).filter (fun u => u.z = (k : ℤ)) =
          placeLayer dx dy (k : ℤ) ((C.tree bkt).get r).shape ∧
        (chainBuilding C c).filter (fun u => u.z < (k : ℤ)) = chainBuilding C rest := by
    intro k c hc bkt r dx dy pc rest hceq
    have hinv := chains_invariants C k c hc
    have hrl : rest.length = k := by rw [hceq] at hinv; simp at hinv; omega
    have hrest_z : ∀ u ∈ chainBuilding C rest, u.z < (k : ℤ) := by
      cases k with
      | zero =>
        have : rest = [] := List.eq_nil_of_length_eq_zero hrl
        subst this; simp [chainBuilding]
      | succ m =>
        simp only [chains, Finset.mem_biUnion] at hc
        obtain ⟨c₀, hc₀, hcext⟩ := hc
        -- Extract `c₀ = rest` from `validExts`!
        have hc0_eq : c₀ = rest := by
          cases c₀ with
          | nil => simp [validExts] at hcext
          | cons hd tl =>
            simp only [validExts, Finset.mem_biUnion, Finset.mem_range] at hcext
            obtain ⟨_, _, _, _, _, _, _, _, hs⟩ := hcext
            split_ifs at hs
            · simp only [Finset.mem_singleton, hceq, List.cons.injEq] at hs
              exact hs.2.symm
            · simp at hs
        rw [← hc0_eq]
        have := (chains_invariants C m c₀ hc₀).2.2.2
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hz₀, _⟩ := this
        intro u hu; have := (hz₀ u hu).2; omega
    constructor
    · ext u
      simp only [Finset.mem_filter, hceq, chainBuilding, hrl, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, huz⟩
        · exfalso; have := hrest_z u hu; omega
        · exact hu
      · intro hu
        obtain ⟨_, _, hEq⟩ := mem_placeLayer.mp hu
        exact ⟨Or.inr hu, by rw [← hEq]; rfl⟩
    · ext u
      simp only [Finset.mem_filter, hceq, chainBuilding, hrl, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, huz⟩
        · exact hu
        · exfalso; obtain ⟨_, _, hEq⟩ := mem_placeLayer.mp hu
          have : u.z = (k : ℤ) := by rw [← hEq]; rfl
          omega
      · intro hu; exact ⟨Or.inl hu, hrest_z u hu⟩
  have hB_inj : ∀ k : ℕ, Set.InjOn (chainBuilding C) ↑(chains C k) := by
    intro k
    induction k with
    | zero =>
      intro c₁ hc₁ c₂ hc₂ _
      simp only [Finset.mem_coe, chains, Finset.mem_singleton] at hc₁ hc₂
      rw [hc₁, hc₂]
    | succ m ih =>
      intro c₁ hc₁ c₂ hc₂ hBeq
      have hc1' := Finset.mem_coe.mp hc₁
      have hc2' := Finset.mem_coe.mp hc₂
      simp only [chains, Finset.mem_biUnion] at hc1' hc2'
      obtain ⟨p₁, hp₁, hext₁⟩ := hc1'
      obtain ⟨p₂, hp₂, hext₂⟩ := hc2'
      -- Extract top layers of `c₁` and `c₂`
      obtain ⟨_, _, _, bkt₁, r₁, dx₁, dy₁, pc₁, rest₁, hceq₁, hr₁, _, _⟩ := chains_invariants C (m + 1) c₁ (Finset.mem_coe.mp hc₁)
      obtain ⟨_, _, _, bkt₂, r₂, dx₂, dy₂, pc₂, rest₂, hceq₂, hr₂, _, _⟩ := chains_invariants C (m + 1) c₂ (Finset.mem_coe.mp hc₂)
      have hrest1_eq : rest₁ = p₁ := by
        cases p₁ with
        | nil => simp [validExts] at hext₁
        | cons hd tl =>
          simp only [validExts, Finset.mem_biUnion, Finset.mem_range] at hext₁
          obtain ⟨_, _, _, _, _, _, _, _, hs⟩ := hext₁
          split_ifs at hs
          · simp only [Finset.mem_singleton, hceq₁, List.cons.injEq] at hs; exact hs.2
          · simp at hs
      have hrest2_eq : rest₂ = p₂ := by
        cases p₂ with
        | nil => simp [validExts] at hext₂
        | cons hd tl =>
          simp only [validExts, Finset.mem_biUnion, Finset.mem_range] at hext₂
          obtain ⟨_, _, _, _, _, _, _, _, hs⟩ := hext₂
          split_ifs at hs
          · simp only [Finset.mem_singleton, hceq₂, List.cons.injEq] at hs; exact hs.2
          · simp at hs
      have hfl₁ := h_layer_filter (m + 1) c₁ (Finset.mem_coe.mp hc₁) bkt₁ r₁ dx₁ dy₁ pc₁ rest₁ hceq₁
      have hfl₂ := h_layer_filter (m + 1) c₂ (Finset.mem_coe.mp hc₂) bkt₂ r₂ dx₂ dy₂ pc₂ rest₂ hceq₂
      -- Top layer equality -> `(bkt₁, r₁, dx₁, dy₁) = (bkt₂, r₂, dx₂, dy₂)`!
      have htop_eq : placeLayer dx₁ dy₁ ((m + 1 : ℕ) : ℤ) ((C.tree bkt₁).get r₁).shape =
          placeLayer dx₂ dy₂ ((m + 1 : ℕ) : ℤ) ((C.tree bkt₂).get r₂).shape := by
        rw [← hfl₁.1, ← hfl₂.1, hBeq]
      obtain ⟨hdx, hdy, hsh⟩ := placeLayer_injective (C.h_valid bkt₁ r₁ hr₁).1 (C.h_valid bkt₂ r₂ hr₂).1 htop_eq
      obtain ⟨hbkt, hr⟩ := C.h_disj_shapes bkt₁ bkt₂ r₁ r₂ hr₁ hr₂ hsh
      -- Lower layers equality -> `p₁ = p₂` by IH!
      have hprev_B : chainBuilding C p₁ = chainBuilding C p₂ := by
        rw [← hrest1_eq, ← hrest2_eq, ← hfl₁.2, ← hfl₂.2, hBeq]
      have hp_eq : p₁ = p₂ := ih (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) hprev_B
      -- Since `p₁ = p₂` and `(bkt₁, r₁, dx₁, dy₁) = (bkt₂, r₂, dx₂, dy₂)`, `pc₁ = pc₂` deterministically!
      have hpc_eq : pc₁ = pc₂ := by
        subst hbkt; subst hr; subst hdx; subst hdy; subst hp_eq
        cases p₁ with
        | nil => simp [validExts] at hext₁
        | cons hd tl =>
          rcases hd with ⟨b0, r0, dx0, dy0, pc0⟩
          simp only [validExts, Finset.mem_biUnion, Finset.mem_range] at hext₁ hext₂
          obtain ⟨bk1, _, rr1, _, a₁, _, b₁, _, hs₁⟩ := hext₁
          obtain ⟨bk2, _, rr2, _, a₂, _, b₂, _, hs₂⟩ := hext₂
          split_ifs at hs₁ <;> split_ifs at hs₂
          · simp only [Finset.mem_singleton, hceq₁, hceq₂, List.cons.injEq, Prod.mk.injEq] at hs₁ hs₂
            rcases hs₁.1 with ⟨hbk1, hrr1, hdx1, hdy1, hpc1⟩
            rcases hs₂.1 with ⟨hbk2, hrr2, hdx2, hdy2, hpc2⟩
            subst hbk1; subst hrr1; subst hbk2; subst hrr2
            have hux_eq : (a₁ : ℤ) - (offOfBkt bkt₁ : ℤ) = (a₂ : ℤ) - (offOfBkt bkt₁ : ℤ) := by omega
            have huy_eq : (b₁ : ℤ) - (offOfBkt bkt₁ : ℤ) = (b₂ : ℤ) - (offOfBkt bkt₁ : ℤ) := by omega
            rw [hpc1, hpc2, hux_eq, huy_eq]
          · simp at hs₂
          · simp at hs₁
          · simp at hs₁
      rw [hceq₁, hceq₂, hrest1_eq, hrest2_eq, hbkt, hr, hdx, hdy, hpc_eq, hp_eq]
  -- Now recover `chainBuilding C c = (chainRootedBuilding C c).filter (fun u => u.z ≤ H)`!
  intro c₁ hc₁ c₂ hc₂ hReq
  have hrec : ∀ c ∈ chains C H, (chainRootedBuilding C c).filter (fun u => u.z ≤ (H : ℤ)) = chainBuilding C c := by
    intro c hc
    obtain ⟨hlen, _, _, bkt, r, dx, dy, pc, rest, hceq, _, _, _, hz, _⟩ := chains_invariants C H c hc
    have hrl : rest.length = H := by rw [hceq] at hlen; simp at hlen; omega
    have hrb_eq : chainRootedBuilding C c = chainBuilding C c ∪ topCap dx dy ((H : ℤ) + 1) := by
      conv_lhs => rw [hceq]; simp [chainRootedBuilding, hrl, ← hceq]
    rw [hrb_eq]
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hu | hu, huz⟩
      · exact hu
      · exfalso; have := topCap_z_ge dx dy ((H : ℤ) + 1) u hu; omega
    · intro hu; exact ⟨Or.inl hu, (hz u hu).2⟩
  apply hB_inj H hc₁ hc₂
  rw [← hrec c₁ (Finset.mem_coe.mp hc₁), ← hrec c₂ (Finset.mem_coe.mp hc₂), hReq]

/-- **CHAIN WEIGHT INDUCTION:**
For `λ = P / Q`, `∑_{c ∈ chains C H} λ^{-chainBricks c} * chainWeight C c ≥ λ^{-1} * W(base)`! -/
lemma chain_weight_induction (C : LBCert) :
    let lam : ℝ := (C.P : ℝ) / (C.Q : ℝ)
    ∀ H : ℕ,
      lam⁻¹ * (((C.t1.get 0).weight 0 : ℕ) : ℝ) ≤
        ∑ c ∈ chains C H, lam ^ (-(chainBricks c : ℤ)) * ((chainWeight C c : ℕ) : ℝ) := by
  intro lam H
  have hP_pos : (0 : ℝ) < (C.P : ℝ) := Nat.cast_pos.mpr C.hP
  have hQ_pos : (0 : ℝ) < (C.Q : ℝ) := Nat.cast_pos.mpr C.hQ
  have hlam_pos : 0 < lam := div_pos hP_pos hQ_pos
  induction H with
  | zero =>
    simp [chains, chainBricks, chainWeight, LBCert.tree, kOfBkt]
  | succ H ih =>
    refine le_trans ih ?_
    -- Show `chains C (H + 1)` is a pairwise disjoint `biUnion` over `chains C H`!
    have hpw : Set.PairwiseDisjoint (↑(chains C H) : Set (List LayerRec)) (validExts C) := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      cases c₁ with
      | nil => simp [validExts] at hx₁
      | cons _ _ =>
        cases c₂ with
        | nil => simp [validExts] at hx₂
        | cons _ _ =>
          simp only [validExts, Finset.mem_biUnion, Finset.mem_range] at hx₁ hx₂
          obtain ⟨_, _, _, _, _, _, _, _, hs₁⟩ := hx₁
          obtain ⟨_, _, _, _, _, _, _, _, hs₂⟩ := hx₂
          split_ifs at hs₁ <;> split_ifs at hs₂
          · simp only [Finset.mem_singleton] at hs₁ hs₂
            rw [hs₁] at hs₂
            exact hne (List.cons.inj hs₂).2
          · simp at hs₂
          · simp at hs₁
          · simp at hs₁
    rw [chains, Finset.sum_biUnion hpw]
    apply Finset.sum_le_sum
    intro c hc
    obtain ⟨_, _, _, bkt, r, dx, dy, pc, rest, hceq, hr, hpc, _⟩ := chains_invariants C H c hc
    -- Evaluate `∑ c' ∈ validExts C c, lam^(-chainBricks c') * chainWeight C c'`
    -- Notice all 4 buckets and all `(r', a, b)` produce pairwise distinct heads `(bkt', r', dx + a - off, dy + b - off, ...)`!
    have hstep_sum :
        ∑ c' ∈ validExts C c, lam ^ (-(chainBricks c' : ℤ)) * ((chainWeight C c' : ℕ) : ℝ) =
          lam ^ (-(chainBricks c : ℤ)) *
            (lam ^ (-1 : ℤ) * ((bucketCombSum 21 9 C.t1 ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
             lam ^ (-2 : ℤ) * ((bucketCombSum 23 11 C.t2 ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
             lam ^ (-3 : ℤ) * (((bucketCombSum 21 9 C.t3c ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
               if bkt.val ≠ 3 then ((bucketCombSum 21 9 C.t3t ((C.tree bkt).get r).shape pc : ℕ) : ℝ) else 0)) := by
      have hbkt_sum : ∀ bkt' : Fin 4,
          let t' := C.tree bkt'
          let S := sOfBkt bkt'
          let off := offOfBkt bkt'
          let Bc := ((C.tree bkt).get r).shape
          ∑ c' ∈ (Finset.range t'.size).biUnion (fun r' =>
            (Finset.range S).biUnion (fun a =>
              (Finset.range S).biUnion (fun b =>
                if transValid Bc pc (t'.get r').shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) then
                  {(bkt', r', dx + ((a : ℤ) - (off : ℤ)), dy + ((b : ℤ) - (off : ℤ)),
                    transNextPart Bc pc (t'.get r').shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))) :: c}
                else ∅))),
            lam ^ (-(chainBricks c' : ℤ)) * ((chainWeight C c' : ℕ) : ℝ) =
          lam ^ (-(chainBricks c : ℤ)) * lam ^ (-(kOfBkt bkt' : ℤ)) *
            ((bucketCombSum S off t' Bc pc : ℕ) : ℝ) := by
        intro bkt' t' S off Bc
        rw [Finset.sum_biUnion]
        · unfold bucketCombSum
          push_cast
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r' _
          rw [Finset.sum_biUnion]
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_biUnion]
            · rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro b _
              split_ifs with hv
              · simp only [Finset.sum_singleton, chainBricks, chainWeight]
                have hexp : -((kOfBkt bkt' + chainBricks c : ℕ) : ℤ) = -(chainBricks c : ℤ) + -(kOfBkt bkt' : ℤ) := by
                  push_cast; ring
                rw [hexp, zpow_add₀ hlam_pos.ne']
              · simp
            · intro b₁ _ b₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
              split_ifs at hx₁ <;> split_ifs at hx₂ <;> simp at hx₁ hx₂
              rw [hx₁] at hx₂
              have h1 := (List.cons.inj hx₂).1
              simp only [Prod.mk.injEq] at h1; omega
          · intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
            simp only [Finset.mem_biUnion, Finset.mem_range] at hx₁ hx₂
            obtain ⟨b₁, _, hb₁⟩ := hx₁; obtain ⟨b₂, _, hb₂⟩ := hx₂
            split_ifs at hb₁ <;> split_ifs at hb₂ <;> simp at hb₁ hb₂
            rw [hb₁] at hb₂
            have h1 := (List.cons.inj hb₂).1
            simp only [Prod.mk.injEq] at h1; omega
        · intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
          simp only [Finset.mem_biUnion, Finset.mem_range] at hx₁ hx₂
          obtain ⟨a₁, _, b₁, _, hb₁⟩ := hx₁; obtain ⟨a₂, _, b₂, _, hb₂⟩ := hx₂
          split_ifs at hb₁ <;> split_ifs at hb₂ <;> simp at hb₁ hb₂
          rw [hb₁] at hb₂
          have h1 := (List.cons.inj hb₂).1
          simp only [Prod.mk.injEq] at h1; exact hne h1.2.1
      have hdisj_bkt : Set.PairwiseDisjoint (↑(LBCert.allowedNext bkt) : Set (Fin 4)) (fun bkt' =>
          let t' := C.tree bkt'
          let S := sOfBkt bkt'
          let off := offOfBkt bkt'
          let Bc := ((C.tree bkt).get r).shape
          (Finset.range t'.size).biUnion fun r' =>
            (Finset.range S).biUnion fun a =>
              (Finset.range S).biUnion fun b =>
                if transValid Bc pc (t'.get r').shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ)) then
                  {(bkt', r', dx + ((a : ℤ) - (off : ℤ)), dy + ((b : ℤ) - (off : ℤ)),
                    transNextPart Bc pc (t'.get r').shape ((a : ℤ) - (off : ℤ)) ((b : ℤ) - (off : ℤ))) :: c}
                else ∅) := by
        intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [Finset.mem_biUnion, Finset.mem_range] at hx₁ hx₂
        obtain ⟨_, _, _, _, _, _, hb₁⟩ := hx₁; obtain ⟨_, _, _, _, _, _, hb₂⟩ := hx₂
        split_ifs at hb₁ <;> split_ifs at hb₂ <;> simp at hb₁ hb₂
        rw [hb₁] at hb₂
        exact hne (Prod.mk.inj (List.cons.inj hb₂).1).1
      conv_lhs => rw [hceq]; simp only [validExts, ← hceq]
      rw [Finset.sum_biUnion hdisj_bkt]
      have hall := fun bkt' => hbkt_sum bkt'
      simp only [hall]
      by_cases hcore : bkt.val ≠ 3
      · have hne3 : ¬(bkt.val = 3) := hcore
        have hallow : LBCert.allowedNext bkt = Finset.univ := by simp [LBCert.allowedNext, hcore]
        rw [hallow, Fin.sum_univ_four]
        simp only [Fin.isValue, kOfBkt, sOfBkt, offOfBkt, LBCert.tree]
        norm_num
        simp only [hne3, ↓reduceIte]
        ring
      · have hallow : LBCert.allowedNext bkt = {0, 1, 2} := by simp [LBCert.allowedNext, hcore]
        rw [hallow]
        simp only [hcore, ↓reduceIte]
        have hsum3 : ∑ x ∈ ({0, 1, 2} : Finset (Fin 4)),
            lam ^ (-(chainBricks c : ℤ)) * lam ^ (-(kOfBkt x : ℤ)) *
              ((bucketCombSum (sOfBkt x) (offOfBkt x) (C.tree x) ((C.tree bkt).get r).shape pc : ℕ) : ℝ) =
            lam ^ (-(chainBricks c : ℤ)) * lam ^ (-(kOfBkt 0 : ℤ)) *
              ((bucketCombSum (sOfBkt 0) (offOfBkt 0) (C.tree 0) ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
            lam ^ (-(chainBricks c : ℤ)) * lam ^ (-(kOfBkt 1 : ℤ)) *
              ((bucketCombSum (sOfBkt 1) (offOfBkt 1) (C.tree 1) ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
            lam ^ (-(chainBricks c : ℤ)) * lam ^ (-(kOfBkt 2 : ℤ)) *
              ((bucketCombSum (sOfBkt 2) (offOfBkt 2) (C.tree 2) ((C.tree bkt).get r).shape pc : ℕ) : ℝ) := by
          simp [Finset.sum_insert, Finset.sum_singleton]; ring
        rw [hsum3]
        simp only [kOfBkt, sOfBkt, offOfBkt, LBCert.tree]
        norm_num
        ring
    rw [hstep_sum]
    have hcw_nat := C.h_cw bkt r pc hr hpc
    have hcw_real :
        (C.P : ℝ) ^ 3 * (((((C.tree bkt).get r).weight pc : ℕ) : ℝ)) ≤
          (C.P : ℝ) ^ 2 * (C.Q : ℝ) * ((bucketCombSum 21 9 C.t1 ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
          (C.P : ℝ) * (C.Q : ℝ) ^ 2 * ((bucketCombSum 23 11 C.t2 ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
          (C.Q : ℝ) ^ 3 * (((bucketCombSum 21 9 C.t3c ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
            if bkt.val ≠ 3 then ((bucketCombSum 21 9 C.t3t ((C.tree bkt).get r).shape pc : ℕ) : ℝ) else 0) := by
      have hcast : ((C.P ^ 3 * ((C.tree bkt).get r).weight pc : ℕ) : ℝ) ≤
          ((C.P ^ 2 * C.Q * bucketCombSum 21 9 C.t1 ((C.tree bkt).get r).shape pc +
            C.P * C.Q ^ 2 * bucketCombSum 23 11 C.t2 ((C.tree bkt).get r).shape pc +
            C.Q ^ 3 * (bucketCombSum 21 9 C.t3c ((C.tree bkt).get r).shape pc +
              if bkt.val ≠ 3 then bucketCombSum 21 9 C.t3t ((C.tree bkt).get r).shape pc else 0) : ℕ) : ℝ) := by
        exact_mod_cast hcw_nat
      split_ifs at hcast ⊢ <;> push_cast at hcast ⊢ <;> linarith
    -- Divide `hcw_real` by `P^3 > 0`!
    have hP3_pos : (0 : ℝ) < (C.P : ℝ) ^ 3 := pow_pos hP_pos 3
    have hdiv_ineq :
        (((((C.tree bkt).get r).weight pc : ℕ) : ℝ)) ≤
          lam ^ (-1 : ℤ) * ((bucketCombSum 21 9 C.t1 ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
          lam ^ (-2 : ℤ) * ((bucketCombSum 23 11 C.t2 ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
          lam ^ (-3 : ℤ) * (((bucketCombSum 21 9 C.t3c ((C.tree bkt).get r).shape pc : ℕ) : ℝ) +
            if bkt.val ≠ 3 then ((bucketCombSum 21 9 C.t3t ((C.tree bkt).get r).shape pc : ℕ) : ℝ) else 0) := by
      have h1 : lam ^ (-1 : ℤ) = (C.Q : ℝ) / (C.P : ℝ) := by
        dsimp [lam]; rw [zpow_neg_one, inv_div]
      have h2 : lam ^ (-2 : ℤ) = (C.Q : ℝ) ^ 2 / (C.P : ℝ) ^ 2 := by
        dsimp [lam]; rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div]
      have h3 : lam ^ (-3 : ℤ) = (C.Q : ℝ) ^ 3 / (C.P : ℝ) ^ 3 := by
        dsimp [lam]; rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, div_pow, inv_div]
      rw [h1, h2, h3]
      have := (div_le_div_iff_of_pos_right hP3_pos).mpr hcw_real
      field_simp [hP_pos.ne'] at this ⊢
      linarith
    have hcw_eq : chainWeight C c = ((C.tree bkt).get r).weight pc := by rw [hceq]; rfl
    rw [hcw_eq]
    exact mul_le_mul_of_nonneg_left hdiv_ineq (zpow_nonneg hlam_pos.le _)

/-- **MASTER LOWER-BOUND THEOREM:**
Every valid `LBCert` proves `(C.P : ℝ) / (C.Q : ℝ) ≤ legoMu` via pigeonhole and `Limits.le_legoMu_of_pigeonhole`! -/
theorem legoMu_ge_of_cert (C : LBCert)
    (htend : Filter.Tendsto (fun n : ℕ => (rootedCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu)) :
    (C.P : ℝ) / (C.Q : ℝ) ≤ legoMu := by
  set lam : ℝ := (C.P : ℝ) / (C.Q : ℝ)
  have hP_pos : (0 : ℝ) < (C.P : ℝ) := Nat.cast_pos.mpr C.hP
  have hQ_pos : (0 : ℝ) < (C.Q : ℝ) := Nat.cast_pos.mpr C.hQ
  have hlam_pos : 0 < lam := div_pos hP_pos hQ_pos
  have hbase_w_pos : 0 < (C.t1.get 0).weight 0 := (C.h_valid 0 0 C.h_base.1).2.2 0 (by decide) |>.1
  set c_const : ℝ := ((((C.t1.get 0).weight 0 : ℕ) : ℝ) / ((2 ^ 32 : ℕ) : ℝ)) * lam ^ (-47 : ℤ)
  have hc_pos : 0 < c_const := by
    dsimp [c_const]
    have h1 : (0 : ℝ) < (((C.t1.get 0).weight 0 : ℕ) : ℝ) := Nat.cast_pos.mpr hbase_w_pos
    have h2 : (0 : ℝ) < ((2 ^ 32 : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < lam ^ (-47 : ℤ) := zpow_pos hlam_pos _
    positivity
  apply le_legoMu_of_pigeonhole (lam := lam) (K := 3) (C₀ := 47) (c := c_const) hc_pos hlam_pos (by omega) htend
  intro H hH
  have hind := chain_weight_induction C H
  -- Upper bound every chain weight by `2^32`, and group `chains C H` by `N = chainBricks c ∈ [H+1, 3H+1]`!
  have hw_le : ∀ c ∈ chains C H, ((chainWeight C c : ℕ) : ℝ) ≤ ((2 ^ 32 : ℕ) : ℝ) := by
    intro c hc
    obtain ⟨_, _, _, bkt, r, _, _, pc, _, hceq, hr, hpc, _⟩ := chains_invariants C H c hc
    have hlt := ((C.h_valid bkt r hr).2.2 pc hpc).2
    have hcw : chainWeight C c = ((C.tree bkt).get r).weight pc := by rw [hceq]; rfl
    rw [hcw]; exact_mod_cast hlt.le
  have hbound1 :
      lam⁻¹ * (((C.t1.get 0).weight 0 : ℕ) : ℝ) ≤
        ((2 ^ 32 : ℕ) : ℝ) * ∑ N ∈ Finset.Icc (H + 1) (3 * H + 1),
          ((chains C H).filter (fun c => chainBricks c = N)).card * lam ^ (-(N : ℤ)) := by
    calc lam⁻¹ * (((C.t1.get 0).weight 0 : ℕ) : ℝ)
        ≤ ∑ c ∈ chains C H, lam ^ (-(chainBricks c : ℤ)) * ((chainWeight C c : ℕ) : ℝ) := hind
      _ ≤ ∑ c ∈ chains C H, lam ^ (-(chainBricks c : ℤ)) * ((2 ^ 32 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum; intro c hc
          exact mul_le_mul_of_nonneg_left (hw_le c hc) (zpow_nonneg hlam_pos.le _)
      _ = ((2 ^ 32 : ℕ) : ℝ) * ∑ c ∈ chains C H, lam ^ (-(chainBricks c : ℤ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
      _ = ((2 ^ 32 : ℕ) : ℝ) * ∑ N ∈ Finset.Icc (H + 1) (3 * H + 1),
            ∑ c ∈ (chains C H).filter (fun c => chainBricks c = N), lam ^ (-(chainBricks c : ℤ)) := by
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (g := chainBricks) (t := Finset.Icc (H + 1) (3 * H + 1))]
          intro c hc
          have hinv := chains_invariants C H c hc
          rw [Finset.mem_Icc]; exact ⟨hinv.2.1, hinv.2.2.1⟩
      _ = ((2 ^ 32 : ℕ) : ℝ) * ∑ N ∈ Finset.Icc (H + 1) (3 * H + 1),
            ((chains C H).filter (fun c => chainBricks c = N)).card * lam ^ (-(N : ℤ)) := by
          congr 1; apply Finset.sum_congr rfl; intro N _
          rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2]), Finset.sum_const, nsmul_eq_mul]
  -- Each filtered fiber embeds injectively into `{B | IsRootedBuilding B ∧ B.card = N + 46}`!
  have hfiber_le : ∀ N ∈ Finset.Icc (H + 1) (3 * H + 1),
      ((chains C H).filter (fun c => chainBricks c = N)).card ≤ rootedCount (N + 46) := by
    intro N _
    set S_f := (chains C H).filter (fun c => chainBricks c = N)
    have himg_sub : (S_f.image (chainRootedBuilding C) : Set (Finset Brick)) ⊆
        {B : Finset Brick | IsRootedBuilding B ∧ B.card = N + 46} := by
      intro B hB
      simp only [Finset.mem_coe, Finset.mem_image, S_f, Finset.mem_filter] at hB
      obtain ⟨c, ⟨hc, hbr⟩, rfl⟩ := hB
      have hv := chainRootedBuilding_valid C hc
      exact ⟨hv.1, by rw [hv.2, hbr]⟩
    have hfin : {B : Finset Brick | IsRootedBuilding B ∧ B.card = N + 46}.Finite :=
      finite_rootedBuildings (N + 46)
    have hinj : Set.InjOn (chainRootedBuilding C) ↑S_f :=
      (chainRootedBuilding_inj C H).mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
    calc S_f.card
        = (S_f.image (chainRootedBuilding C)).card := (Finset.card_image_of_injOn hinj).symm
      _ = Set.ncard (S_f.image (chainRootedBuilding C) : Set (Finset Brick)) := (Set.ncard_coe_finset _).symm
      _ ≤ Set.ncard {B : Finset Brick | IsRootedBuilding B ∧ B.card = N + 46} := Set.ncard_le_ncard himg_sub hfin
      _ = rootedCount (N + 46) := rfl
  -- Pigeonhole over `N ∈ Icc (H + 1) (3 * H + 1)` (`card = 2*H + 1 ≤ 3*H + 47`)!
  have hIcc_ne : (Finset.Icc (H + 1) (3 * H + 1)).Nonempty := ⟨H + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨N, hN_mem, hN_max⟩ := Finset.exists_max_image (Finset.Icc (H + 1) (3 * H + 1))
    (fun N => (rootedCount (N + 46) : ℝ) * lam ^ (-(N : ℤ))) hIcc_ne
  have hsum_le_max :
      ∑ M ∈ Finset.Icc (H + 1) (3 * H + 1),
        (((chains C H).filter (fun c => chainBricks c = M)).card : ℝ) * lam ^ (-(M : ℤ)) ≤
      ((3 * H + 47 : ℕ) : ℝ) * ((rootedCount (N + 46) : ℝ) * lam ^ (-(N : ℤ))) := by
    calc _ ≤ ∑ M ∈ Finset.Icc (H + 1) (3 * H + 1), (rootedCount (M + 46) : ℝ) * lam ^ (-(M : ℤ)) := by
            apply Finset.sum_le_sum; intro M hM
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_le M hM) (zpow_nonneg hlam_pos.le _)
      _ ≤ ∑ _M ∈ Finset.Icc (H + 1) (3 * H + 1), (rootedCount (N + 46) : ℝ) * lam ^ (-(N : ℤ)) :=
            Finset.sum_le_sum (fun M hM => hN_max M hM)
      _ = ((Finset.Icc (H + 1) (3 * H + 1)).card : ℝ) * ((rootedCount (N + 46) : ℝ) * lam ^ (-(N : ℤ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * H + 47 : ℕ) : ℝ) * ((rootedCount (N + 46) : ℝ) * lam ^ (-(N : ℤ))) := by
            have hcard_le : (Finset.Icc (H + 1) (3 * H + 1)).card ≤ 3 * H + 47 := by
              rw [Nat.card_Icc]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
              (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hlam_pos.le _))
  have hN_bounds := Finset.mem_Icc.mp hN_mem
  refine ⟨N + 46, by omega, by omega, ?_⟩
  have h2_32_pos : (0 : ℝ) < ((2 ^ 32 : ℕ) : ℝ) := by positivity
  have hKH_pos : (0 : ℝ) < ((3 * H + 47 : ℕ) : ℝ) := by positivity
  have hcomb : lam⁻¹ * (((C.t1.get 0).weight 0 : ℕ) : ℝ) ≤
      ((2 ^ 32 : ℕ) : ℝ) * (((3 * H + 47 : ℕ) : ℝ) * ((rootedCount (N + 46) : ℝ) * lam ^ (-(N : ℤ)))) :=
    le_trans hbound1 (mul_le_mul_of_nonneg_left hsum_le_max h2_32_pos.le)
  have hpow_eq : lam ^ (-47 : ℤ) * lam ^ (N + 46) = lam⁻¹ * lam ^ (N : ℤ) := by
    rw [← zpow_natCast lam (N + 46), ← zpow_add₀ hlam_pos.ne', ← zpow_neg_one, ← zpow_add₀ hlam_pos.ne']
    congr 1; push_cast; ring
  have hmul_pow : (lam⁻¹ * (((C.t1.get 0).weight 0 : ℕ) : ℝ)) * lam ^ (N : ℤ) ≤
      (((2 ^ 32 : ℕ) : ℝ) * ((3 * H + 47 : ℕ) : ℝ)) * (rootedCount (N + 46) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (zpow_nonneg hlam_pos.le (N : ℤ))
    have hcancel : lam ^ (-(N : ℤ)) * lam ^ (N : ℤ) = 1 := by
      rw [← zpow_add₀ hlam_pos.ne', neg_add_cancel, zpow_zero]
    have hrhs : ((2 ^ 32 : ℕ) : ℝ) * (((3 * H + 47 : ℕ) : ℝ) * ((rootedCount (N + 46) : ℝ) * lam ^ (-(N : ℤ)))) * lam ^ (N : ℤ) =
        (((2 ^ 32 : ℕ) : ℝ) * ((3 * H + 47 : ℕ) : ℝ)) * (rootedCount (N + 46) : ℝ) := by
      calc _ = (((2 ^ 32 : ℕ) : ℝ) * ((3 * H + 47 : ℕ) : ℝ)) * (rootedCount (N + 46) : ℝ) * (lam ^ (-(N : ℤ)) * lam ^ (N : ℤ)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    exact le_of_le_of_eq hmul hrhs
  dsimp only [c_const]
  rw [div_mul_eq_mul_div, div_le_iff₀ hKH_pos]
  have hrew : ((((C.t1.get 0).weight 0 : ℕ) : ℝ) / ((2 ^ 32 : ℕ) : ℝ) * lam ^ (-47 : ℤ) * lam ^ (N + 46)) =
      (lam⁻¹ * (((C.t1.get 0).weight 0 : ℕ) : ℝ) * lam ^ (N : ℤ)) / ((2 ^ 32 : ℕ) : ℝ) := by
    calc _ = ((((C.t1.get 0).weight 0 : ℕ) : ℝ) * (lam ^ (-47 : ℤ) * lam ^ (N + 46))) / ((2 ^ 32 : ℕ) : ℝ) := by ring
      _ = ((((C.t1.get 0).weight 0 : ℕ) : ℝ) * (lam⁻¹ * lam ^ (N : ℤ))) / ((2 ^ 32 : ℕ) : ℝ) := by rw [hpow_eq]
      _ = _ := by ring
  rw [hrew, div_le_iff₀ h2_32_pos]
  linarith

end LegoMu.LB
