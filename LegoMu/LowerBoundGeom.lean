/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic

@[expose] public section

namespace LegoMu.LB

open LegoMu

/-- A 2×4 LEGO brick in a single horizontal layer (`ℤ² × Bool`). -/
@[ext]
structure Brick2D where
  x : ℤ
  y : ℤ
  orient : Bool
  deriving DecidableEq, Repr

namespace Brick2D

def lx (b : Brick2D) : ℤ := if b.orient then 2 else 4
def ly (b : Brick2D) : ℤ := if b.orient then 4 else 2

def toBrick (b : Brick2D) (z : ℤ) : Brick := ⟨b.x, b.y, z, b.orient⟩

def shift (dx dy : ℤ) (b : Brick2D) : Brick2D := ⟨b.x + dx, b.y + dy, b.orient⟩

def ov (a b : Brick2D) : Bool :=
  decide (a.x < b.x + b.lx ∧ b.x < a.x + a.lx ∧ a.y < b.y + b.ly ∧ b.y < a.y + a.ly)

lemma ov_eq_true (a b : Brick2D) :
    a.ov b = true ↔ a.x < b.x + b.lx ∧ b.x < a.x + a.lx ∧ a.y < b.y + b.ly ∧ b.y < a.y + a.ly :=
  decide_eq_true_iff

lemma ov_iff_overlapXY (a b : Brick2D) (z₁ z₂ : ℤ) :
    a.ov b = true ↔ Brick.overlapXY (a.toBrick z₁) (b.toBrick z₂) := by
  rw [ov_eq_true]
  simp only [Brick.overlapXY, toBrick, Brick.lx, Brick.ly, lx, ly]; exact Iff.rfl

lemma ov_symm (a b : Brick2D) : a.ov b = b.ov a := by
  rw [Bool.eq_iff_iff, ov_eq_true, ov_eq_true]
  tauto

lemma ov_shift (dx dy : ℤ) (a b : Brick2D) :
    (a.shift dx dy).ov (b.shift dx dy) = a.ov b := by
  rw [Bool.eq_iff_iff, ov_eq_true, ov_eq_true]
  cases a with | mk ax ay ao => cases b with | mk bx by_ bo =>
  cases ao <;> cases bo <;> simp [shift, lx, ly] <;> constructor <;> intro h <;> omega

lemma ov_shift_right (dx dy : ℤ) (a b : Brick2D) :
    a.ov (b.shift dx dy) = (Brick2D.mk 0 0 a.orient).ov (b.shift (dx - a.x) (dy - a.y)) := by
  rw [Bool.eq_iff_iff, ov_eq_true, ov_eq_true]
  cases a with | mk ax ay ao => cases b with | mk bx by_ bo =>
  cases ao <;> cases bo <;> simp [shift, lx, ly] <;> constructor <;> intro h <;> omega

/-- 90° counterclockwise rotation in ℤ² preserving brick footprints. -/
def rot90 (b : Brick2D) : Brick2D := ⟨-(b.y + b.ly), b.x, !b.orient⟩

/-- Horizontal reflection across x = 0 preserving brick footprints. -/
def reflX (b : Brick2D) : Brick2D := ⟨-(b.x + b.lx), b.y, b.orient⟩

lemma rot90_lx (b : Brick2D) : b.rot90.lx = b.ly := by cases b with | mk x y o => cases o <;> rfl
lemma rot90_ly (b : Brick2D) : b.rot90.ly = b.lx := by cases b with | mk x y o => cases o <;> rfl
lemma reflX_lx (b : Brick2D) : b.reflX.lx = b.lx := by cases b with | mk x y o => cases o <;> rfl
lemma reflX_ly (b : Brick2D) : b.reflX.ly = b.ly := by cases b with | mk x y o => cases o <;> rfl

lemma ov_rot90 (a b : Brick2D) : a.rot90.ov b.rot90 = a.ov b := by
  rw [Bool.eq_iff_iff, ov_eq_true, ov_eq_true]
  cases a with | mk ax ay ao => cases b with | mk bx by_ bo =>
  cases ao <;> cases bo <;> simp [rot90, lx, ly] <;> omega

lemma ov_reflX (a b : Brick2D) : a.reflX.ov b.reflX = a.ov b := by
  rw [Bool.eq_iff_iff, ov_eq_true, ov_eq_true]
  cases a with | mk ax ay ao => cases b with | mk bx by_ bo =>
  cases ao <;> cases bo <;> simp [reflX, lx, ly] <;> omega

lemma rot90_shift (dx dy : ℤ) (b : Brick2D) :
    (b.shift dx dy).rot90 = b.rot90.shift (-dy) dx := by
  cases b with | mk x y o => cases o <;> simp [shift, rot90, ly] <;> omega

lemma reflX_shift (dx dy : ℤ) (b : Brick2D) :
    (b.shift dx dy).reflX = b.reflX.shift (-dx) dy := by
  cases b with | mk x y o => cases o <;> simp [shift, reflX, lx] <;> omega

lemma rot90_pow4 (b : Brick2D) : rot90 (rot90 (rot90 (rot90 b))) = b := by
  cases b with | mk x y o => cases o <;> simp [rot90, ly]

lemma reflX_invol (b : Brick2D) : reflX (reflX b) = b := by
  cases b with | mk x y o => cases o <;> simp [reflX, lx]

lemma rot90_inj : Function.Injective rot90 := by
  intro a b h
  have h4 := congrArg (fun u => rot90 (rot90 (rot90 u))) h
  simpa [rot90_pow4] using h4

lemma reflX_inj : Function.Injective reflX := by
  intro a b h
  have h2 := congrArg reflX h
  simpa [reflX_invol] using h2

/-- Full D₄ action indexed by `g ∈ Fin 8`: `g / 4` toggles `reflX`, `g % 4` rotates `rot90`. -/
def d4 (g : Nat) (b : Brick2D) : Brick2D :=
  let b1 := if (g / 4) % 2 == 1 then b.reflX else b
  rot90^[g % 4] b1

lemma ov_d4 (g : Nat) (a b : Brick2D) : (d4 g a).ov (d4 g b) = a.ov b := by
  unfold d4
  have hrot : ∀ n (u v : Brick2D), (rot90^[n] u).ov (rot90^[n] v) = u.ov v := by
    intro n; induction n with
    | zero => intro u v; rfl
    | succ k ih => intro u v; simp only [Function.iterate_succ_apply', ov_rot90, ih]
  rw [hrot]
  split_ifs
  · exact ov_reflX a b
  · rfl

lemma d4_shift (g : Nat) (dx dy : ℤ) :
    ∃ dx' dy' : ℤ, ∀ c : Brick2D, d4 g (c.shift dx dy) = (d4 g c).shift dx' dy' := by
  have hrot_sh : ∀ n (sx sy : ℤ), ∃ sx' sy' : ℤ, ∀ c : Brick2D,
      rot90^[n] (c.shift sx sy) = (rot90^[n] c).shift sx' sy' := by
    intro n; induction n with
    | zero => intro sx sy; exact ⟨sx, sy, fun _ => rfl⟩
    | succ k ih =>
      intro sx sy
      obtain ⟨ax, ay, hih⟩ := ih sx sy
      refine ⟨-ay, ax, fun c => ?_⟩
      simp only [Function.iterate_succ_apply', hih, rot90_shift]
  by_cases h : (g / 4) % 2 == 1
  · obtain ⟨sx', sy', hs⟩ := hrot_sh (g % 4) (-dx) dy
    refine ⟨sx', sy', fun c => ?_⟩
    simp only [d4, h, ↓reduceIte, reflX_shift, hs]
  · obtain ⟨sx', sy', hs⟩ := hrot_sh (g % 4) dx dy
    refine ⟨sx', sy', fun c => ?_⟩
    simp only [d4, h, Bool.false_eq_true, ↓reduceIte, hs]

lemma d4_inj (g : Nat) : Function.Injective (d4 g) := by
  unfold d4
  have hrot : ∀ n, Function.Injective (rot90^[n]) := by
    intro n; induction n with
    | zero => exact Function.injective_id
    | succ k ih => exact fun a b h => ih (rot90_inj (by simpa [Function.iterate_succ_apply'] using h))
  intro a b h
  have h1 := hrot (g % 4) h
  split_ifs at h1
  · exact reflX_inj h1
  · exact h1

/-- Strict lexicographic order on `Brick2D` (`x`, then `y`, then `orient`). -/
def lexLt (a b : Brick2D) : Bool :=
  decide (a.x < b.x ∨ (a.x = b.x ∧ (a.y < b.y ∨ (a.y = b.y ∧ a.orient = false ∧ b.orient = true))))

lemma lexLt_irrefl (a : Brick2D) : a.lexLt a = false := by
  simp [lexLt]

lemma lexLt_trans {a b c : Brick2D} (h1 : a.lexLt b = true) (h2 : b.lexLt c = true) :
    a.lexLt c = true := by
  simp only [lexLt, decide_eq_true_eq] at h1 h2 ⊢
  cases ha : a.orient <;> cases hb : b.orient <;> cases hc : c.orient <;>
    simp [ha, hb, hc] at h1 h2 ⊢ <;> omega

lemma lexLt_trichotomy (a b : Brick2D) : a.lexLt b = true ∨ a = b ∨ b.lexLt a = true := by
  simp only [lexLt, decide_eq_true_eq]
  rcases lt_trichotomy a.x b.x with hx | hx | hx
  · exact Or.inl (Or.inl hx)
  · rcases lt_trichotomy a.y b.y with hy | hy | hy
    · exact Or.inl (Or.inr ⟨hx, Or.inl hy⟩)
    · cases ha : a.orient <;> cases hb : b.orient
      · exact Or.inr (Or.inl (by ext <;> simp [hx, hy, ha, hb]))
      · exact Or.inl (Or.inr ⟨hx, Or.inr ⟨hy, rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hx.symm, Or.inr ⟨hy.symm, rfl, rfl⟩⟩))
      · exact Or.inr (Or.inl (by ext <;> simp [hx, hy, ha, hb]))
    · exact Or.inr (Or.inr (Or.inr ⟨hx.symm, Or.inl hy⟩))
  · exact Or.inr (Or.inr (Or.inl hx))

end Brick2D

/-- Strictly increasing list under `Brick2D.lexLt`. -/
def strictlySorted : List Brick2D → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a.lexLt b && strictlySorted (b :: rest)

lemma strictlySorted_pairwise {L : List Brick2D} (h : strictlySorted L = true) :
    L.Pairwise (fun a b => a.lexLt b = true) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      simp only [strictlySorted, Bool.and_eq_true] at h
      have hp := ih h.2
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨?_, List.pairwise_cons.mpr hp⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact h.1
      · exact Brick2D.lexLt_trans h.1 (hp.1 c hcr)

lemma strictlySorted_nodup {L : List Brick2D} (h : strictlySorted L = true) : L.Nodup := by
  exact (strictlySorted_pairwise h).imp (fun {a b} hab hEq => by
    subst hEq; simp [Brick2D.lexLt_irrefl] at hab)

/-- Two strictly sorted `List Brick2D`s with equal `toFinset` are identical! -/
lemma eq_of_strictlySorted_toFinset_eq {L₁ L₂ : List Brick2D}
    (h₁ : strictlySorted L₁ = true) (h₂ : strictlySorted L₂ = true)
    (heq : L₁.toFinset = L₂.toFinset) : L₁ = L₂ := by
  have hp₁ := strictlySorted_pairwise h₁
  have hp₂ := strictlySorted_pairwise h₂
  clear h₁ h₂
  revert heq hp₁ hp₂
  induction L₁ generalizing L₂ with
  | nil =>
    intro heq hp₁ hp₂
    cases L₂ with
    | nil => rfl
    | cons b t =>
      have : b ∈ (b :: t).toFinset := by simp
      rw [← heq] at this; simp at this
  | cons a t₁ ih =>
    intro heq hp₁ hp₂
    cases L₂ with
    | nil =>
      have : a ∈ (a :: t₁).toFinset := by simp
      rw [heq] at this; simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := by
        have ha_in : a ∈ b :: t₂ := by
          have : a ∈ (a :: t₁).toFinset := by simp
          rw [heq, List.mem_toFinset] at this; exact this
        have hb_in : b ∈ a :: t₁ := by
          have : b ∈ (b :: t₂).toFinset := by simp
          rw [← heq, List.mem_toFinset] at this; exact this
        rcases List.mem_cons.mp ha_in with rfl | hat₂
        · rfl
        · rcases List.mem_cons.mp hb_in with hba | hbt₁
          · exact hba.symm
          · exfalso
            have h1 := hp₁.1 b hbt₁
            have h2 := hp₂.1 a hat₂
            have h3 := Brick2D.lexLt_trans h1 h2
            simp [Brick2D.lexLt_irrefl] at h3
      subst hab
      congr 1
      refine ih ?_ hp₁.2 hp₂.2
      ext c
      simp only [List.mem_toFinset]
      constructor
      · intro hc
        have hne : c ≠ a := fun hEq => by
          subst hEq; have := hp₁.1 c hc; simp [Brick2D.lexLt_irrefl] at this
        have : c ∈ a :: t₂ := by
          have : c ∈ (a :: t₁).toFinset := by simp [hc]
          rw [heq, List.mem_toFinset] at this; exact this
        exact (List.mem_cons.mp this).resolve_left hne
      · intro hc
        have hne : c ≠ a := fun hEq => by
          subst hEq; have := hp₂.1 c hc; simp [Brick2D.lexLt_irrefl] at this
        have : c ∈ a :: t₁ := by
          have : c ∈ (a :: t₂).toFinset := by simp [hc]
          rw [← heq, List.mem_toFinset] at this; exact this
        exact (List.mem_cons.mp this).resolve_left hne

/-- Pairwise XY-disjointness of a list of 2D bricks. -/
def pairwiseDisj2D : List Brick2D → Bool
  | [] => true
  | a :: t => t.all (fun b => !a.ov b) && pairwiseDisj2D t

lemma pairwiseDisj2D_spec {L : List Brick2D} (h : pairwiseDisj2D L = true) :
    L.Pairwise (fun a b => a.ov b = false) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [pairwiseDisj2D, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

/-- Valid normalized raw layer shape within bounding box `[0, W)²` (`min x = 0, min y = 0`). -/
def validRawShape (W : ℕ) (L : List Brick2D) : Bool :=
  decide (1 ≤ L.length ∧ L.length ≤ 3) &&
  strictlySorted L &&
  pairwiseDisj2D L &&
  L.all (fun b => decide (0 ≤ b.x ∧ b.x + b.lx ≤ W ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ W)) &&
  L.any (fun b => b.x == 0) &&
  L.any (fun b => b.y == 0)

/-- Place a 2D shape `L` at horizontal offset `(dx, dy)` and vertical height `z`. -/
def placeLayer (dx dy z : ℤ) (L : List Brick2D) : Finset Brick :=
  (L.map fun b => (b.shift dx dy).toBrick z).toFinset

lemma mem_placeLayer {dx dy z : ℤ} {L : List Brick2D} {u : Brick} :
    u ∈ placeLayer dx dy z L ↔ ∃ b ∈ L, (b.shift dx dy).toBrick z = u := by
  simp [placeLayer]

lemma placeLayer_card {W : ℕ} {L : List Brick2D} (h : validRawShape W L = true) (dx dy z : ℤ) :
    (placeLayer dx dy z L).card = L.length := by
  simp only [validRawShape, Bool.and_eq_true] at h
  have hnd : L.Nodup := strictlySorted_nodup h.1.1.1.1.2
  have hinj : Function.Injective (fun b : Brick2D => (b.shift dx dy).toBrick z) := by
    intro a b hab
    simp only [Brick2D.shift, Brick2D.toBrick, Brick.mk.injEq] at hab
    ext
    · omega
    · omega
    · exact hab.2.2.2
  unfold placeLayer
  rw [List.toFinset_card_of_nodup (hnd.map hinj), List.length_map]

lemma placeLayer_disjoint3D {W : ℕ} {L : List Brick2D} (h : validRawShape W L = true) (dx dy z : ℤ) :
    ∀ a ∈ placeLayer dx dy z L, ∀ b ∈ placeLayer dx dy z L, a ≠ b → Brick.disjoint3D a b := by
  simp only [validRawShape, Bool.and_eq_true] at h
  have hpw := pairwiseDisj2D_spec h.1.1.1.2
  intro u hu v hv huv
  obtain ⟨a, ha, rfl⟩ := mem_placeLayer.mp hu
  obtain ⟨b, hb, rfl⟩ := mem_placeLayer.mp hv
  have hab : a ≠ b := fun hEq => huv (by subst hEq; rfl)
  have hov : a.ov b = false := by
    have hsym : ∀ {l : List Brick2D}, l.Pairwise (fun x y => x.ov y = false) →
        ∀ x ∈ l, ∀ y ∈ l, x ≠ y → x.ov y = false := by
      intro l hl
      induction hl with
      | nil => intro _ hx; simp at hx
      | cons h1 _ ih =>
        intro x hx y hy hxy
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact h1 y hy'
        · rw [Brick2D.ov_symm]; exact h1 x hx'
        · exact ih x hx' y hy' hxy
    exact hsym hpw a ha b hb hab
  right
  rw [← Brick2D.ov_iff_overlapXY, Brick2D.ov_shift]
  simp [hov]

/-- Key injectivity theorem: placing normalized shapes at `(dx, dy)` recovers `(dx, dy, L)` uniquely! -/
lemma placeLayer_injective {W₁ W₂ : ℕ} {L₁ L₂ : List Brick2D}
    (h₁ : validRawShape W₁ L₁ = true) (h₂ : validRawShape W₂ L₂ = true)
    {dx₁ dy₁ dx₂ dy₂ z : ℤ}
    (heq : placeLayer dx₁ dy₁ z L₁ = placeLayer dx₂ dy₂ z L₂) :
    dx₁ = dx₂ ∧ dy₁ = dy₂ ∧ L₁ = L₂ := by
  have h1' := h₁; have h2' := h₂
  simp only [validRawShape, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h1' h2'
  obtain ⟨a1, ha1, ha1x⟩ := h1'.1.2
  obtain ⟨b1, hb1, hb1y⟩ := h1'.2
  obtain ⟨a2, ha2, ha2x⟩ := h2'.1.2
  obtain ⟨b2, hb2, hb2y⟩ := h2'.2
  have hdx12 : dx₂ ≤ dx₁ := by
    have hmem : (a1.shift dx₁ dy₁).toBrick z ∈ placeLayer dx₂ dy₂ z L₂ := by
      rw [← heq]; exact mem_placeLayer.mpr ⟨a1, ha1, rfl⟩
    obtain ⟨c, hc, hceq⟩ := mem_placeLayer.mp hmem
    have hcx := (h2'.1.1.2 c hc).1
    simp only [Brick2D.shift, Brick2D.toBrick, Brick.mk.injEq] at hceq
    omega
  have hdx21 : dx₁ ≤ dx₂ := by
    have hmem : (a2.shift dx₂ dy₂).toBrick z ∈ placeLayer dx₁ dy₁ z L₁ := by
      rw [heq]; exact mem_placeLayer.mpr ⟨a2, ha2, rfl⟩
    obtain ⟨c, hc, hceq⟩ := mem_placeLayer.mp hmem
    have hcx := (h1'.1.1.2 c hc).1
    simp only [Brick2D.shift, Brick2D.toBrick, Brick.mk.injEq] at hceq
    omega
  have hdx : dx₁ = dx₂ := by omega
  have hdy12 : dy₂ ≤ dy₁ := by
    have hmem : (b1.shift dx₁ dy₁).toBrick z ∈ placeLayer dx₂ dy₂ z L₂ := by
      rw [← heq]; exact mem_placeLayer.mpr ⟨b1, hb1, rfl⟩
    obtain ⟨c, hc, hceq⟩ := mem_placeLayer.mp hmem
    have hcy := (h2'.1.1.2 c hc).2.2.1
    simp only [Brick2D.shift, Brick2D.toBrick, Brick.mk.injEq] at hceq
    omega
  have hdy21 : dy₁ ≤ dy₂ := by
    have hmem : (b2.shift dx₂ dy₂).toBrick z ∈ placeLayer dx₁ dy₁ z L₁ := by
      rw [heq]; exact mem_placeLayer.mpr ⟨b2, hb2, rfl⟩
    obtain ⟨c, hc, hceq⟩ := mem_placeLayer.mp hmem
    have hcy := (h1'.1.1.2 c hc).2.2.1
    simp only [Brick2D.shift, Brick2D.toBrick, Brick.mk.injEq] at hceq
    omega
  have hdy : dy₁ = dy₂ := by omega
  subst hdx; subst hdy
  refine ⟨rfl, rfl, eq_of_strictlySorted_toFinset_eq h1'.1.1.1.1.2 h2'.1.1.1.1.2 ?_⟩
  ext c
  simp only [List.mem_toFinset]
  constructor
  · intro hc
    have hmem : (c.shift dx₁ dy₁).toBrick z ∈ placeLayer dx₁ dy₁ z L₂ := by
      rw [← heq]; exact mem_placeLayer.mpr ⟨c, hc, rfl⟩
    obtain ⟨d, hd, hdeq⟩ := mem_placeLayer.mp hmem
    simp only [Brick2D.shift, Brick2D.toBrick, Brick.mk.injEq] at hdeq
    have : d = c := by ext; omega; omega; exact hdeq.2.2.2
    exact this ▸ hd
  · intro hc
    have hmem : (c.shift dx₁ dy₁).toBrick z ∈ placeLayer dx₁ dy₁ z L₁ := by
      rw [heq]; exact mem_placeLayer.mpr ⟨c, hc, rfl⟩
    obtain ⟨d, hd, hdeq⟩ := mem_placeLayer.mp hmem
    simp only [Brick2D.shift, Brick2D.toBrick, Brick.mk.injEq] at hdeq
    have : d = c := by ext; omega; omega; exact hdeq.2.2.2
    exact this ▸ hd

/-! ### Partitions & Connectivity Transition for `k ∈ {1, 2, 3}` -/

/-- Number of set partitions of `{0, ..., k - 1}` for `k ∈ {1, 2, 3}`. -/
def numParts (k : ℕ) : ℕ :=
  if k == 1 then 1 else if k == 2 then 2 else 5

/-- Number of blocks in partition `pi` of `k` elements (`k ∈ {1, 2, 3}`). -/
def numBlocks (k pi : ℕ) : ℕ :=
  if k == 1 then 1
  else if k == 2 then (if pi == 0 then 1 else 2)
  else (if pi == 0 then 1 else if pi ≤ 3 then 2 else 3)

/-- Block index `∈ {0, 1, 2}` of brick `i` under partition `pi` of `k` bricks.
Matches `parts_of(k)` in `gen_lb_eig.cpp`:
- `k=1`: `0 -> [0]`
- `k=2`: `0 -> [0,0]`, `1 -> [0,1]`
- `k=3`: `0 -> [0,0,0]`, `1 -> [0,0,1]`, `2 -> [0,1,0]`, `3 -> [0,1,1]`, `4 -> [0,1,2]`. -/
def partBlock (k pi i : ℕ) : ℕ :=
  if k == 1 then 0
  else if k == 2 then (if pi == 0 then 0 else i)
  else
    if pi == 0 then 0
    else if pi == 1 then (if i == 2 then 1 else 0)
    else if pi == 2 then (if i == 1 then 1 else 0)
    else if pi == 3 then (if i == 0 then 0 else 1)
    else i

lemma partBlock_lt_numBlocks {k pi i : ℕ} (hk : 1 ≤ k ∧ k ≤ 3) (hpi : pi < numParts k) (hi : i < k) :
    partBlock k pi i < numBlocks k pi := by
  unfold numParts at hpi
  unfold partBlock numBlocks
  rcases hk with ⟨hk1, hk3⟩
  interval_cases k <;> simp_all <;> interval_cases pi <;> interval_cases i <;> decide

/-- Does block `b` of `(Bc, pc)` touch brick `j` of `Bn` shifted by `(ux, uy)`? -/
def hitBlock (Bc : List Brick2D) (pc : ℕ) (Bn : List Brick2D) (ux uy : ℤ) (b j : ℕ) : Bool :=
  (List.range Bc.length).any fun i =>
    (partBlock Bc.length pc i == b) &&
      match Bc[i]?, Bn[j]? with
      | some bc, some bn => bc.ov (bn.shift ux uy)
      | _, _ => false

/-- Valid transition: every block of `(Bc, pc)` touches at least one brick of `Bn` shifted by `(ux, uy)`. -/
def transValid (Bc : List Brick2D) (pc : ℕ) (Bn : List Brick2D) (ux uy : ℤ) : Bool :=
  (List.range (numBlocks Bc.length pc)).all fun b =>
    (List.range Bn.length).any fun j => hitBlock Bc pc Bn ux uy b j

/-- Do bricks `j₁, j₂` of `Bn` share a contacting block of `(Bc, pc)`? -/
def pairHit (Bc : List Brick2D) (pc : ℕ) (Bn : List Brick2D) (ux uy : ℤ) (j₁ j₂ : ℕ) : Bool :=
  (List.range (numBlocks Bc.length pc)).any fun b =>
    hitBlock Bc pc Bn ux uy b j₁ && hitBlock Bc pc Bn ux uy b j₂

/-- Induced partition of `Bn` (`k_n ∈ {1, 2, 3}`) after stacking `Bn` shifted by `(ux, uy)` on `(Bc, pc)`. -/
def transNextPart (Bc : List Brick2D) (pc : ℕ) (Bn : List Brick2D) (ux uy : ℤ) : ℕ :=
  if Bn.length == 1 then 0
  else if Bn.length == 2 then
    if pairHit Bc pc Bn ux uy 0 1 then 0 else 1
  else
    let a01 := pairHit Bc pc Bn ux uy 0 1
    let a02 := pairHit Bc pc Bn ux uy 0 2
    let a12 := pairHit Bc pc Bn ux uy 1 2
    let maj := (a01 && a02) || (a01 && a12) || (a02 && a12)
    if maj then 0
    else if a01 then 1
    else if a02 then 2
    else if a12 then 3
    else 4

lemma transNextPart_lt (Bc : List Brick2D) (pc : ℕ) (Bn : List Brick2D) (ux uy : ℤ)
    (hkn : 1 ≤ Bn.length ∧ Bn.length ≤ 3) :
    transNextPart Bc pc Bn ux uy < numParts Bn.length := by
  unfold transNextPart numParts
  rcases hkn with ⟨h1, h3⟩
  interval_cases Bn.length <;> simp <;> split_ifs <;> omega

/-- Connectivity relation inside a building `B : Finset Brick`. -/
def ConnIn (B : Finset Brick) (u v : Brick) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ Brick.adjacent a b) u v

lemma ConnIn.mono {A B : Finset Brick} (hsub : A ⊆ B) {u v : Brick} (h : ConnIn A u v) :
    ConnIn B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail ⟨hsub hs.1, hsub hs.2.1, hs.2.2⟩

lemma ConnIn.symm {B : Finset Brick} {u v : Brick} (h : ConnIn B u v) : ConnIn B v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨ha, hb, hz, h1, h2, h3, h4⟩
    exact Relation.ReflTransGen.head ⟨hb, ha, hz.symm, h2, h1, h4, h3⟩ ih

lemma ConnIn.single {B : Finset Brick} {u v : Brick} (hu : u ∈ B) (hv : v ∈ B)
    (hadj : Brick.adjacent u v) : ConnIn B u v :=
  Relation.ReflTransGen.single ⟨hu, hv, hadj⟩

/-- Helper: if `pairHit` holds for `j₁, j₂`, then the two bricks in the new layer are connected in `B_new`! -/
lemma pairHit_conn {Bprev : Finset Brick} {Bc Bn : List Brick2D} {pc : ℕ}
    {dx dy ux uy z : ℤ}
    (hprev_sub : placeLayer dx dy z Bc ⊆ Bprev)
    (hI2 : ∀ i₁ i₂ (hi₁ : i₁ < Bc.length) (hi₂ : i₂ < Bc.length),
      partBlock Bc.length pc i₁ = partBlock Bc.length pc i₂ →
      ConnIn Bprev ((Bc[i₁].shift dx dy).toBrick z) ((Bc[i₂].shift dx dy).toBrick z))
    {j₁ j₂ : ℕ} (hj₁ : j₁ < Bn.length) (hj₂ : j₂ < Bn.length)
    (hph : pairHit Bc pc Bn ux uy j₁ j₂ = true) :
    ConnIn (Bprev ∪ placeLayer (dx + ux) (dy + uy) (z + 1) Bn)
      ((Bn[j₁].shift (dx + ux) (dy + uy)).toBrick (z + 1))
      ((Bn[j₂].shift (dx + ux) (dy + uy)).toBrick (z + 1)) := by
  set Bnew := Bprev ∪ placeLayer (dx + ux) (dy + uy) (z + 1) Bn
  simp only [pairHit, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hph
  obtain ⟨b, _, hb1, hb2⟩ := hph
  simp only [hitBlock, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hb1 hb2
  obtain ⟨i₁, hi₁, hpb₁, hov₁⟩ := hb1
  obtain ⟨i₂, hi₂, hpb₂, hov₂⟩ := hb2
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hj₁] at hov₁
  rw [List.getElem?_eq_getElem hi₂, List.getElem?_eq_getElem hj₂] at hov₂
  have hu₁ : (Bc[i₁].shift dx dy).toBrick z ∈ Bnew :=
    Finset.mem_union_left _ (hprev_sub (mem_placeLayer.mpr ⟨Bc[i₁], List.getElem_mem hi₁, rfl⟩))
  have hu₂ : (Bc[i₂].shift dx dy).toBrick z ∈ Bnew :=
    Finset.mem_union_left _ (hprev_sub (mem_placeLayer.mpr ⟨Bc[i₂], List.getElem_mem hi₂, rfl⟩))
  have hv₁ : (Bn[j₁].shift (dx + ux) (dy + uy)).toBrick (z + 1) ∈ Bnew :=
    Finset.mem_union_right _ (mem_placeLayer.mpr ⟨Bn[j₁], List.getElem_mem hj₁, rfl⟩)
  have hv₂ : (Bn[j₂].shift (dx + ux) (dy + uy)).toBrick (z + 1) ∈ Bnew :=
    Finset.mem_union_right _ (mem_placeLayer.mpr ⟨Bn[j₂], List.getElem_mem hj₂, rfl⟩)
  have hadj₁ : Brick.adjacent ((Bn[j₁].shift (dx + ux) (dy + uy)).toBrick (z + 1))
      ((Bc[i₁].shift dx dy).toBrick z) := by
    refine ⟨Or.inr rfl, ?_⟩
    rw [← Brick2D.ov_iff_overlapXY, Brick2D.ov_symm]
    have hsh : Bn[j₁].shift (dx + ux) (dy + uy) = (Bn[j₁].shift ux uy).shift dx dy := by
      ext <;> simp [Brick2D.shift] <;> ring
    rw [hsh, Brick2D.ov_shift]; exact hov₁
  have hadj₂ : Brick.adjacent ((Bc[i₂].shift dx dy).toBrick z)
      ((Bn[j₂].shift (dx + ux) (dy + uy)).toBrick (z + 1)) := by
    refine ⟨Or.inl rfl, ?_⟩
    rw [← Brick2D.ov_iff_overlapXY]
    have hsh : Bn[j₂].shift (dx + ux) (dy + uy) = (Bn[j₂].shift ux uy).shift dx dy := by
      ext <;> simp [Brick2D.shift] <;> ring
    rw [hsh, Brick2D.ov_shift]; exact hov₂
  have hmid : ConnIn Bnew ((Bc[i₁].shift dx dy).toBrick z) ((Bc[i₂].shift dx dy).toBrick z) :=
    ConnIn.mono Finset.subset_union_left (hI2 i₁ i₂ hi₁ hi₂ (by omega))
  exact (ConnIn.single hv₁ hu₁ hadj₁).trans (hmid.trans (ConnIn.single hu₂ hv₂ hadj₂))

/-- Master inductive connectivity step: preserves BOTH reachability-to-top (I1) and partition soundness (I2)! -/
lemma step_connectivity_sound {Bprev : Finset Brick} {Bc Bn : List Brick2D} {pc : ℕ}
    {dx dy ux uy z : ℤ}
    (hkc : 1 ≤ Bc.length ∧ Bc.length ≤ 3) (hkn : 1 ≤ Bn.length ∧ Bn.length ≤ 3)
    (hpc : pc < numParts Bc.length)
    (hprev_sub : placeLayer dx dy z Bc ⊆ Bprev)
    (hI1 : ∀ u ∈ Bprev, ∃ v ∈ placeLayer dx dy z Bc, ConnIn Bprev u v)
    (hI2 : ∀ i₁ i₂ (hi₁ : i₁ < Bc.length) (hi₂ : i₂ < Bc.length),
      partBlock Bc.length pc i₁ = partBlock Bc.length pc i₂ →
      ConnIn Bprev ((Bc[i₁].shift dx dy).toBrick z) ((Bc[i₂].shift dx dy).toBrick z))
    (hval : transValid Bc pc Bn ux uy = true) :
    let Bnew := Bprev ∪ placeLayer (dx + ux) (dy + uy) (z + 1) Bn
    (∀ u ∈ Bnew, ∃ v ∈ placeLayer (dx + ux) (dy + uy) (z + 1) Bn, ConnIn Bnew u v) ∧
    (∀ j₁ j₂ (hj₁ : j₁ < Bn.length) (hj₂ : j₂ < Bn.length),
      partBlock Bn.length (transNextPart Bc pc Bn ux uy) j₁ =
        partBlock Bn.length (transNextPart Bc pc Bn ux uy) j₂ →
      ConnIn Bnew ((Bn[j₁].shift (dx + ux) (dy + uy)).toBrick (z + 1))
                  ((Bn[j₂].shift (dx + ux) (dy + uy)).toBrick (z + 1))) := by
  intro Bnew
  constructor
  · intro u hu
    rcases Finset.mem_union.mp hu with hup | hun
    · obtain ⟨v, hv, hconn⟩ := hI1 u hup
      obtain ⟨bc, hbc, rfl⟩ := mem_placeLayer.mp hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbc
      have hb_lt : partBlock Bc.length pc i < numBlocks Bc.length pc :=
        partBlock_lt_numBlocks hkc hpc hi
      simp only [transValid, List.all_eq_true, List.mem_range, List.any_eq_true] at hval
      obtain ⟨j, hj, hhit⟩ := hval (partBlock Bc.length pc i) hb_lt
      simp only [hitBlock, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hhit
      obtain ⟨i', hi', hpb', hov'⟩ := hhit
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj] at hov'
      have hmid : ConnIn Bnew ((Bc[i].shift dx dy).toBrick z) ((Bc[i'].shift dx dy).toBrick z) :=
        ConnIn.mono Finset.subset_union_left (hI2 i i' hi hi' hpb'.symm)
      have hv_new : (Bn[j].shift (dx + ux) (dy + uy)).toBrick (z + 1) ∈
          placeLayer (dx + ux) (dy + uy) (z + 1) Bn :=
        mem_placeLayer.mpr ⟨Bn[j], List.getElem_mem hj, rfl⟩
      have hu' : (Bc[i'].shift dx dy).toBrick z ∈ Bnew :=
        Finset.mem_union_left _ (hprev_sub (mem_placeLayer.mpr ⟨Bc[i'], List.getElem_mem hi', rfl⟩))
      have hadj : Brick.adjacent ((Bc[i'].shift dx dy).toBrick z)
          ((Bn[j].shift (dx + ux) (dy + uy)).toBrick (z + 1)) := by
        refine ⟨Or.inl rfl, ?_⟩
        rw [← Brick2D.ov_iff_overlapXY]
        have hsh : Bn[j].shift (dx + ux) (dy + uy) = (Bn[j].shift ux uy).shift dx dy := by
          ext <;> simp [Brick2D.shift] <;> ring
        rw [hsh, Brick2D.ov_shift]; exact hov'
      exact ⟨_, hv_new, (ConnIn.mono Finset.subset_union_left hconn).trans
        (hmid.trans (ConnIn.single hu' (Finset.mem_union_right _ hv_new) hadj))⟩
    · exact ⟨u, hun, Relation.ReflTransGen.refl⟩
  · intro j₁ j₂ hj₁ hj₂ hpeq
    by_cases hjeq : j₁ = j₂
    · subst hjeq; exact Relation.ReflTransGen.refl
    have hph_conn : ∀ a b (ha : a < Bn.length) (hb : b < Bn.length),
        pairHit Bc pc Bn ux uy a b = true →
        ConnIn Bnew ((Bn[a].shift (dx + ux) (dy + uy)).toBrick (z + 1))
                    ((Bn[b].shift (dx + ux) (dy + uy)).toBrick (z + 1)) :=
      fun a b ha hb h => pairHit_conn hprev_sub hI2 ha hb h
    rcases hkn with ⟨hkn1, hkn3⟩
    have hlen : Bn.length = 1 ∨ Bn.length = 2 ∨ Bn.length = 3 := by omega
    rcases hlen with hL | hL | hL
    · omega
    · -- k_n = 2
      have hcases : (j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0) := by omega
      unfold transNextPart at hpeq
      rw [hL] at hpeq
      by_cases h01 : pairHit Bc pc Bn ux uy 0 1 = true
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hph_conn 0 1 hj₁ hj₂ h01
        · exact (hph_conn 0 1 hj₂ hj₁ h01).symm
      · simp [h01, partBlock] at hpeq
        omega
    · -- k_n = 3
      have h0lt : 0 < Bn.length := by omega
      have h1lt : 1 < Bn.length := by omega
      have h2lt : 2 < Bn.length := by omega
      unfold transNextPart at hpeq
      rw [hL] at hpeq
      simp only [show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hpeq
      cases h01 : pairHit Bc pc Bn ux uy 0 1 <;>
      cases h02 : pairHit Bc pc Bn ux uy 0 2 <;>
      cases h12 : pairHit Bc pc Bn ux uy 1 2 <;>
      simp [h01, h02, h12, partBlock] at hpeq
      -- Now only valid connected pairs survive!
      all_goals
        have c01 : pairHit Bc pc Bn ux uy 0 1 = true →
            ConnIn Bnew ((Bn[0].shift (dx + ux) (dy + uy)).toBrick (z + 1))
                        ((Bn[1].shift (dx + ux) (dy + uy)).toBrick (z + 1)) := hph_conn 0 1 h0lt h1lt
        have c02 : pairHit Bc pc Bn ux uy 0 2 = true →
            ConnIn Bnew ((Bn[0].shift (dx + ux) (dy + uy)).toBrick (z + 1))
                        ((Bn[2].shift (dx + ux) (dy + uy)).toBrick (z + 1)) := hph_conn 0 2 h0lt h2lt
        have c12 : pairHit Bc pc Bn ux uy 1 2 = true →
            ConnIn Bnew ((Bn[1].shift (dx + ux) (dy + uy)).toBrick (z + 1))
                        ((Bn[2].shift (dx + ux) (dy + uy)).toBrick (z + 1)) := hph_conn 1 2 h1lt h2lt
        have hj1_lt : j₁ < 3 := by omega
        have hj2_lt : j₂ < 3 := by omega
        interval_cases j₁ <;> interval_cases j₂
        all_goals first
          | exact (hjeq rfl).elim
          | exact absurd hpeq (by decide)
          | exact c01 h01
          | exact ConnIn.symm (c01 h01)
          | exact c02 h02
          | exact ConnIn.symm (c02 h02)
          | exact c12 h12
          | exact ConnIn.symm (c12 h12)
          | exact (c01 h01).trans (c12 h12)
          | exact ConnIn.symm ((c01 h01).trans (c12 h12))
          | exact (ConnIn.symm (c01 h01)).trans (c02 h02)
          | exact ConnIn.symm ((ConnIn.symm (c01 h01)).trans (c02 h02))
          | exact (c02 h02).trans (ConnIn.symm (c12 h12))
          | exact ConnIn.symm ((c02 h02).trans (ConnIn.symm (c12 h12)))

/-! ### 2-Layer 46-Brick Wall Top-Cap Connector (`18 + 28 = 46` bricks) -/

/-- Bottom cap layer at height `z`: `3 × 6 = 18` horizontal 4×2 bricks tiling `[dx, dx+12) × [dy, dy+12)`. -/
def cap1Brick (dx dy z : ℤ) (p : Fin 3 × Fin 6) : Brick :=
  ⟨dx + 4 * p.1.val, dy + 2 * p.2.val, z, false⟩

/-- Top cap layer at height `z + 1`: `4 × 7 = 28` staggered horizontal 4×2 bricks connecting all of `cap1`. -/
def cap2Brick (dx dy z : ℤ) (p : Fin 4 × Fin 7) : Brick :=
  ⟨dx + 4 * p.1.val - 2, dy + 2 * p.2.val - 1, z + 1, false⟩

def cap1 (dx dy z : ℤ) : Finset Brick := Finset.univ.image (cap1Brick dx dy z)
def cap2 (dx dy z : ℤ) : Finset Brick := Finset.univ.image (cap2Brick dx dy z)
def topCap (dx dy z : ℤ) : Finset Brick := cap1 dx dy z ∪ cap2 dx dy z

lemma cap1Brick_inj (dx dy z : ℤ) : Function.Injective (cap1Brick dx dy z) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [cap1Brick, Brick.mk.injEq] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

lemma cap2Brick_inj (dx dy z : ℤ) : Function.Injective (cap2Brick dx dy z) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [cap2Brick, Brick.mk.injEq] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

lemma topCap_card (dx dy z : ℤ) : (topCap dx dy z).card = 46 := by
  unfold topCap
  have hdisj : Disjoint (cap1 dx dy z) (cap2 dx dy z) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [cap1, cap2, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hu2
    obtain ⟨p, rfl⟩ := hu1; obtain ⟨q, hq⟩ := hu2
    simp only [cap1Brick, cap2Brick, Brick.mk.injEq] at hq
    omega
  rw [Finset.card_union_of_disjoint hdisj, cap1, cap2,
      Finset.card_image_of_injective _ (cap1Brick_inj dx dy z),
      Finset.card_image_of_injective _ (cap2Brick_inj dx dy z)]
  decide

lemma topCap_z_ge (dx dy z : ℤ) : ∀ u ∈ topCap dx dy z, z ≤ u.z := by
  intro u hu
  simp only [topCap, cap1, cap2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;> simp [cap1Brick, cap2Brick]

lemma topCap_disjoint3D (dx dy z : ℤ) :
    ∀ u ∈ topCap dx dy z, ∀ v ∈ topCap dx dy z, u ≠ v → Brick.disjoint3D u v := by
  intro u hu v hv huv
  simp only [topCap, cap1, cap2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
  rcases hu with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases hv with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · right
    have hpq : p ≠ q := fun h => huv (by rw [h])
    simp only [Brick.overlapXY, cap1Brick, Brick.lx, Brick.ly, Bool.false_eq_true, ↓reduceIte]
    have hne : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
      by_contra h; push Not at h; apply hpq; ext <;> omega
    omega
  · left; simp [cap1Brick, cap2Brick]
  · left; simp [cap1Brick, cap2Brick]
  · right
    have hpq : p ≠ q := fun h => huv (by rw [h])
    simp only [Brick.overlapXY, cap2Brick, Brick.lx, Brick.ly, Bool.false_eq_true, ↓reduceIte]
    have hne : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
      by_contra h; push Not at h; apply hpq; ext <;> omega
    omega

/-- Every `cap1` brick `(a, b)` is adjacent to `cap2` bricks `(a, b), (a+1, b), (a, b+1), (a+1, b+1)`. -/
lemma cap1_adj_cap2 (dx dy z : ℤ) (a : Fin 3) (b : Fin 6) (da db : ℕ) (hda : da ≤ 1) (hdb : db ≤ 1) :
    Brick.adjacent (cap1Brick dx dy z (a, b))
      (cap2Brick dx dy z (⟨a.val + da, by omega⟩, ⟨b.val + db, by omega⟩)) := by
  refine ⟨Or.inl rfl, ?_⟩
  simp only [Brick.overlapXY, cap1Brick, cap2Brick, Brick.lx, Brick.ly, Bool.false_eq_true, ↓reduceIte]
  omega

/-- The entire 46-brick `topCap` is connected to its anchor brick `cap1Brick dx dy z (0, 0)`. -/
lemma topCap_conn_to_origin (dx dy z : ℤ) :
    ∀ u ∈ topCap dx dy z, ConnIn (topCap dx dy z) u (cap1Brick dx dy z (0, 0)) := by
  set C := topCap dx dy z
  have h1mem : ∀ p : Fin 3 × Fin 6, cap1Brick dx dy z p ∈ C :=
    fun p => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have h2mem : ∀ q : Fin 4 × Fin 7, cap2Brick dx dy z q ∈ C :=
    fun q => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  have hcap1 : ∀ (a : ℕ) (ha : a < 3) (b : ℕ) (hb : b < 6),
      ConnIn C (cap1Brick dx dy z (⟨a, ha⟩, ⟨b, hb⟩)) (cap1Brick dx dy z (0, 0)) := by
    intro a ha
    induction a with
    | zero =>
      intro b hb
      induction b with
      | zero => exact Relation.ReflTransGen.refl
      | succ b ihb =>
        have hstep1 : ConnIn C (cap1Brick dx dy z (⟨0, ha⟩, ⟨b + 1, hb⟩))
            (cap2Brick dx dy z (⟨0, by omega⟩, ⟨b + 1, by omega⟩)) :=
          ConnIn.single (h1mem _) (h2mem _) (cap1_adj_cap2 dx dy z ⟨0, ha⟩ ⟨b + 1, hb⟩ 0 0 (by omega) (by omega))
        have hstep2 : ConnIn C (cap2Brick dx dy z (⟨0, by omega⟩, ⟨b + 1, by omega⟩))
            (cap1Brick dx dy z (⟨0, ha⟩, ⟨b, by omega⟩)) :=
          (ConnIn.single (h1mem _) (h2mem _) (cap1_adj_cap2 dx dy z ⟨0, ha⟩ ⟨b, by omega⟩ 0 1 (by omega) (by omega))).symm
        exact hstep1.trans (hstep2.trans (ihb (by omega)))
    | succ a iha =>
      intro b hb
      have hstep1 : ConnIn C (cap1Brick dx dy z (⟨a + 1, ha⟩, ⟨b, hb⟩))
          (cap2Brick dx dy z (⟨a + 1, by omega⟩, ⟨b, by omega⟩)) :=
        ConnIn.single (h1mem _) (h2mem _) (cap1_adj_cap2 dx dy z ⟨a + 1, ha⟩ ⟨b, hb⟩ 0 0 (by omega) (by omega))
      have hstep2 : ConnIn C (cap2Brick dx dy z (⟨a + 1, by omega⟩, ⟨b, by omega⟩))
          (cap1Brick dx dy z (⟨a, by omega⟩, ⟨b, hb⟩)) :=
        (ConnIn.single (h1mem _) (h2mem _) (cap1_adj_cap2 dx dy z ⟨a, by omega⟩ ⟨b, hb⟩ 1 0 (by omega) (by omega))).symm
      exact hstep1.trans (hstep2.trans (iha (by omega) b hb))
  intro u hu
  simp only [C, topCap, cap1, cap2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
  · exact hcap1 a.val a.isLt b.val b.isLt
  · let a' : Fin 3 := ⟨if a.val = 3 then 2 else a.val, by split_ifs <;> omega⟩
    let b' : Fin 6 := ⟨if b.val = 6 then 5 else b.val, by split_ifs <;> omega⟩
    let da : ℕ := if a.val = 3 then 1 else 0
    let db : ℕ := if b.val = 6 then 1 else 0
    have hda_eq : a'.val + da = a.val := by dsimp [a', da]; split_ifs <;> omega
    have hdb_eq : b'.val + db = b.val := by dsimp [b', db]; split_ifs <;> omega
    have ha_eq : (⟨a'.val + da, by omega⟩ : Fin 4) = a := Fin.ext hda_eq
    have hb_eq : (⟨b'.val + db, by omega⟩ : Fin 7) = b := Fin.ext hdb_eq
    have hadj := cap1_adj_cap2 dx dy z a' b' da db (by dsimp [da]; split_ifs <;> omega) (by dsimp [db]; split_ifs <;> omega)
    rw [ha_eq, hb_eq] at hadj
    exact (ConnIn.single (h1mem (a', b')) (h2mem (a, b)) hadj).symm.trans (hcap1 a'.val a'.isLt b'.val b'.isLt)

/-- Every brick inside `[dx, dx+12) × [dy, dy+12)` at height `z` touches some brick of `cap1 dx dy (z + 1)`! -/
lemma brick_adj_cap1 {dx dy z : ℤ} {u : Brick}
    (hz : u.z = z) (hx0 : dx ≤ u.x) (hx1 : u.x < dx + 12) (hy0 : dy ≤ u.y) (hy1 : u.y < dy + 12) :
    ∃ v ∈ cap1 dx dy (z + 1), Brick.adjacent u v := by
  let a : ℕ := ((u.x - dx) / 4).toNat
  let b : ℕ := ((u.y - dy) / 2).toNat
  have ha : a < 3 := by dsimp [a]; omega
  have hb : b < 6 := by dsimp [b]; omega
  refine ⟨cap1Brick dx dy (z + 1) (⟨a, ha⟩, ⟨b, hb⟩),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), Or.inl (by simp [cap1Brick, hz]), ?_⟩
  simp only [Brick.overlapXY, cap1Brick, Brick.lx, Brick.ly, Bool.false_eq_true, ↓reduceIte]
  have hlx : 2 ≤ u.lx := by unfold Brick.lx; cases u.orient <;> decide
  have hly : 2 ≤ u.ly := by unfold Brick.ly; cases u.orient <;> decide
  dsimp [a, b]
  have hxa : (4 : ℤ) * ((u.x - dx) / 4) ≤ u.x - dx ∧ u.x - dx < (4 : ℤ) * ((u.x - dx) / 4) + 4 := by omega
  have hyb : (2 : ℤ) * ((u.y - dy) / 2) ≤ u.y - dy ∧ u.y - dy < (2 : ℤ) * ((u.y - dy) / 2) + 2 := by omega
  have ha_cast : (((u.x - dx) / 4).toNat : ℤ) = (u.x - dx) / 4 := Int.toNat_of_nonneg (by omega)
  have hb_cast : (((u.y - dy) / 2).toNat : ℤ) = (u.y - dy) / 2 := Int.toNat_of_nonneg (by omega)
  omega

/-- Attaching `topCap dx dy (H + 1)` to any valid layered building of height `H` yields a `IsRootedBuilding`! -/
lemma attach_topCap_rooted {B : Finset Brick} {Ltop : List Brick2D} {W : ℕ}
    (hW : W ≤ 12) (hLtop : validRawShape W Ltop = true) {dx dy : ℤ} {H : ℕ}
    (hbase : Brick.base ∈ B)
    (hz_bounds : ∀ u ∈ B, 0 ≤ u.z ∧ u.z ≤ (H : ℤ))
    (hz0 : ∀ u ∈ B, u.z = 0 → u = Brick.base)
    (hdisj : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → Brick.disjoint3D u v)
    (htop_sub : placeLayer dx dy (H : ℤ) Ltop ⊆ B)
    (hI1 : ∀ u ∈ B, ∃ v ∈ placeLayer dx dy (H : ℤ) Ltop, ConnIn B u v) :
    IsRootedBuilding (B ∪ topCap dx dy ((H : ℤ) + 1)) ∧
    (B ∪ topCap dx dy ((H : ℤ) + 1)).card = B.card + 46 := by
  set Cap := topCap dx dy ((H : ℤ) + 1)
  set Full := B ∪ Cap
  have hdisj_sets : Disjoint B Cap := by
    rw [Finset.disjoint_left]
    intro u huB huC
    have h1 := (hz_bounds u huB).2
    have h2 := topCap_z_ge dx dy ((H : ℤ) + 1) u huC
    omega
  have hcard : Full.card = B.card + 46 := by
    rw [Finset.card_union_of_disjoint hdisj_sets, topCap_card]
  have hconn_orig : ∀ u ∈ Full, ConnIn Full u (cap1Brick dx dy ((H : ℤ) + 1) (0, 0)) := by
    intro u hu
    rcases Finset.mem_union.mp hu with huB | huC
    · obtain ⟨v, hv, hconn⟩ := hI1 u huB
      obtain ⟨b, hb, rfl⟩ := mem_placeLayer.mp hv
      have hL' := hLtop
      simp only [validRawShape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL'
      have hbb := hL'.1.1.2 b hb
      have hlx : 2 ≤ b.lx := by unfold Brick2D.lx; cases b.orient <;> decide
      have hly : 2 ≤ b.ly := by unfold Brick2D.ly; cases b.orient <;> decide
      obtain ⟨w, hw_cap1, hadj⟩ := brick_adj_cap1 (dx := dx) (dy := dy) (z := (H : ℤ))
        (u := (b.shift dx dy).toBrick (H : ℤ)) rfl
        (by simp [Brick2D.shift, Brick2D.toBrick]; omega)
        (by simp [Brick2D.shift, Brick2D.toBrick]; omega)
        (by simp [Brick2D.shift, Brick2D.toBrick]; omega)
        (by simp [Brick2D.shift, Brick2D.toBrick]; omega)
      have hw_cap : w ∈ Cap := Finset.mem_union_left _ hw_cap1
      have hv_full : (b.shift dx dy).toBrick (H : ℤ) ∈ Full := Finset.mem_union_left _ (htop_sub hv)
      have hw_full : w ∈ Full := Finset.mem_union_right _ hw_cap
      exact (ConnIn.mono Finset.subset_union_left hconn).trans
        ((ConnIn.single hv_full hw_full hadj).trans
          (ConnIn.mono Finset.subset_union_right (topCap_conn_to_origin dx dy ((H : ℤ) + 1) w hw_cap)))
    · exact ConnIn.mono Finset.subset_union_right (topCap_conn_to_origin dx dy ((H : ℤ) + 1) u huC)
  refine ⟨⟨⟨⟨Brick.base, Finset.mem_union_left _ hbase⟩, ?_, ?_⟩, Finset.mem_union_left _ hbase, ?_, ?_⟩, hcard⟩
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huB | huC <;> rcases Finset.mem_union.mp hv with hvB | hvC
    · exact hdisj u huB v hvB huv
    · left; have := (hz_bounds u huB).2; have := topCap_z_ge dx dy ((H : ℤ) + 1) v hvC; omega
    · left; have := (hz_bounds v hvB).2; have := topCap_z_ge dx dy ((H : ℤ) + 1) u huC; omega
    · exact topCap_disjoint3D dx dy ((H : ℤ) + 1) u huC v hvC huv
  · intro u hu v hv
    exact (hconn_orig u hu).trans (hconn_orig v hv).symm
  · intro u hu
    rcases Finset.mem_union.mp hu with huB | huC
    · exact (hz_bounds u huB).1
    · have := topCap_z_ge dx dy ((H : ℤ) + 1) u huC; omega
  · intro u hu huz
    rcases Finset.mem_union.mp hu with huB | huC
    · exact hz0 u huB huz
    · have := topCap_z_ge dx dy ((H : ℤ) + 1) u huC; omega

end LegoMu.LB
