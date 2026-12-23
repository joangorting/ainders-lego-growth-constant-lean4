/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.Limits
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact Small-`n` Verification (`OEIS A112389`): `a(1) = 1`, `a(2) = 24`, `a(3) = 1560`, `a(4) = 119580`

We formally verify the first four terms of the canonical 2×4 LEGO brick count `legoCount n`
(`OEIS A112389`, Eilers 2005/2016) directly inside Lean `v4.36.0` (zero `sorry`, zero `native_decide`,
zero `Float`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Burnside's Lemma on `C₄` (`1 ≤ n ≤ 4`):** Every valid `n`-brick building has a unique
   lex-anchored translate in `normFinset n`. We prove that NO valid connected building with
   `1 ≤ n ≤ 4` bricks is invariant under 90° or 270° rotation (`no_fix90`), whence
   `4 * legoCount n = (normFinset n).card + (fix2Finset n).card`.
2. **Weighted-Leaf Extension Identity:** Every valid connected `(n+1)`-brick building `B` has
   at least one non-articulation brick (`nonArtic B ≥ 1`, proven via a max-BFS-distance leaf),
   and for any `K` divisible by `1, ..., n+1` (`K = 2, 6, 12`) and translation-invariant `P`,
   `K * |(normFinset (n+1)).filter P| = ∑ S ∈ normFinset n, extWeight K P S`.
3. **`D₄ × ℤ₂` Orbit Collapse:** Because `rot90^[2]` lies in the center of `D₄ × ℤ₂`,
   `extWeight K P` is `D₄ × ℤ₂`-invariant for both `P = True` and `P = isFix2`. Thus:
   - `n = 1 → 2` uses 2 base bricks (`|T₂| = 92`, `|Fix₂(2)| = 4`, `a(2) = 24`),
   - `n = 2 → 3` uses the **14** canonical `D₄ × ℤ₂` 2-brick shapes (`|T₃| = 6152`, `|Fix₂(3)| = 88`, `a(3) = 1560`),
   - `n = 3 → 4` uses the **453** canonical `D₄ × ℤ₂` 3-brick shapes (`|T₄| = 477950`, `|Fix₂(4)| = 370`, `a(4) = 119580`).
-/

namespace LegoMu.SmallCounts

open LegoMu
open scoped BigOperators

private lemma toFinset_map_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (L : List α) :
    (L.map f).toFinset = L.toFinset.image f := by
  ext y; simp

private lemma erase_image_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s : Finset α) (a : α) :
    (s.image f).erase (f a) = (s.erase a).image f := by
  ext y; simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, x, hx, rfl⟩; exact ⟨x, ⟨fun h => hne (congrArg f h), hx⟩, rfl⟩
  · rintro ⟨x, ⟨hne, hx⟩, rfl⟩; exact ⟨fun h => hne (hf h), x, hx, rfl⟩

/-! ### Part 1: Total Order on `Brick`, Translation Normalization, and `D₄ × ℤ₂` Symmetries -/

/-- Total lexicographic key `(z, x, y, orient)` on `Brick`. -/
def brickKey (b : Brick) : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ Bool :=
  toLex (b.z, toLex (b.x, toLex (b.y, b.orient)))

lemma brickKey_injective : Function.Injective brickKey := by
  intro a b h
  rcases a with ⟨ax, ay, az, ao⟩
  rcases b with ⟨bx, by_, bz, bo⟩
  simp only [brickKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

@[instance_reducible] noncomputable def brickLinearOrder : LinearOrder Brick :=
  LinearOrder.lift' brickKey brickKey_injective

attribute [local instance] brickLinearOrder

/-- Computable strict comparison matching `brickLinearOrder`. -/
def brickLtB (a b : Brick) : Bool :=
  a.z < b.z ||
  (a.z == b.z && (a.x < b.x ||
  (a.x == b.x && (a.y < b.y ||
  (a.y == b.y && (!a.orient && b.orient))))))

lemma brickLtB_eq_true (a b : Brick) : brickLtB a b = true ↔ a < b := by
  show brickLtB a b = true ↔ brickKey a < brickKey b
  unfold brickLtB brickKey
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', Prod.Lex.lt_iff, ofLex_toLex]
  rcases a with ⟨ax, ay, az, ao⟩; rcases b with ⟨bx, by_, bz, bo⟩
  cases ao <;> cases bo <;> simp [Bool.lt_iff]

lemma brick_lt_translate_iff (dx dy dz : ℤ) (a b : Brick) :
    a.translate dx dy dz < b.translate dx dy dz ↔ a < b := by
  rw [← brickLtB_eq_true, ← brickLtB_eq_true]
  unfold brickLtB Brick.translate
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true']
  cases a.orient <;> cases b.orient <;> simp

/-- Translation normalization: shifts `B` so its `brickLinearOrder`-minimum brick sits at `(0, 0, 0)`. -/
noncomputable def transNorm (B : Finset Brick) : Finset Brick :=
  if h : B.Nonempty then
    let m := B.min' h
    B.image (Brick.translate (-m.x) (-m.y) (-m.z))
  else ∅

lemma min'_translate {B : Finset Brick} (hB : B.Nonempty) (dx dy dz : ℤ) :
    (B.image (Brick.translate dx dy dz)).min' (hB.image _) = (B.min' hB).translate dx dy dz := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem B hB))
  · apply Finset.le_min'
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    by_cases hlt : b = B.min' hB
    · subst hlt; exact le_rfl
    · exact le_of_lt ((brick_lt_translate_iff dx dy dz _ _).mpr
        (lt_of_le_of_ne (Finset.min'_le B b hb) (Ne.symm hlt)))

lemma transNorm_translate (dx dy dz : ℤ) (B : Finset Brick) :
    transNorm (B.image (Brick.translate dx dy dz)) = transNorm B := by
  by_cases hB : B.Nonempty
  · have hBi : (B.image (Brick.translate dx dy dz)).Nonempty := hB.image _
    simp only [transNorm, hB, hBi, ↓reduceDIte, min'_translate hB dx dy dz, Finset.image_image]
    apply Finset.image_congr
    intro b _
    simp only [Function.comp_apply, Brick.translate]
    ext <;> simp
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe; simp [transNorm]

lemma transNorm_card (B : Finset Brick) : (transNorm B).card = B.card := by
  by_cases hB : B.Nonempty
  · simp only [transNorm, hB, ↓reduceDIte]
    exact Finset.card_image_of_injective B (Brick.translate_injective _ _ _)
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe; simp [transNorm]

lemma transNorm_idemp (B : Finset Brick) : transNorm (transNorm B) = transNorm B := by
  by_cases hB : B.Nonempty
  · conv_lhs => arg 1; unfold transNorm
    simp only [hB, ↓reduceDIte, transNorm_translate]
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe; simp [transNorm]

lemma validBuilding_translate (dx dy dz : ℤ) {B : Finset Brick} (hB : ValidBuilding B) :
    ValidBuilding (B.image (Brick.translate dx dy dz)) :=
  ValidBuilding.of_equiv hB ⟨0, dx, dy, dz, by simp⟩

lemma validBuilding_rot90_iter (k : ℕ) {B : Finset Brick} (hB : ValidBuilding B) :
    ValidBuilding (B.image (Brick.rot90^[k])) := by
  have hk : B.image (Brick.rot90^[k]) = B.image (fun b => Brick.translate 0 0 0 (Brick.rot90^[k % 4] b)) := by
    apply Finset.image_congr; intro b _; simp [Brick.translate_zero, Brick.rot90_iter_mod4]
  rw [hk]
  exact ValidBuilding.of_equiv hB ⟨⟨k % 4, Nat.mod_lt k (by omega)⟩, 0, 0, 0, rfl⟩

lemma transNorm_valid {B : Finset Brick} (hB : ValidBuilding B) : ValidBuilding (transNorm B) := by
  unfold transNorm; simp only [hB.1, ↓reduceDIte]
  exact validBuilding_translate _ _ _ hB

lemma eq_translate_of_transNorm_eq {A B : Finset Brick} (hA : A.Nonempty) (hB : B.Nonempty)
    (heq : transNorm A = transNorm B) :
    ∃ dx dy dz : ℤ, B = A.image (Brick.translate dx dy dz) := by
  simp only [transNorm, hA, hB, ↓reduceDIte] at heq
  set mA := A.min' hA
  set mB := B.min' hB
  refine ⟨mB.x - mA.x, mB.y - mA.y, mB.z - mA.z, ?_⟩
  have h := congrArg (Finset.image (Brick.translate mB.x mB.y mB.z)) heq
  simp only [Finset.image_image] at h
  have hR : B.image (Brick.translate mB.x mB.y mB.z ∘ Brick.translate (-mB.x) (-mB.y) (-mB.z)) = B := by
    conv_rhs => rw [← Finset.image_id (s := B)]
    apply Finset.image_congr; intro b _
    simp only [Function.comp_apply, id_eq, Brick.translate]; ext <;> simp
  rw [hR] at h
  rw [← h]
  apply Finset.image_congr; intro b _
  simp only [Function.comp_apply, Brick.translate]; ext <;> simp <;> ring

/-- 3D reflection across the X-axis and vertical flip across Z = 0, generating `D₄ × ℤ₂`. -/
def reflX (b : Brick) : Brick := ⟨-(b.x + b.lx), b.y, b.z, b.orient⟩
def flipZ (b : Brick) : Brick := ⟨b.x, b.y, -b.z, b.orient⟩

def d4z2 (g : Fin 16) (b : Brick) : Brick :=
  let b1 := if g.val ≥ 8 then flipZ b else b
  let b2 := if (g.val / 4) % 2 == 1 then reflX b1 else b1
  Brick.rot90^[g.val % 4] b2

lemma reflX_invol (b : Brick) : reflX (reflX b) = b := by
  rcases b with ⟨x, y, z, o⟩; cases o <;> simp [reflX, Brick.lx]

lemma flipZ_invol (b : Brick) : flipZ (flipZ b) = b := by
  rcases b with ⟨x, y, z, o⟩; simp [flipZ]

lemma overlapXY_reflX (a b : Brick) :
    Brick.overlapXY (reflX a) (reflX b) ↔ Brick.overlapXY a b := by
  rcases a with ⟨ax, ay, az, ao⟩; rcases b with ⟨bx, by_, bz, bo⟩
  cases ao <;> cases bo <;> simp [reflX, Brick.overlapXY, Brick.lx, Brick.ly] <;> omega

lemma overlapXY_flipZ (a b : Brick) :
    Brick.overlapXY (flipZ a) (flipZ b) ↔ Brick.overlapXY a b := Iff.rfl

lemma adjacent_reflX (a b : Brick) :
    Brick.adjacent (reflX a) (reflX b) ↔ Brick.adjacent a b := by
  unfold Brick.adjacent; rw [overlapXY_reflX]; rfl

lemma adjacent_flipZ (a b : Brick) :
    Brick.adjacent (flipZ a) (flipZ b) ↔ Brick.adjacent a b := by
  unfold Brick.adjacent; rw [overlapXY_flipZ]; simp only [flipZ]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma disjoint3D_reflX (a b : Brick) :
    Brick.disjoint3D (reflX a) (reflX b) ↔ Brick.disjoint3D a b := by
  unfold Brick.disjoint3D; rw [overlapXY_reflX]; rfl

lemma disjoint3D_flipZ (a b : Brick) :
    Brick.disjoint3D (flipZ a) (flipZ b) ↔ Brick.disjoint3D a b := by
  unfold Brick.disjoint3D; rw [overlapXY_flipZ]; simp only [flipZ]
  constructor <;> rintro (h | h) <;> [exact Or.inl (by omega); exact Or.inr h; exact Or.inl (by omega); exact Or.inr h]

lemma d4z2_overlapXY (g : Fin 16) (a b : Brick) :
    Brick.overlapXY (d4z2 g a) (d4z2 g b) ↔ Brick.overlapXY a b := by
  unfold d4z2
  have hrot : ∀ k u v, Brick.overlapXY (Brick.rot90^[k] u) (Brick.rot90^[k] v) ↔ Brick.overlapXY u v := by
    intro k; induction k with
    | zero => intro u v; rfl
    | succ m ih => intro u v; simp only [Function.iterate_succ_apply', Brick.overlapXY_rot90, ih]
  rw [hrot]
  split_ifs <;> simp [overlapXY_reflX, overlapXY_flipZ]

lemma d4z2_adjacent (g : Fin 16) (a b : Brick) :
    Brick.adjacent (d4z2 g a) (d4z2 g b) ↔ Brick.adjacent a b := by
  unfold d4z2
  have hrot : ∀ k u v, Brick.adjacent (Brick.rot90^[k] u) (Brick.rot90^[k] v) ↔ Brick.adjacent u v := by
    intro k; induction k with
    | zero => intro u v; rfl
    | succ m ih => intro u v; simp only [Function.iterate_succ_apply', Brick.adjacent_rot90, ih]
  rw [hrot]
  split_ifs <;> simp [adjacent_reflX, adjacent_flipZ]

lemma d4z2_disjoint3D (g : Fin 16) (a b : Brick) :
    Brick.disjoint3D (d4z2 g a) (d4z2 g b) ↔ Brick.disjoint3D a b := by
  unfold d4z2
  have hrot : ∀ k u v, Brick.disjoint3D (Brick.rot90^[k] u) (Brick.rot90^[k] v) ↔ Brick.disjoint3D u v := by
    intro k; induction k with
    | zero => intro u v; rfl
    | succ m ih => intro u v; simp only [Function.iterate_succ_apply', Brick.disjoint3D_rot90, ih]
  rw [hrot]
  split_ifs <;> simp [disjoint3D_reflX, disjoint3D_flipZ]

lemma d4z2_injective (g : Fin 16) : Function.Injective (d4z2 g) := by
  unfold d4z2
  have hrot : ∀ k, Function.Injective (Brick.rot90^[k]) := fun k => Brick.rot90_injective.iterate k
  have hrefl : Function.Injective reflX := Function.Involutive.injective reflX_invol
  have hflip : Function.Injective flipZ := Function.Involutive.injective flipZ_invol
  intro a b h
  have h1 := hrot (g.val % 4) h
  split_ifs at h1
  · exact hflip (hrefl h1)
  · exact hrefl h1
  · exact hflip h1
  · exact h1

lemma d4z2_surjective (g : Fin 16) : Function.Surjective (d4z2 g) := by
  have hrot_s : ∀ k, Function.Surjective (Brick.rot90^[k]) := by
    intro k b
    refine ⟨Brick.rot90^[(4 - k % 4) % 4] b, ?_⟩
    rw [← Function.iterate_add_apply]
    have h4 : ∀ m c, Brick.rot90^[4 * m] c = c := by
      intro m; induction m with
      | zero => intro c; rfl
      | succ t ih =>
        intro c
        rw [show 4 * (t + 1) = 4 + 4 * t by ring, Function.iterate_add_apply, ih, Brick.rot90_four]
    have hdiv : (k + (4 - k % 4) % 4) % 4 = 0 := by omega
    have hq := Nat.div_add_mod (k + (4 - k % 4) % 4) 4
    rw [hdiv, add_zero] at hq
    rw [← hq, h4]
  have hrefl_s : Function.Surjective reflX := Function.Involutive.surjective reflX_invol
  have hflip_s : Function.Surjective flipZ := Function.Involutive.surjective flipZ_invol
  intro b
  obtain ⟨u, hu⟩ := hrot_s (g.val % 4) b
  unfold d4z2; dsimp only
  split_ifs
  · obtain ⟨v, hv⟩ := hrefl_s u; obtain ⟨w, hw⟩ := hflip_s v; exact ⟨w, by rw [hw, hv, hu]⟩
  · obtain ⟨v, hv⟩ := hrefl_s u; exact ⟨v, by rw [hv, hu]⟩
  · obtain ⟨w, hw⟩ := hflip_s u; exact ⟨w, by rw [hw, hu]⟩
  · exact ⟨u, hu⟩

lemma d4z2_translate (g : Fin 16) (dx dy dz : ℤ) :
    ∃ dx' dy' dz' : ℤ, ∀ b : Brick,
      d4z2 g (b.translate dx dy dz) = (d4z2 g b).translate dx' dy' dz' := by
  have hrot : ∀ k (sx sy sz : ℤ), ∃ sx' sy' sz', ∀ c : Brick,
      Brick.rot90^[k] (c.translate sx sy sz) = (Brick.rot90^[k] c).translate sx' sy' sz' := by
    intro k; induction k with
    | zero => intro sx sy sz; exact ⟨sx, sy, sz, fun _ => rfl⟩
    | succ m ih =>
      intro sx sy sz
      obtain ⟨ax, ay, az, ha⟩ := ih sx sy sz
      refine ⟨-ay, ax, az, fun c => ?_⟩
      simp only [Function.iterate_succ_apply', ha c, Brick.rot90_translate]
  have hrefl : ∀ sx sy sz, ∃ sx' sy' sz', ∀ c : Brick,
      reflX (c.translate sx sy sz) = (reflX c).translate sx' sy' sz' := fun sx sy sz =>
    ⟨-sx, sy, sz, fun c => by rcases c with ⟨x, y, z, o⟩; cases o <;> simp [reflX, Brick.translate, Brick.lx] <;> ring⟩
  have hflip : ∀ sx sy sz, ∃ sx' sy' sz', ∀ c : Brick,
      flipZ (c.translate sx sy sz) = (flipZ c).translate sx' sy' sz' := fun sx sy sz =>
    ⟨sx, sy, -sz, fun c => by rcases c with ⟨x, y, z, o⟩; simp [flipZ, Brick.translate]; ring⟩
  unfold d4z2; dsimp only
  split_ifs
  · obtain ⟨x1, y1, z1, h1⟩ := hflip dx dy dz
    obtain ⟨x2, y2, z2, h2⟩ := hrefl x1 y1 z1
    obtain ⟨x3, y3, z3, h3⟩ := hrot (g.val % 4) x2 y2 z2
    exact ⟨x3, y3, z3, fun b => by rw [h1, h2, h3]⟩
  · obtain ⟨x2, y2, z2, h2⟩ := hrefl dx dy dz
    obtain ⟨x3, y3, z3, h3⟩ := hrot (g.val % 4) x2 y2 z2
    exact ⟨x3, y3, z3, fun b => by rw [h2, h3]⟩
  · obtain ⟨x1, y1, z1, h1⟩ := hflip dx dy dz
    obtain ⟨x3, y3, z3, h3⟩ := hrot (g.val % 4) x1 y1 z1
    exact ⟨x3, y3, z3, fun b => by rw [h1, h3]⟩
  · exact hrot (g.val % 4) dx dy dz

/-- `rot90^[2]` lies in the center of `D₄ × ℤ₂` — commutes pointwise with EVERY `d4z2 g`! -/
lemma d4z2_comm_rot180 (g : Fin 16) (b : Brick) :
    d4z2 g (Brick.rot90^[2] b) = Brick.rot90^[2] (d4z2 g b) := by
  have hrot2 : ∀ c : Brick, Brick.rot90^[2] c = ⟨-(c.x + c.lx), -(c.y + c.ly), c.z, c.orient⟩ := by
    intro c; rcases c with ⟨x, y, z, o⟩
    cases o <;> simp [Function.iterate_succ_apply', Brick.rot90, Brick.lx, Brick.ly]
  have hr_r : ∀ c : Brick, reflX (Brick.rot90^[2] c) = Brick.rot90^[2] (reflX c) := by
    intro c; rcases c with ⟨x, y, z, o⟩; cases o <;> simp [hrot2, reflX, Brick.lx, Brick.ly]
  have hf_r : ∀ c : Brick, flipZ (Brick.rot90^[2] c) = Brick.rot90^[2] (flipZ c) := by
    intro c; rcases c with ⟨x, y, z, o⟩; cases o <;> simp [hrot2, flipZ, Brick.lx, Brick.ly]
  have hrr : ∀ k c, Brick.rot90^[k] (Brick.rot90^[2] c) = Brick.rot90^[2] (Brick.rot90^[k] c) := by
    intro k c; rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  unfold d4z2; dsimp only
  split_ifs
  · rw [hf_r, hr_r, hrr]
  · rw [hr_r, hrr]
  · rw [hf_r, hrr]
  · rw [hrr]

lemma validBuilding_d4z2 (g : Fin 16) {B : Finset Brick} (hB : ValidBuilding B) :
    ValidBuilding (B.image (d4z2 g)) := by
  refine ⟨hB.1.image _, ?_, ?_⟩
  · intro u hu v hv hne
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hne (congrArg _ h)
    exact (d4z2_disjoint3D g a b).mpr (hB.2.1 a ha b hb hab)
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have hrt := hB.2.2 a ha b hb; clear hb hv
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨Finset.mem_image_of_mem _ hstep.1, Finset.mem_image_of_mem _ hstep.2.1,
         (d4z2_adjacent g _ _).mpr hstep.2.2⟩

/-- Normalized `D₄ × ℤ₂` action on `Finset Brick`. -/
noncomputable def d4z2Norm (g : Fin 16) (B : Finset Brick) : Finset Brick :=
  transNorm (B.image (d4z2 g))

/-- Normalized `C₄` action on `Finset Brick`. -/
noncomputable def actC4 (r : Fin 4) (B : Finset Brick) : Finset Brick :=
  transNorm (B.image (Brick.rot90^[r.val]))

lemma actC4_zero (B : Finset Brick) (hN : transNorm B = B) : actC4 0 B = B := by
  simp [actC4, hN]

lemma actC4_add (r₁ r₂ : Fin 4) (B : Finset Brick) :
    actC4 (r₁ + r₂) B = actC4 r₁ (actC4 r₂ B) := by
  by_cases hB : B.Nonempty
  · unfold actC4
    have hBi : (B.image (Brick.rot90^[r₂.val])).Nonempty := hB.image _
    set m := (B.image (Brick.rot90^[r₂.val])).min' hBi
    have htn2 : transNorm (B.image (Brick.rot90^[r₂.val])) =
        (B.image (Brick.rot90^[r₂.val])).image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
      unfold transNorm; simp only [hBi, ↓reduceDIte, m]
    rw [htn2]
    have hrot_tr : ∀ k (sx sy sz : ℤ), ∃ sx' sy' sz', ∀ c : Brick,
        Brick.rot90^[k] (c.translate sx sy sz) = (Brick.rot90^[k] c).translate sx' sy' sz' := by
      intro k; induction k with
      | zero => intro sx sy sz; exact ⟨sx, sy, sz, fun _ => rfl⟩
      | succ t ih =>
        intro sx sy sz; obtain ⟨ax, ay, az, ha⟩ := ih sx sy sz
        exact ⟨-ay, ax, az, fun c => by simp only [Function.iterate_succ_apply', ha c, Brick.rot90_translate]⟩
    obtain ⟨dx', dy', dz', htr⟩ := hrot_tr r₁.val (-m.x) (-m.y) (-m.z)
    have himg : ((B.image (Brick.rot90^[r₂.val])).image (Brick.translate (-m.x) (-m.y) (-m.z))).image
        (Brick.rot90^[r₁.val]) =
        (B.image (Brick.rot90^[(r₁ + r₂).val])).image (Brick.translate dx' dy' dz') := by
      simp only [Finset.image_image]
      apply Finset.image_congr; intro b _
      simp only [Function.comp_apply, htr, ← Function.iterate_add_apply]
      congr 1
      have h4 : ∀ n c, Brick.rot90^[n % 4] c = Brick.rot90^[n] c := by
        intro n c
        have hmul : ∀ q u, Brick.rot90^[4 * q] u = u := by
          intro q; induction q with
          | zero => intro u; rfl
          | succ t ih => intro u; rw [show 4 * (t + 1) = 4 + 4 * t by ring, Function.iterate_add_apply, ih, Brick.rot90_four]
        conv_rhs => rw [← Nat.div_add_mod n 4, Function.iterate_add_apply, hmul]
      change Brick.rot90^[r₁.val + r₂.val] b = Brick.rot90^[(r₁.val + r₂.val) % 4] b
      exact (h4 (r₁.val + r₂.val) b).symm
    rw [himg, transNorm_translate]
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe; simp [actC4, transNorm]

lemma d4z2Norm_comm_actC4_2 (g : Fin 16) (B : Finset Brick) :
    actC4 2 (d4z2Norm g B) = d4z2Norm g (actC4 2 B) := by
  by_cases hB : B.Nonempty
  · unfold actC4 d4z2Norm
    have hB1 : (B.image (d4z2 g)).Nonempty := hB.image _
    have hB2 : (B.image (Brick.rot90^[2])).Nonempty := hB.image _
    set m1 := (B.image (d4z2 g)).min' hB1
    set m2 := (B.image (Brick.rot90^[2])).min' hB2
    obtain ⟨dx1, dy1, dz1, htr1⟩ := d4z2_translate g (-m2.x) (-m2.y) (-m2.z)
    have hrot2_tr : ∀ c : Brick, Brick.rot90^[2] (c.translate (-m1.x) (-m1.y) (-m1.z)) =
        (Brick.rot90^[2] c).translate m1.x m1.y (-m1.z) := by
      intro c; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Brick.rot90_translate]
      ext <;> simp [Brick.translate]
    have hL : (transNorm (B.image (d4z2 g))).image (Brick.rot90^[2]) =
        (B.image (fun b => Brick.rot90^[2] (d4z2 g b))).image (Brick.translate m1.x m1.y (-m1.z)) := by
      unfold transNorm; simp only [hB1, ↓reduceDIte, Finset.image_image]
      apply Finset.image_congr; intro b _; exact hrot2_tr _
    have hR : (transNorm (B.image (Brick.rot90^[2]))).image (d4z2 g) =
        (B.image (fun b => Brick.rot90^[2] (d4z2 g b))).image (Brick.translate dx1 dy1 dz1) := by
      unfold transNorm; simp only [hB2, ↓reduceDIte, Finset.image_image]
      apply Finset.image_congr; intro b _
      simp only [Function.comp_apply]; rw [htr1, d4z2_comm_rot180]
    change transNorm ((transNorm (B.image (d4z2 g))).image (Brick.rot90^[2])) = transNorm ((transNorm (B.image (Brick.rot90^[2]))).image (d4z2 g))
    rw [hL, hR, transNorm_translate, transNorm_translate]
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe; simp [actC4, d4z2Norm, transNorm]

/-! ### Part 2: Finiteness of `NormSet n` and `C₄` Burnside Lemma for `1 ≤ n ≤ 4` -/

def NormSet (n : ℕ) : Set (Finset Brick) :=
  {B | ValidBuilding B ∧ B.card = n ∧ transNorm B = B}

private lemma normSet_bounded {n : ℕ} {B : Finset Brick} (hB : B ∈ NormSet n) :
    ∀ b ∈ B, |b.x| ≤ 4 * (n : ℤ) ∧ |b.y| ≤ 4 * (n : ℤ) ∧ |b.z| ≤ (n : ℤ) := by
  rcases hB with ⟨hV, hcard, hnorm⟩
  have hne : B.Nonempty := hV.1
  set m := B.min' hne
  have hm_zero : m.x = 0 ∧ m.y = 0 ∧ m.z = 0 := by
    have h1 : transNorm B = B := hnorm
    have hmin : (transNorm B).min' (by rw [h1]; exact hne) = m.translate (-m.x) (-m.y) (-m.z) := by
      unfold transNorm; simp only [hne, ↓reduceDIte]; exact min'_translate hne _ _ _
    have hm_eq : m.translate (-m.x) (-m.y) (-m.z) = m := by
      rw [← hmin]; congr 1
    have hx := congrArg Brick.x hm_eq; have hy := congrArg Brick.y hm_eq; have hz := congrArg Brick.z hm_eq
    simp only [Brick.translate] at hx hy hz; omega
  -- Shortest path from `m` to `b` in `B` has length ≤ `B.card = n`, and each adjacent step moves `(x,y)` by ≤ 4 and `z` by 1!
  have hstep_bound : ∀ u v : Brick, Brick.adjacent u v →
      |v.x - u.x| ≤ 4 ∧ |v.y - u.y| ≤ 4 ∧ |v.z - u.z| ≤ 1 := by
    intro u v hadj
    rcases hadj with ⟨hz, hx1, hx2, hy1, hy2⟩
    have := Brick.lx_pos u; have := Brick.lx_pos v; have := Brick.ly_pos u; have := Brick.ly_pos v
    have hux : u.lx ≤ 4 := by unfold Brick.lx; cases u.orient <;> decide
    have hvx : v.lx ≤ 4 := by unfold Brick.lx; cases v.orient <;> decide
    have huy : u.ly ≤ 4 := by unfold Brick.ly; cases u.orient <;> decide
    have hvy : v.ly ≤ 4 := by unfold Brick.ly; cases v.orient <;> decide
    refine ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  -- Induct on simple path length `k ≤ B.card`:
  have hreach : ∀ b ∈ B, ∃ L : List Brick, L.Nodup ∧ (∀ u ∈ L, u ∈ B) ∧
      L.head? = some m ∧ L.getLast? = some b ∧
      ∀ i (hi : i + 1 < L.length), Brick.adjacent L[i] L[i + 1] := by
    intro b hb
    have hrt := hV.2.2 m (Finset.min'_mem B hne) b hb
    -- First obtain any walk, then shorten to a nodup walk by strong induction on length
    have hwalk : ∃ L : List Brick, (∀ u ∈ L, u ∈ B) ∧ L.head? = some m ∧ L.getLast? = some b ∧
        ∀ i (hi : i + 1 < L.length), Brick.adjacent L[i] L[i + 1] := by
      clear hb
      induction hrt with
      | refl => exact ⟨[m], fun u hu => by simp at hu; subst hu; exact Finset.min'_mem B hne, rfl, rfl, fun i hi => by simp at hi⟩
      | @tail c d _ hcd ih =>
        obtain ⟨L, hLB, hhead, hlast, hadjL⟩ := ih
        refine ⟨L ++ [d], fun u hu => ?_, ?_, by simp, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with h1 | rfl; exact hLB u h1; exact hcd.2.1
        · cases L with
          | nil => simp at hhead
          | cons hd tl => simpa using hhead
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hadjL i hlt
          · have hi_eq : i + 1 = L.length := by omega
            have hLne : L ≠ [] := by intro h; subst h; simp at hhead
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hsub : i + 1 - L.length = 0 := by omega
            simp only [hsub, List.getElem_cons_zero]
            have hli : L[i] = c := by
              have hgl : L.getLast hLne = c := by
                rwa [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hlast
              rw [← hgl, List.getLast_eq_getElem]
              congr 1; omega
            rw [hli]; exact hcd.2.2
    -- Take shortest walk via `Nat.find` -> automatically `Nodup`!
    classical
    let P (k : ℕ) : Prop := ∃ L : List Brick, L.length = k ∧ (∀ u ∈ L, u ∈ B) ∧
      L.head? = some m ∧ L.getLast? = some b ∧ ∀ i (hi : i + 1 < L.length), Brick.adjacent L[i] L[i + 1]
    have hPex : ∃ k, P k := by obtain ⟨L, h1, h2, h3, h4⟩ := hwalk; exact ⟨L.length, L, rfl, h1, h2, h3, h4⟩
    obtain ⟨L, hlen, hLB, hhead, hlast, hadjL⟩ := Nat.find_spec hPex
    refine ⟨L, ?_, hLB, hhead, hlast, hadjL⟩
    rw [List.nodup_iff_injective_getElem]
    have hcut : ∀ (i j : Fin L.length), i.val < j.val → L[i.val] = L[j.val] → False := by
      intro i j hlt hij
      let L' := L.take (i.val + 1) ++ L.drop (j.val + 1)
      have hL'_len : L'.length < Nat.find hPex := by
        dsimp [L']; rw [List.length_append, List.length_take, List.length_drop]; omega
      have hP' : P L'.length := by
        refine ⟨L', rfl, ?_, ?_, ?_, ?_⟩
        · intro u hu
          simp only [L', List.mem_append] at hu
          rcases hu with h1 | h2
          · exact hLB u (List.mem_of_mem_take h1)
          · exact hLB u (List.mem_of_mem_drop h2)
        · dsimp [L']
          have hne1 : L.take (i.val + 1) ≠ [] := by intro h; have := congrArg List.length h; simp at this
          rw [List.head?_append_of_ne_nil _ hne1]
          cases L with
          | nil => simp at hhead
          | cons hd tl => simpa using hhead
        · dsimp [L']
          by_cases hdrop : j.val + 1 < L.length
          · have hne2 : L.drop (j.val + 1) ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
            rw [List.getLast?_append_of_ne_nil _ hne2]
            have hLne : L ≠ [] := by intro h; subst h; simp at hhead
            rw [List.getLast?_eq_some_getLast hne2, List.getLast_eq_getElem]
            have hgl : L.getLast hLne = b := by rwa [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hlast
            rw [← hgl, List.getLast_eq_getElem]; congr 1
            rw [List.getElem_drop]; congr 1; rw [List.length_drop]; omega
          · have hdnil : L.drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdnil, List.append_nil]
            have hne1 : L.take (i.val + 1) ≠ [] := by intro h; have := congrArg List.length h; simp at this
            have hLne : L ≠ [] := by intro h; subst h; simp at hhead
            rw [List.getLast?_eq_some_getLast hne1, List.getLast_eq_getElem]
            have hgl : L.getLast hLne = b := by rwa [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hlast
            rw [← hgl, List.getLast_eq_getElem]; congr 1
            rw [List.getElem_take]
            have h1 : (L.take (i.val + 1)).length - 1 = i.val := by rw [List.length_take]; omega
            have h2 : L.length - 1 = j.val := by omega
            simp only [h1, h2]; exact hij
        · intro t ht
          have hlt1 : (L.take (i.val + 1)).length = i.val + 1 := by rw [List.length_take]; omega
          dsimp [L'] at ht ⊢
          rw [List.length_append, hlt1, List.length_drop] at ht
          by_cases ht1 : t + 1 < i.val + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
                List.getElem_take, List.getElem_take]
            exact hadjL t (by omega)
          · by_cases ht2 : t = i.val
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                  List.getElem_take, List.getElem_drop]
              have hsub : t + 1 - (L.take (i.val + 1)).length = 0 := by omega
              simp only [ht2]
              simpa [hij] using hadjL j.val (by omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                  List.getElem_drop, List.getElem_drop]
              have h1 : j.val + 1 + (t + 1 - (L.take (i.val + 1)).length) =
                        (j.val + 1 + (t - (L.take (i.val + 1)).length)) + 1 := by omega
              simp only [h1]
              exact hadjL _ (by omega)
      exact Nat.find_min hPex hL'_len hP'
    intro i j hij
    dsimp only at hij
    by_contra hne_ij
    rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hgt
    · exact hcut i j hlt hij
    · exact hcut j i hgt hij.symm
  intro b hb
  obtain ⟨L, hnod, hLB, hhead, hlast, hadjL⟩ := hreach b hb
  have hLlen : L.length ≤ n := by
    rw [← hcard, ← List.toFinset_card_of_nodup hnod]
    exact Finset.card_le_card (fun u hu => hLB u (List.mem_toFinset.mp hu))
  have hLne : L ≠ [] := by intro h; subst h; simp at hhead
  have hbound_idx : ∀ k (hk : k < L.length),
      |L[k].x| ≤ 4 * (k : ℤ) ∧ |L[k].y| ≤ 4 * (k : ℤ) ∧ |L[k].z| ≤ (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : L[0] = m := by
        cases L with
        | nil => simp at hk
        | cons hd tl => simpa using hhead
      rw [h0]; simp [hm_zero]
    | succ t ih =>
      intro hk
      have hprev := ih (by omega)
      have hst := hstep_bound L[t] L[t + 1] (hadjL t hk)
      refine ⟨?_, ?_, ?_⟩
      · calc |L[t + 1].x| = |(L[t + 1].x - L[t].x) + L[t].x| := by ring_nf
          _ ≤ |L[t + 1].x - L[t].x| + |L[t].x| := abs_add_le _ _
          _ ≤ 4 + 4 * (t : ℤ) := by linarith [hst.1, hprev.1]
          _ = 4 * ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      · calc |L[t + 1].y| = |(L[t + 1].y - L[t].y) + L[t].y| := by ring_nf
          _ ≤ |L[t + 1].y - L[t].y| + |L[t].y| := abs_add_le _ _
          _ ≤ 4 + 4 * (t : ℤ) := by linarith [hst.2.1, hprev.2.1]
          _ = 4 * ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      · calc |L[t + 1].z| = |(L[t + 1].z - L[t].z) + L[t].z| := by ring_nf
          _ ≤ |L[t + 1].z - L[t].z| + |L[t].z| := abs_add_le _ _
          _ ≤ 1 + (t : ℤ) := by linarith [hst.2.2, hprev.2.2]
          _ = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
  have hgl : L[L.length - 1]'(by cases L with | nil => exact absurd rfl hLne | cons _ _ => simp) = b := by
    have h1 : L.getLast hLne = b := by rwa [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hlast
    rw [← List.getLast_eq_getElem hLne, h1]
  have hres := hbound_idx (L.length - 1) (by cases L with | nil => exact absurd rfl hLne | cons _ _ => simp)
  rw [hgl] at hres
  have hle_z : ((L.length - 1 : ℕ) : ℤ) ≤ (n : ℤ) := by omega
  exact ⟨by linarith [hres.1], by linarith [hres.2.1], by linarith [hres.2.2]⟩

lemma finite_normSet (n : ℕ) : (NormSet n).Finite := by
  let Rxy := Finset.Icc (-(4 * (n : ℤ))) (4 * (n : ℤ))
  let Rz := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let box : Finset Brick :=
    Rxy.biUnion fun x => Rxy.biUnion fun y => Rz.biUnion fun z =>
      ({false, true} : Finset Bool).image fun o => ⟨x, y, z, o⟩
  apply (box.powerset.finite_toSet).subset
  intro B hB
  simp only [Finset.mem_coe, Finset.mem_powerset]
  intro b hb
  have hbd := normSet_bounded hB b hb
  simp only [box, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Rxy, Rz, Finset.mem_Icc]
  refine ⟨b.x, abs_le.mp hbd.1, b.y, abs_le.mp hbd.2.1, b.z, abs_le.mp hbd.2.2, b.orient, ?_, by cases b; rfl⟩
  cases b.orient <;> simp

noncomputable def normFinset (n : ℕ) : Finset (Finset Brick) :=
  (finite_normSet n).toFinset

lemma mem_normFinset {n : ℕ} {B : Finset Brick} :
    B ∈ normFinset n ↔ ValidBuilding B ∧ B.card = n ∧ transNorm B = B := by
  simp [normFinset, NormSet]

lemma actC4_mem_normFinset {n : ℕ} {B : Finset Brick} (r : Fin 4) (hB : B ∈ normFinset n) :
    actC4 r B ∈ normFinset n := by
  rw [mem_normFinset] at hB ⊢
  refine ⟨transNorm_valid (validBuilding_rot90_iter r.val hB.1), ?_, transNorm_idemp _⟩
  unfold actC4; rw [transNorm_card, Finset.card_image_of_injective B (Brick.rot90_injective.iterate r.val), hB.2.1]

lemma d4z2Norm_mem_normFinset {n : ℕ} {B : Finset Brick} (g : Fin 16) (hB : B ∈ normFinset n) :
    d4z2Norm g B ∈ normFinset n := by
  rw [mem_normFinset] at hB ⊢
  refine ⟨transNorm_valid (validBuilding_d4z2 g hB.1), ?_, transNorm_idemp _⟩
  unfold d4z2Norm; rw [transNorm_card, Finset.card_image_of_injective B (d4z2_injective g), hB.2.1]

/-- No valid connected building of size `1 ≤ n ≤ 4` is fixed by 90° or 270° rotation! -/
lemma no_fix90 {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) {B : Finset Brick} (hB : B ∈ normFinset n) :
    actC4 1 B ≠ B ∧ actC4 3 B ≠ B := by
  have hno1 : actC4 1 B ≠ B := by
    intro hfix
    rw [mem_normFinset] at hB
    obtain ⟨hV, hcard, hnorm⟩ := hB
    have hne : B.Nonempty := hV.1
    have hBi : (B.image (Brick.rot90^[1])).Nonempty := hne.image _
    have htrans_eq : transNorm (B.image Brick.rot90) = transNorm B := by
      simpa [actC4, hnorm] using hfix
    obtain ⟨dx, dy, dz, heq⟩ := eq_translate_of_transNorm_eq (hne.image _) hne htrans_eq
    -- Define bijection `f : Brick → Brick` permuting `B`
    let f : Brick → Brick := fun b => (Brick.rot90 b).translate dx dy dz
    have hf_mem : ∀ b ∈ B, f b ∈ B := by
      intro b hb; rw [heq]; simp only [Finset.image_image]
      exact Finset.mem_image_of_mem _ hb
    have hf_inj : Function.Injective f := (Brick.translate_injective dx dy dz).comp Brick.rot90_injective
    -- Since `f` permutes `B` and `B` is finite nonempty, `∑ b ∈ B, (f b).z = ∑ b ∈ B, b.z` ⇒ `dz = 0`!
    have himg_eq : B.image f = B := by
      conv_rhs => rw [heq]
      rw [Finset.image_image]; rfl
    have hdz : dz = 0 := by
      have hsum : ∑ b ∈ B, (f b).z = ∑ b ∈ B, b.z := by
        conv_rhs => rw [← himg_eq]
        rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
      have hsum2 : ∑ b ∈ B, (f b).z = (∑ b ∈ B, b.z) + (B.card : ℤ) * dz := by
        have hstep : ∀ b : Brick, (f b).z = b.z + dz := fun b => by simp [f, Brick.translate, Brick.rot90]
        rw [Finset.sum_congr rfl (fun b _ => hstep b), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard_pos : (0 : ℤ) < (B.card : ℤ) := by omega
      nlinarith
    -- With `dz = 0`, `f` preserves `z`, and `f (f b) ≠ b` for every `b ∈ B` (else `b` and `f b` share center & overlap)!
    have hf_z : ∀ b, (f b).z = b.z := fun b => by simp [f, Brick.translate, Brick.rot90, hdz]
    have hf_ne : ∀ b, f b ≠ b := fun b h => by
      have := congrArg Brick.orient h; simp [f, Brick.translate, Brick.rot90] at this
    have hf2_ne : ∀ b ∈ B, f (f b) ≠ b := by
      intro b hb hf2
      have hfb_mem : f b ∈ B := hf_mem b hb
      have hdisj := hV.2.1 b hb (f b) hfb_mem (Ne.symm (hf_ne b))
      rcases hdisj with hz | hov
      · exact hz (hf_z b).symm
      · apply hov
        rcases b with ⟨x, y, z, o⟩
        cases o <;> simp only [f, Brick.rot90, Brick.translate, Brick.lx, Brick.ly, Brick.mk.injEq,
          Brick.overlapXY, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hf2 ⊢ <;> omega
    have hf4 : ∀ b, f (f (f (f b))) = b := by
      intro b; rcases b with ⟨x, y, z, o⟩
      cases o <;> simp [f, Brick.rot90, Brick.translate, Brick.ly, hdz] <;> omega
    -- Pick any `b₀ ∈ B`: its 4-element orbit `{b₀, f b₀, f² b₀, f³ b₀} ⊆ B` has 4 distinct bricks all at `z = b₀.z`!
    obtain ⟨b₀, hb₀⟩ := hne
    let b1 := f b₀; let b2 := f b1; let b3 := f b2
    have hb1 : b1 ∈ B := hf_mem b₀ hb₀
    have hb2 : b2 ∈ B := hf_mem b1 hb1
    have hb3 : b3 ∈ B := hf_mem b2 hb2
    have h01 : b₀ ≠ b1 := Ne.symm (hf_ne b₀)
    have h02 : b₀ ≠ b2 := Ne.symm (hf2_ne b₀ hb₀)
    have h03 : b₀ ≠ b3 := fun h => hf_ne b₀ (by have h4 := hf4 b₀; dsimp [b3, b2, b1] at h; rw [← h] at h4; exact h4)
    have h12 : b1 ≠ b2 := Ne.symm (hf_ne b1)
    have h13 : b1 ≠ b3 := Ne.symm (hf2_ne b1 hb1)
    have h23 : b2 ≠ b3 := Ne.symm (hf_ne b2)
    let orb : Finset Brick := {b₀, b1, b2, b3}
    have horb_sub : orb ⊆ B := by
      intro u hu; simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have horb_card : orb.card = 4 := by
      simp [orb, h01, h02, h03, h12, h13, h23]
    have hB_eq : orb = B := Finset.eq_of_subset_of_card_le horb_sub (by omega)
    -- Every brick in `B = orb` has `z = b₀.z`, so NO two bricks in `B` are adjacent — contradicting connectedness!
    have hall_z : ∀ u ∈ B, u.z = b₀.z := by
      intro u hu; rw [← hB_eq] at hu
      simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rfl
      · exact hf_z b₀
      · rw [hf_z, hf_z]
      · rw [hf_z, hf_z, hf_z]
    have hpath := hV.2.2 b₀ hb₀ b1 hb1
    have heq01 : ∀ x, Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ Brick.adjacent u v) b₀ x → b₀ = x := by
      intro x hp
      induction hp with
      | refl => rfl
      | @tail c d _ hcd _ =>
        exfalso
        have hcz := hall_z c hcd.1
        have hdz' := hall_z d hcd.2.1
        rcases hcd.2.2.1 with h1 | h1 <;> omega
    exact h01 (heq01 b1 hpath)
  refine ⟨hno1, fun hfix3 => hno1 ?_⟩
  have h1 := congrArg (actC4 1) hfix3
  rw [← actC4_add] at h1
  have h31 : (1 : Fin 4) + 3 = 0 := by decide
  rw [h31, actC4_zero B (mem_normFinset.mp hB).2.2] at h1
  exact h1.symm

/-- Burnside's Lemma on `C₄` for `1 ≤ n ≤ 4`: `4 * legoCount n = |normFinset n| + |fix2Finset n|`. -/
theorem burnside_le4 {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    4 * legoCount n = (normFinset n).card + ((normFinset n).filter (fun B => actC4 2 B = B)).card := by
  classical
  -- Map each `B ∈ normFinset n` to its equivalence class `cls B := {B' | EquivBuilding B B'} ∈ buildingClasses n`.
  let cls (B : Finset Brick) : Set (Finset Brick) := {B' | EquivBuilding B B'}
  have hcls_mem : ∀ B ∈ normFinset n, cls B ∈ buildingClasses n := by
    intro B hB; rw [mem_normFinset] at hB
    exact ⟨B, hB.1, hB.2.1, rfl⟩
  have hcls_surj : ∀ C ∈ buildingClasses n, ∃ B ∈ normFinset n, cls B = C := by
    rintro C ⟨A, hA, hcard, rfl⟩
    refine ⟨transNorm A, mem_normFinset.mpr ⟨transNorm_valid hA, by rw [transNorm_card, hcard], transNorm_idemp A⟩, ?_⟩
    ext B'
    simp only [cls, Set.mem_ofPred_eq]
    have hEqA : EquivBuilding A (transNorm A) := by
      unfold transNorm; simp only [hA.1, ↓reduceDIte]
      exact ⟨0, -(A.min' hA.1).x, -(A.min' hA.1).y, -(A.min' hA.1).z, by simp⟩
    exact ⟨fun h => EquivBuilding.trans hEqA h, fun h => EquivBuilding.trans (EquivBuilding.symm hEqA) h⟩
  have hcls_iff : ∀ A ∈ normFinset n, ∀ B ∈ normFinset n, cls A = cls B ↔ ∃ r : Fin 4, B = actC4 r A := by
    intro A hA B hB
    have hAn := mem_normFinset.mp hA
    have hBn := mem_normFinset.mp hB
    constructor
    · intro heq
      have hAB : EquivBuilding A B := by
        have : B ∈ cls B := EquivBuilding.refl B
        rw [← heq] at this; exact this
      rcases hAB with ⟨r, dx, dy, dz, hB_eq⟩
      refine ⟨r, ?_⟩
      rw [← hBn.2.2, hB_eq]
      have hcomp : A.image (fun b => Brick.translate dx dy dz (Brick.rot90^[r.val] b)) =
          (A.image (Brick.rot90^[r.val])).image (Brick.translate dx dy dz) := by
        rw [Finset.image_image]; rfl
      rw [hcomp, transNorm_translate]; rfl
    · rintro ⟨r, rfl⟩
      have hAB : EquivBuilding A (actC4 r A) := by
        unfold actC4 transNorm
        have hAi : (A.image (Brick.rot90^[r.val])).Nonempty := hAn.1.1.image _
        simp only [hAi, ↓reduceDIte]
        set m := (A.image (Brick.rot90^[r.val])).min' hAi
        refine ⟨r, -m.x, -m.y, -m.z, ?_⟩
        rw [Finset.image_image]; rfl
      ext X; simp only [cls, Set.mem_ofPred_eq]
      exact ⟨fun h => EquivBuilding.trans (EquivBuilding.symm hAB) h, fun h => EquivBuilding.trans hAB h⟩
  -- Weight `w B := if actC4 2 B = B then 2 else 1` sums to `4` on EVERY fiber of `cls`!
  let w (B : Finset Brick) : ℕ := if actC4 2 B = B then 2 else 1
  have hsum_w : ∑ B ∈ normFinset n, w B =
      (normFinset n).card + ((normFinset n).filter (fun B => actC4 2 B = B)).card := by
    have hsplit : ∀ B, w B = 1 + if actC4 2 B = B then 1 else 0 := fun B => by dsimp [w]; split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
  have hbc_fin : (buildingClasses n).Finite := finite_buildingClasses n
  let bcFin : Finset (Set (Finset Brick)) := hbc_fin.toFinset
  have hlc_eq : legoCount n = bcFin.card := by
    unfold legoCount; rw [Set.ncard_eq_toFinset_card _ hbc_fin]
  rw [hlc_eq, ← hsum_w]
  have hmap : ∀ B ∈ normFinset n, cls B ∈ bcFin := fun B hB => hbc_fin.mem_toFinset.mpr (hcls_mem B hB)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  symm
  calc ∑ C ∈ bcFin, ∑ B ∈ (normFinset n).filter (fun B => cls B = C), w B
      = ∑ _C ∈ bcFin, 4 := by
        apply Finset.sum_congr rfl
        intro C hC
        obtain ⟨B₀, hB₀, rfl⟩ := hcls_surj C (hbc_fin.mem_toFinset.mp hC)
        have hnf := no_fix90 hn1 hn4 hB₀
        have hB₀n := (mem_normFinset.mp hB₀).2.2
        have hfib : (normFinset n).filter (fun B => cls B = cls B₀) =
            (Finset.univ : Finset (Fin 4)).image (fun r => actC4 r B₀) := by
          ext B; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hB, hEq⟩
            exact (hcls_iff B₀ hB₀ B hB).mp hEq.symm |>.imp fun r hr => hr.symm
          · rintro ⟨r, rfl⟩
            exact ⟨actC4_mem_normFinset r hB₀, ((hcls_iff B₀ hB₀ _ (actC4_mem_normFinset r hB₀)).mpr ⟨r, rfl⟩).symm⟩
        rw [hfib]
        have hinv2 : ∀ r : Fin 4, actC4 2 (actC4 r B₀) = actC4 r (actC4 2 B₀) := fun r => by
          rw [← actC4_add, ← actC4_add, add_comm]
        by_cases h2 : actC4 2 B₀ = B₀
        · -- Orbit has size 2: `{B₀, actC4 1 B₀}`, each has `w = 2` -> sum = `4`!
          have hset : (Finset.univ : Finset (Fin 4)).image (fun r => actC4 r B₀) = {B₀, actC4 1 B₀} := by
            ext X; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨r, rfl⟩; fin_cases r
              · left; exact actC4_zero B₀ hB₀n
              · right; rfl
              · left; exact h2
              · right; change actC4 (3 : Fin 4) B₀ = actC4 1 B₀; rw [show (3 : Fin 4) = 1 + 2 by decide, actC4_add, h2]
            · rintro (rfl | rfl)
              · exact ⟨0, actC4_zero _ hB₀n⟩
              · exact ⟨1, rfl⟩
          rw [hset, Finset.sum_pair (Ne.symm hnf.1)]
          have hw0 : w B₀ = 2 := by simp [w, h2]
          have hw1 : w (actC4 1 B₀) = 2 := by simp [w, hinv2 1, h2]
          omega
        · -- Orbit has size 4: all 4 `actC4 r B₀` are distinct and each has `w = 1` -> sum = `4`!
          have hinj : Set.InjOn (fun r : Fin 4 => actC4 r B₀) (Finset.univ : Finset (Fin 4)) := by
            intro r₁ _ r₂ _ hEq
            have hsub := congrArg (actC4 (-r₁)) hEq
            rw [← actC4_add, ← actC4_add, neg_add_cancel, actC4_zero B₀ hB₀n] at hsub
            have hzero : -r₁ + r₂ = 0 := by
              generalize hx : -r₁ + r₂ = x at hsub
              fin_cases x
              · rfl
              · exact absurd hsub.symm hnf.1
              · exact absurd hsub.symm h2
              · exact absurd hsub.symm hnf.2
            exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hzero) |>.symm
          rw [Finset.sum_image hinj]
          have hall1 : ∀ r : Fin 4, w (actC4 r B₀) = 1 := by
            intro r; simp only [w, hinv2 r]
            have hne2 : actC4 r (actC4 2 B₀) ≠ actC4 r B₀ := by
              intro hEq
              have h3 := congrArg (actC4 (-r)) hEq
              have h3L : actC4 (-r) (actC4 r (actC4 2 B₀)) = actC4 2 B₀ := by
                rw [← actC4_add, neg_add_cancel, actC4_zero _ (mem_normFinset.mp (actC4_mem_normFinset 2 hB₀)).2.2]
              have h3R : actC4 (-r) (actC4 r B₀) = B₀ := by
                rw [← actC4_add, neg_add_cancel, actC4_zero _ hB₀n]
              rw [h3L, h3R] at h3
              exact h2 h3
            simp [hne2]
          simp [hall1]
    _ = 4 * bcFin.card := by simp [mul_comm]

/-! ### Part 3: Weighted-Leaf Extension Identity (`K * |T(n+1) ∩ P| = ∑_{S ∈ T(n)} extWeight K P S`) -/

/-- Exact 92 adjacent neighbors of a brick `b`. -/
def adjNeighbors (b : Brick) : Finset Brick :=
  ({-1, 1} : Finset ℤ).biUnion fun dz =>
  ({false, true} : Finset Bool).biUnion fun o2 =>
  let lx2 : ℤ := if o2 then 2 else 4
  let ly2 : ℤ := if o2 then 4 else 2
  (Finset.Icc (-(lx2 - 1)) (b.lx - 1)).biUnion fun dx =>
  (Finset.Icc (-(ly2 - 1)) (b.ly - 1)).image fun dy =>
    ⟨b.x + dx, b.y + dy, b.z + dz, o2⟩

lemma mem_adjNeighbors_iff (a b : Brick) : b ∈ adjNeighbors a ↔ Brick.adjacent a b := by
  simp only [adjNeighbors, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Icc]
  constructor
  · rintro ⟨dz, hdz, o2, _, dx, hdx, dy, hdy, rfl⟩
    refine ⟨?_, ?_⟩
    · dsimp only; rcases hdz with rfl | rfl <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    · simp only [Brick.overlapXY, Brick.lx, Brick.ly] at hdx hdy ⊢
      cases ha : a.orient <;> cases o2 <;> simp only [ha, ↓reduceIte, Bool.false_eq_true] at hdx hdy ⊢ <;> omega
  · rintro ⟨hz, hx1, hx2, hy1, hy2⟩
    refine ⟨b.z - a.z, by rcases hz with h | h <;> [right; left] <;> omega,
      b.orient, by cases b.orient <;> simp,
      b.x - a.x, ?_, b.y - a.y, ?_, ?_⟩
    · simp only [Brick.lx] at hx1 hx2 ⊢
      cases ha : a.orient <;> cases hb : b.orient <;> simp only [ha, hb, ↓reduceIte, Bool.false_eq_true] at hx1 hx2 ⊢ <;> omega
    · simp only [Brick.ly] at hy1 hy2 ⊢
      cases ha : a.orient <;> cases hb : b.orient <;> simp only [ha, hb, ↓reduceIte, Bool.false_eq_true] at hy1 hy2 ⊢ <;> omega
    · rcases b with ⟨bx, by_, bz, bo⟩; simp

/-- All valid single-brick extensions of a building `S`. -/
def extBricks (S : Finset Brick) : Finset Brick :=
  (S.biUnion adjNeighbors).filter (fun b => b ∉ S ∧ ∀ u ∈ S, Brick.disjoint3D b u)

lemma mem_extBricks_iff (S : Finset Brick) (b : Brick) :
    b ∈ extBricks S ↔ b ∉ S ∧ (∀ u ∈ S, Brick.disjoint3D b u) ∧ ∃ u ∈ S, Brick.adjacent u b := by
  simp only [extBricks, Finset.mem_filter, Finset.mem_biUnion, mem_adjNeighbors_iff]
  tauto

/-- Number of non-articulation bricks `b ∈ B` whose removal leaves `B.erase b` a `ValidBuilding`. -/
noncomputable def nonArtic (B : Finset Brick) : ℕ :=
  (@Finset.filter Brick (fun b => ValidBuilding (B.erase b)) (Classical.decPred _) B).card

/-- Every connected building with `2 ≤ B.card` has at least one non-articulation brick (max BFS distance)! -/
lemma nonArtic_pos {B : Finset Brick} (hB : ValidBuilding B) (hcard : 2 ≤ B.card) :
    1 ≤ nonArtic B := by
  classical
  obtain ⟨r, hr⟩ := hB.1
  -- Walk length predicate `ReachLen k u`: there is a walk of length `k` inside `B` from `r` to `u`
  let ReachLen : ℕ → Brick → Prop := fun k u =>
    ∃ L : List Brick, L.length = k + 1 ∧ (∀ x ∈ L, x ∈ B) ∧ L.head? = some r ∧ L.getLast? = some u ∧
      ∀ i (hi : i + 1 < L.length), Brick.adjacent L[i] L[i + 1]
  have hreach_ex : ∀ u ∈ B, ∃ k, ReachLen k u := by
    intro u hu
    have hrt := hB.2.2 r hr u hu; clear hu
    induction hrt with
    | refl => exact ⟨0, [r], rfl, fun x hx => by simp at hx; subst hx; exact hr, rfl, rfl, fun i hi => by simp at hi⟩
    | @tail c d _ hcd ih =>
      obtain ⟨k, L, hlen, hLB, hhead, hlast, hadjL⟩ := ih
      refine ⟨k + 1, L ++ [d], by simp [hlen], fun x hx => ?_, ?_, by simp, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl; exact hLB x h1; exact hcd.2.1
      · cases L with | nil => simp at hhead | cons hd tl => simpa using hhead
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hadjL i hlt
        · have hLne : L ≠ [] := by intro h; subst h; simp at hhead
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hsub : i + 1 - L.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          have hli : L[i] = c := by
            rw [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hlast
            rw [← hlast, List.getLast_eq_getElem]; congr 1; omega
          rw [hli]; exact hcd.2.2
  let dist (u : Brick) : ℕ := if h : u ∈ B then Nat.find (hreach_ex u h) else 0
  obtain ⟨bStar, hbStar, hmax⟩ := Finset.exists_max_image B dist hB.1
  have hbStar_ne_r : bStar ≠ r := by
    -- Some `u ∈ B` differs from `r` since `2 ≤ B.card`, and `dist u ≥ 1 > 0 = dist r`!
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ B, u ≠ r := by
      by_contra hall; push Not at hall
      have hsub : B ⊆ {r} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
      have := Finset.card_le_card hsub; simp at this; omega
    have hdu : 1 ≤ dist u := by
      simp only [dist, hu, ↓reduceDIte]
      by_contra h0
      have hzero : Nat.find (hreach_ex u hu) = 0 := by omega
      obtain ⟨L, hlen, _, hhead, hlast, _⟩ := Nat.find_spec (hreach_ex u hu)
      rw [hzero] at hlen
      cases L with
      | nil => simp at hlen
      | cons a tl =>
        cases tl with
        | nil => simp at hhead hlast; exact hne (hlast.symm.trans hhead)
        | cons _ _ => simp at hlen
    have hdr : dist r = 0 := by
      simp only [dist, hr, ↓reduceDIte]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hreach_ex r hr)
        ⟨[r], rfl, fun x hx => by simp at hx; subst hx; exact hr, rfl, rfl, fun i hi => by simp at hi⟩)
    intro heq; subst heq; have := hmax u hu; omega
  have hv_erase : ValidBuilding (B.erase bStar) := by
    refine ⟨⟨r, Finset.mem_erase.mpr ⟨hbStar_ne_r.symm, hr⟩⟩,
      fun a ha b hb hne => hB.2.1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne, ?_⟩
    -- Every `v ∈ B.erase bStar` reaches `r` inside `B.erase bStar` along a shortest path!
    have hto_r : ∀ v ∈ B.erase bStar,
        Relation.ReflTransGen (fun x y => x ∈ B.erase bStar ∧ y ∈ B.erase bStar ∧ Brick.adjacent x y) r v := by
      intro v hv
      have hvB : v ∈ B := Finset.mem_of_mem_erase hv
      have hv_ne : v ≠ bStar := (Finset.mem_erase.mp hv).1
      obtain ⟨L, hlen, hLB, hhead, hlast, hadjL⟩ := Nat.find_spec (hreach_ex v hvB)
      have hL_no_bStar : ∀ i (hi : i < L.length), L[i] ≠ bStar := by
        intro i hi heq
        by_cases hlast_i : i + 1 = L.length
        · have hLne : L ≠ [] := by intro h; subst h; simp at hi
          rw [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hlast
          have : L[i] = v := by rw [← hlast, List.getLast_eq_getElem]; congr 1; omega
          exact hv_ne (this.symm.trans heq)
        · -- Prefix `L.take (i + 1)` reaches `bStar` in `i < dist v ≤ dist bStar` steps -> contradiction!
          have hi_lt : i < dist bStar := by
            have hd_le : dist v ≤ dist bStar := hmax v hvB
            have hdv_eq : dist v = Nat.find (hreach_ex v hvB) := by simp [dist, hvB]
            omega
          have hpref : ReachLen i bStar := by
            refine ⟨L.take (i + 1), by rw [List.length_take]; omega,
              fun x hx => hLB x (List.mem_of_mem_take hx), ?_, ?_, ?_⟩
            · cases L with | nil => simp at hi | cons hd tl => simpa using hhead
            · have hlt_len : i + 1 ≤ L.length := by omega
              have hne1 : L.take (i + 1) ≠ [] := by
                intro h; have h1 := congrArg List.length h; rw [List.length_take, List.length_nil] at h1; omega
              rw [List.getLast?_eq_some_getLast hne1, List.getLast_eq_getElem, List.getElem_take]
              congr 1
              have hmin_eq : min (i + 1) L.length - 1 = i := by omega
              simp only [List.length_take, hmin_eq]; exact heq
            · intro j hj
              rw [List.length_take] at hj
              rw [List.getElem_take, List.getElem_take]
              exact hadjL j (by omega)
          have hmin : dist bStar ≤ i := by
            have hdb : dist bStar = Nat.find (hreach_ex bStar hbStar) := by simp [dist, hbStar]
            rw [hdb]; exact Nat.find_min' (hreach_ex bStar hbStar) hpref
          omega
      have hL_walk : ∀ k (hk : k < L.length),
          Relation.ReflTransGen (fun x y => x ∈ B.erase bStar ∧ y ∈ B.erase bStar ∧ Brick.adjacent x y) r L[k] := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h0 : L[0] = r := by cases L with | nil => simp at hk | cons hd tl => simpa using hhead
          exact h0 ▸ Relation.ReflTransGen.refl
        | succ t ih =>
          intro hk
          exact Relation.ReflTransGen.tail (ih (by omega))
            ⟨Finset.mem_erase.mpr ⟨hL_no_bStar t (by omega), hLB L[t] (List.getElem_mem _)⟩,
             Finset.mem_erase.mpr ⟨hL_no_bStar (t + 1) hk, hLB L[t + 1] (List.getElem_mem _)⟩,
             hadjL t hk⟩
      have hLne : L ≠ [] := by intro h; subst h; simp at hhead
      have hgl : L[L.length - 1]'(by cases L with | nil => exact absurd rfl hLne | cons _ _ => simp) = v := by
        have h1 : L.getLast hLne = v := by rwa [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hlast
        rw [← List.getLast_eq_getElem hLne, h1]
      rw [← hgl]; exact hL_walk _ _
    intro a ha b hb
    have hsym : ∀ u v,
        Relation.ReflTransGen (fun x y => x ∈ B.erase bStar ∧ y ∈ B.erase bStar ∧ Brick.adjacent x y) u v →
        Relation.ReflTransGen (fun x y => x ∈ B.erase bStar ∧ y ∈ B.erase bStar ∧ Brick.adjacent x y) v u := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, Brick.adjacent_symm hstep.2.2⟩ ih
    exact Relation.ReflTransGen.trans (hsym r a (hto_r a ha)) (hto_r b hb)
  unfold nonArtic
  exact Finset.card_pos.mpr ⟨bStar, Finset.mem_filter.mpr ⟨hbStar, hv_erase⟩⟩

lemma nonArtic_le_card (B : Finset Brick) : nonArtic B ≤ B.card :=
  @Finset.card_filter_le Brick B (fun b => ValidBuilding (B.erase b)) (Classical.decPred _)

lemma nonArtic_translate (dx dy dz : ℤ) (B : Finset Brick) :
    nonArtic (B.image (Brick.translate dx dy dz)) = nonArtic B := by
  classical
  unfold nonArtic
  have hf : (B.image (Brick.translate dx dy dz)).filter (fun b => ValidBuilding ((B.image (Brick.translate dx dy dz)).erase b)) =
      (B.filter (fun b => ValidBuilding (B.erase b))).image (Brick.translate dx dy dz) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hv⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      have her : (B.image (Brick.translate dx dy dz)).erase (a.translate dx dy dz) =
          (B.erase a).image (Brick.translate dx dy dz) :=
        erase_image_of_inj (Brick.translate_injective dx dy dz) B a
      rw [her] at hv
      have hback := validBuilding_translate (-dx) (-dy) (-dz) hv
      have hid : ((B.erase a).image (Brick.translate dx dy dz)).image (Brick.translate (-dx) (-dy) (-dz)) = B.erase a := by
        rw [Finset.image_image]; conv_rhs => rw [← Finset.image_id (s := B.erase a)]
        apply Finset.image_congr; intro x _; simp [Brick.translate]
      rwa [hid] at hback
    · rintro ⟨a, ⟨ha, hv⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      have her : (B.image (Brick.translate dx dy dz)).erase (a.translate dx dy dz) =
          (B.erase a).image (Brick.translate dx dy dz) :=
        erase_image_of_inj (Brick.translate_injective dx dy dz) B a
      rw [her]; exact validBuilding_translate dx dy dz hv
  convert (congrArg Finset.card hf).trans (Finset.card_image_of_injective _ (Brick.translate_injective dx dy dz))

lemma nonArtic_d4z2 (g : Fin 16) (B : Finset Brick) :
    nonArtic (B.image (d4z2 g)) = nonArtic B := by
  classical
  unfold nonArtic
  have hf : (B.image (d4z2 g)).filter (fun b => ValidBuilding ((B.image (d4z2 g)).erase b)) =
      (B.filter (fun b => ValidBuilding (B.erase b))).image (d4z2 g) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hv⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      have her : (B.image (d4z2 g)).erase (d4z2 g a) = (B.erase a).image (d4z2 g) :=
        erase_image_of_inj (d4z2_injective g) B a
      rw [her] at hv
      -- Pull back ValidBuilding through injective d4z2 g
      refine ⟨?_, fun u hu v hv' hne => (d4z2_disjoint3D g u v).mp
          (hv.2.1 _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv') (fun h => hne (d4z2_injective g h))), ?_⟩
      · obtain ⟨x, hx⟩ := hv.1; rcases Finset.mem_image.mp hx with ⟨u, hu, _⟩; exact ⟨u, hu⟩
      · intro u hu v hv'
        have hpath := hv.2.2 _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv')
        -- Transport path back using surjectivity/injectivity on image
        have hback : ∀ x y,
            Relation.ReflTransGen (fun p q => p ∈ (B.erase a).image (d4z2 g) ∧ q ∈ (B.erase a).image (d4z2 g) ∧ Brick.adjacent p q) x y →
            ∀ u' v', d4z2 g u' = x → d4z2 g v' = y →
            Relation.ReflTransGen (fun p q => p ∈ B.erase a ∧ q ∈ B.erase a ∧ Brick.adjacent p q) u' v' := by
          intro x y hp
          induction hp with
          | refl => intro u' v' hu' hv'; rw [d4z2_injective g (hu'.trans hv'.symm)]
          | @tail c d _ hcd ih =>
            intro u' v' hu' hv'
            rcases Finset.mem_image.mp hcd.1 with ⟨c', hc', rfl⟩
            rcases Finset.mem_image.mp hcd.2.1 with ⟨d', hd', rfl⟩
            have hdv : d' = v' := d4z2_injective g hv'.symm
            subst hdv
            exact Relation.ReflTransGen.tail (ih u' c' hu' rfl) ⟨hc', hd', (d4z2_adjacent g c' d').mp hcd.2.2⟩
        exact hback _ _ hpath u v rfl rfl
    · rintro ⟨a, ⟨ha, hv⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      have her : (B.image (d4z2 g)).erase (d4z2 g a) = (B.erase a).image (d4z2 g) :=
        erase_image_of_inj (d4z2_injective g) B a
      rw [her]; exact validBuilding_d4z2 g hv
  convert (congrArg Finset.card hf).trans (Finset.card_image_of_injective _ (d4z2_injective g))

/-- Weighted sum of valid 1-brick extensions of `S` satisfying `P`. -/
noncomputable def extWeight (K : ℕ) (P : Finset Brick → Prop) [DecidablePred P] (S : Finset Brick) : ℕ :=
  ∑ b ∈ extBricks S, if P (insert b S) then K / nonArtic (insert b S) else 0

lemma validBuilding_insert_of_ext {S : Finset Brick} {b : Brick} (hS : ValidBuilding S) (hb : b ∈ extBricks S) :
    ValidBuilding (insert b S) := by
  rw [mem_extBricks_iff] at hb
  rcases hb with ⟨hbS, hdisj, u, huS, hadj⟩
  refine ⟨⟨b, Finset.mem_insert_self b S⟩, ?_, ?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact absurd rfl hne
    · exact hdisj y hyS
    · exact Brick.disjoint3D_symm (hdisj x hxS)
    · exact hS.2.1 x hxS y hyS hne
  · have hmono : ∀ x y,
        Relation.ReflTransGen (fun p q => p ∈ S ∧ q ∈ S ∧ Brick.adjacent p q) x y →
        Relation.ReflTransGen (fun p q => p ∈ insert b S ∧ q ∈ insert b S ∧ Brick.adjacent p q) x y :=
      fun x y h => by
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hpq ih => exact Relation.ReflTransGen.tail ih ⟨Finset.mem_insert_of_mem hpq.1, Finset.mem_insert_of_mem hpq.2.1, hpq.2.2⟩
    have hbu : Relation.ReflTransGen (fun p q => p ∈ insert b S ∧ q ∈ insert b S ∧ Brick.adjacent p q) b u :=
      Relation.ReflTransGen.single ⟨Finset.mem_insert_self b S, Finset.mem_insert_of_mem huS, Brick.adjacent_symm hadj⟩
    have hub : Relation.ReflTransGen (fun p q => p ∈ insert b S ∧ q ∈ insert b S ∧ Brick.adjacent p q) u b :=
      Relation.ReflTransGen.single ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_self b S, hadj⟩
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.trans hbu (hmono u y (hS.2.2 u huS y hyS))
    · exact Relation.ReflTransGen.trans (hmono x u (hS.2.2 x hxS u huS)) hub
    · exact hmono x y (hS.2.2 x hxS y hyS)

/-- Master Weighted-Leaf Step Identity: for `n ≥ 1`, `K` divisible by `1..n+1`, and translation-invariant `P`:
`K * |(normFinset (n+1)).filter P| = ∑ S ∈ normFinset n, extWeight K P S`! -/
theorem weighted_leaf_step {n K : ℕ} (hn : 1 ≤ n)
    (hdiv : ∀ d, 1 ≤ d → d ≤ n + 1 → d ∣ K)
    (P : Finset Brick → Prop) [DecidablePred P]
    (hP_tr : ∀ dx dy dz B, P (B.image (Brick.translate dx dy dz)) ↔ P B) :
    K * ((normFinset (n + 1)).filter P).card = ∑ S ∈ normFinset n, extWeight K P S := by
  classical
  -- Bijection between:
  --   LHS pairs: `Σ B ∈ (normFinset (n+1)).filter P, B.filter (fun b => ValidBuilding (B.erase b))`
  --   RHS pairs: `Σ S ∈ normFinset n, (extBricks S).filter (fun b => P (insert b S))`
  let Lset : Finset (Finset Brick × Brick) :=
    ((normFinset (n + 1)).filter P).biUnion fun B =>
      (B.filter (fun b => ValidBuilding (B.erase b))).image fun b => (B, b)
  let Rset : Finset (Finset Brick × Brick) :=
    (normFinset n).biUnion fun S =>
      ((extBricks S).filter (fun b => P (insert b S))).image fun b => (S, b)
  -- Define explicit inverse maps `toR (B, b)` and `toL (S, b)`!
  let toR : Finset Brick × Brick → Finset Brick × Brick := fun ⟨B, b⟩ =>
    if h : (B.erase b).Nonempty then
      let m := (B.erase b).min' h
      ((B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z)), b.translate (-m.x) (-m.y) (-m.z))
    else (∅, b)
  let toL : Finset Brick × Brick → Finset Brick × Brick := fun ⟨S, b⟩ =>
    if h : (insert b S).Nonempty then
      let m := (insert b S).min' h
      ((insert b S).image (Brick.translate (-m.x) (-m.y) (-m.z)), b.translate (-m.x) (-m.y) (-m.z))
    else (∅, b)
  have hsum_L : ∑ p ∈ Lset, K / nonArtic p.1 = K * ((normFinset (n + 1)).filter P).card := by
    rw [Finset.sum_biUnion]
    · calc ∑ B ∈ (normFinset (n + 1)).filter P,
              ∑ p ∈ (B.filter (fun b => ValidBuilding (B.erase b))).image (fun b => (B, b)), K / nonArtic p.1
          = ∑ B ∈ (normFinset (n + 1)).filter P, K := by
            apply Finset.sum_congr rfl; intro B hB
            rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
            simp only [Finset.sum_const, smul_eq_mul]
            have hcard_na : (B.filter (fun b => ValidBuilding (B.erase b))).card = nonArtic B := by
              unfold nonArtic; congr 1
            rw [hcard_na]
            have hBn := mem_normFinset.mp (Finset.mem_filter.mp hB).1
            have hpos := nonArtic_pos hBn.1 (by omega)
            have hle : nonArtic B ≤ n + 1 := by rw [← hBn.2.1]; exact nonArtic_le_card B
            exact Nat.mul_div_cancel' (hdiv (nonArtic B) hpos hle)
        _ = K * ((normFinset (n + 1)).filter P).card := by simp [mul_comm]
    · intro B₁ _ B₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
  have hsum_R : ∑ p ∈ Rset, K / nonArtic (insert p.2 p.1) = ∑ S ∈ normFinset n, extWeight K P S := by
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro S _
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      unfold extWeight; rw [Finset.sum_filter]
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
  rw [← hsum_L, ← hsum_R]
  refine Finset.sum_nbij toR ?_ ?_ ?_ ?_
  · -- `toR` maps `Lset` into `Rset`
    intro ⟨B, b⟩ hp
    simp only [Lset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp
    obtain ⟨B', ⟨hB'n, hPB'⟩, b', ⟨hb'B', hvEr⟩, hBeq, hbeq⟩ := hp
    rcases hBeq.symm with rfl; rcases hbeq.symm with rfl
    have hB' := mem_normFinset.mp hB'n
    have hEr_ne : (B.erase b).Nonempty := hvEr.1
    set m := (B.erase b).min' hEr_ne
    have hS_norm : transNorm (B.erase b) = (B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
      unfold transNorm; simp [hEr_ne, m]
    have hS_mem : (B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z)) ∈ normFinset n := by
      rw [mem_normFinset, ← hS_norm]
      refine ⟨transNorm_valid hvEr, ?_, transNorm_idemp _⟩
      rw [transNorm_card, Finset.card_erase_of_mem hb'B', hB'.2.1]; omega
    have hIns : insert (b.translate (-m.x) (-m.y) (-m.z)) ((B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z))) =
        B.image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
      rw [← Finset.image_insert, Finset.insert_erase hb'B']
    have hb_ext : b.translate (-m.x) (-m.y) (-m.z) ∈
        extBricks ((B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z))) := by
      rw [mem_extBricks_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
        exact (Finset.mem_erase.mp hu).1 (Brick.translate_injective _ _ _ heq)
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        exact (Brick.disjoint3D_translate _ _ _ _ _).mpr
          (hB'.1.2.1 b hb'B' v (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.mem_erase.mp hv).1))
      · -- Since `B` is connected and `B.erase b` is nonempty, `b` is adjacent to some `v ∈ B.erase b`!
        obtain ⟨w, hw⟩ := hEr_ne
        have hpath := hB'.1.2.2 b hb'B' w (Finset.mem_of_mem_erase hw)
        have hne_bw : b ≠ w := Ne.symm (Finset.mem_erase.mp hw).1
        -- Take first step out of `b`!
        cases hpath using Relation.ReflTransGen.head_induction_on with
        | refl => exact absurd rfl hne_bw
        | @head c d hcd _ _ =>
          have hcb : d ≠ b := fun h => Brick.adjacent_ne hcd.2.2 h.symm
          exact ⟨d.translate (-m.x) (-m.y) (-m.z),
            Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hcb, hcd.2.1⟩),
            (Brick.adjacent_translate _ _ _ _ _).mpr (Brick.adjacent_symm hcd.2.2)⟩
    simp only [toR, hEr_ne, ↓reduceDIte, Rset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    refine ⟨_, hS_mem, _, ⟨hb_ext, ?_⟩, rfl⟩
    rw [hIns]; exact (hP_tr _ _ _ B).mpr hPB'
  · -- `toR` is injective on `Lset` (left-inverse is `toL`!)
    intro ⟨B₁, b₁⟩ hp1 ⟨B₂, b₂⟩ hp2 heq
    have hleft : ∀ p ∈ Lset, toL (toR p) = p := by
      intro ⟨B, b⟩ hp
      simp only [Lset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp
      obtain ⟨B', ⟨hBn, _⟩, b', ⟨hbB, hvEr⟩, hBeq, hbeq⟩ := hp
      rcases hBeq.symm with rfl; rcases hbeq.symm with rfl
      have hB := mem_normFinset.mp hBn
      have hEr_ne : (B.erase b).Nonempty := hvEr.1
      set m := (B.erase b).min' hEr_ne
      have hIns : insert (b.translate (-m.x) (-m.y) (-m.z)) ((B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z))) =
          B.image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
        rw [← Finset.image_insert, Finset.insert_erase hbB]
      have hIns_ne : (insert (b.translate (-m.x) (-m.y) (-m.z))
          ((B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z)))).Nonempty :=
        ⟨_, Finset.mem_insert_self _ _⟩
      have htoR : toR (B, b) = ((B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z)), b.translate (-m.x) (-m.y) (-m.z)) := by
        simp only [toR, hEr_ne, ↓reduceDIte, m]
      have htoL : toL (toR (B, b)) =
          ((B.image (Brick.translate (-m.x) (-m.y) (-m.z))).image (Brick.translate (-((B.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' (hB.1.1.image _)).x) (-((B.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' (hB.1.1.image _)).y) (-((B.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' (hB.1.1.image _)).z)),
           (b.translate (-m.x) (-m.y) (-m.z)).translate (-((B.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' (hB.1.1.image _)).x) (-((B.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' (hB.1.1.image _)).y) (-((B.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' (hB.1.1.image _)).z)) := by
        rw [htoR]; simp only [toL, hIns, hB.1.1.image _, ↓reduceDIte]
      rw [htoL]
      have hm_eq : (B.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' (hB.1.1.image _) =
          (B.min' hB.1.1).translate (-m.x) (-m.y) (-m.z) := min'_translate hB.1.1 _ _ _
      have hmB_zero : (B.min' hB.1.1).x = 0 ∧ (B.min' hB.1.1).y = 0 ∧ (B.min' hB.1.1).z = 0 := by
        have h1 : transNorm B = B := hB.2.2
        have hmin : (transNorm B).min' (by rw [h1]; exact hB.1.1) = (B.min' hB.1.1).translate (-(B.min' hB.1.1).x) (-(B.min' hB.1.1).y) (-(B.min' hB.1.1).z) := by
          unfold transNorm; simp only [hB.1.1, ↓reduceDIte]; exact min'_translate hB.1.1 _ _ _
        have h2 : (B.min' hB.1.1).translate (-(B.min' hB.1.1).x) (-(B.min' hB.1.1).y) (-(B.min' hB.1.1).z) = B.min' hB.1.1 := by
          rw [← hmin]; congr 1
        have hx := congrArg Brick.x h2
        have hy := congrArg Brick.y h2
        have hz := congrArg Brick.z h2
        simp only [Brick.translate] at hx hy hz; omega
      apply Prod.ext
      · dsimp only
        rw [hm_eq, Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := B)]
        apply Finset.image_congr; intro u _
        simp only [Function.comp_apply, Brick.translate, hmB_zero.1, hmB_zero.2.1, hmB_zero.2.2]
        ext <;> simp
      · dsimp only
        rw [hm_eq]
        simp only [Brick.translate, hmB_zero.1, hmB_zero.2.1, hmB_zero.2.2]
        ext <;> simp
    rw [← hleft _ hp1, ← hleft _ hp2, heq]
  · -- `toR` is surjective onto `Rset` (preimage is `toL`!)
    intro ⟨S, b⟩ hp
    change (S, b) ∈ Rset at hp
    simp only [Rset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp
    obtain ⟨S', hS'n, b', ⟨hb'ext, hPIns⟩, hSeq, hbeq⟩ := hp
    rcases hSeq.symm with rfl; rcases hbeq.symm with rfl
    have hS := mem_normFinset.mp hS'n
    have hIns_ne : (insert b S).Nonempty := ⟨b, Finset.mem_insert_self b S⟩
    set m := (insert b S).min' hIns_ne
    have hB_eq : transNorm (insert b S) = (insert b S).image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
      unfold transNorm; simp [hIns_ne, m]
    have hvIns : ValidBuilding (insert b S) := validBuilding_insert_of_ext hS.1 hb'ext
    have hbS : b ∉ S := (mem_extBricks_iff S b).mp hb'ext |>.1
    have hB_mem : (insert b S).image (Brick.translate (-m.x) (-m.y) (-m.z)) ∈ normFinset (n + 1) := by
      rw [mem_normFinset, ← hB_eq]
      refine ⟨transNorm_valid hvIns, ?_, transNorm_idemp _⟩
      rw [transNorm_card, Finset.card_insert_of_notMem hbS, hS.2.1]
    have hEr : ((insert b S).image (Brick.translate (-m.x) (-m.y) (-m.z))).erase (b.translate (-m.x) (-m.y) (-m.z)) =
        S.image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
      rw [erase_image_of_inj (Brick.translate_injective _ _ _), Finset.erase_insert hbS]
    refine ⟨toL (S, b), ?_, ?_⟩
    · change toL (S, b) ∈ Lset; simp only [toL, hIns_ne, ↓reduceDIte, Lset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      refine ⟨_, ⟨hB_mem, (hP_tr _ _ _ _).mpr hPIns⟩, _, ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_self b S), ?_⟩, rfl⟩
      rw [hEr]; exact validBuilding_translate _ _ _ hS.1
    · have hSi_ne : (S.image (Brick.translate (-m.x) (-m.y) (-m.z))).Nonempty := hS.1.1.image _
      have htoL1 : toL (S, b) = ((insert b S).image (Brick.translate (-m.x) (-m.y) (-m.z)), b.translate (-m.x) (-m.y) (-m.z)) := by
        simp only [toL, hIns_ne, ↓reduceDIte, m]
      have htoRL : toR (toL (S, b)) =
          ((S.image (Brick.translate (-m.x) (-m.y) (-m.z))).image (Brick.translate (-((S.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' hSi_ne).x) (-((S.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' hSi_ne).y) (-((S.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' hSi_ne).z)),
           (b.translate (-m.x) (-m.y) (-m.z)).translate (-((S.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' hSi_ne).x) (-((S.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' hSi_ne).y) (-((S.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' hSi_ne).z)) := by
        rw [htoL1]; simp only [toR, hEr, hSi_ne, ↓reduceDIte]
      rw [htoRL]
      have hm_tr : (S.image (Brick.translate (-m.x) (-m.y) (-m.z))).min' hSi_ne =
          (S.min' hS.1.1).translate (-m.x) (-m.y) (-m.z) := min'_translate hS.1.1 _ _ _
      have hmS_zero : (S.min' hS.1.1).x = 0 ∧ (S.min' hS.1.1).y = 0 ∧ (S.min' hS.1.1).z = 0 := by
        have h1 : transNorm S = S := hS.2.2
        have hmin : (transNorm S).min' (by rw [h1]; exact hS.1.1) = (S.min' hS.1.1).translate (-(S.min' hS.1.1).x) (-(S.min' hS.1.1).y) (-(S.min' hS.1.1).z) := by
          unfold transNorm; simp only [hS.1.1, ↓reduceDIte]; exact min'_translate hS.1.1 _ _ _
        have h2 : (S.min' hS.1.1).translate (-(S.min' hS.1.1).x) (-(S.min' hS.1.1).y) (-(S.min' hS.1.1).z) = S.min' hS.1.1 := by
          rw [← hmin]; congr 1
        have hx := congrArg Brick.x h2
        have hy := congrArg Brick.y h2
        have hz := congrArg Brick.z h2
        simp only [Brick.translate] at hx hy hz; omega
      apply Prod.ext
      · dsimp only
        rw [hm_tr, Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := S)]
        apply Finset.image_congr; intro u _
        simp only [Function.comp_apply, Brick.translate, hmS_zero.1, hmS_zero.2.1, hmS_zero.2.2]
        ext <;> simp
      · dsimp only
        rw [hm_tr]
        simp only [Brick.translate, hmS_zero.1, hmS_zero.2.1, hmS_zero.2.2]
        ext <;> simp
  · -- Weight preserved: `nonArtic (insert (toR p).2 (toR p).1) = nonArtic p.1`!
    intro ⟨B, b⟩ hp
    simp only [Lset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp
    obtain ⟨B', _, b', ⟨hbB, hvEr⟩, hBeq, hbeq⟩ := hp
    rcases hBeq.symm with rfl; rcases hbeq.symm with rfl
    have hEr_ne : (B.erase b).Nonempty := hvEr.1
    set m := (B.erase b).min' hEr_ne
    simp only [toR, hEr_ne, ↓reduceDIte]
    have hIns : insert (b.translate (-m.x) (-m.y) (-m.z)) ((B.erase b).image (Brick.translate (-m.x) (-m.y) (-m.z))) =
        B.image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
      rw [← Finset.image_insert, Finset.insert_erase hbB]
    rw [hIns, nonArtic_translate]

/-- `extWeight K P` is invariant under `d4z2Norm g` whenever `P` is invariant under translations & `d4z2`! -/
lemma extWeight_d4z2Norm (K : ℕ) (P : Finset Brick → Prop) [DecidablePred P]
    (hP_tr : ∀ dx dy dz B, P (B.image (Brick.translate dx dy dz)) ↔ P B)
    (hP_d4 : ∀ g B, P (B.image (d4z2 g)) ↔ P B)
    (g : Fin 16) (S : Finset Brick) :
    extWeight K P (d4z2Norm g S) = extWeight K P S := by
  classical
  have htr : ∀ dx dy dz (A : Finset Brick), extWeight K P (A.image (Brick.translate dx dy dz)) = extWeight K P A := by
    intro dx dy dz A
    unfold extWeight
    have himg : extBricks (A.image (Brick.translate dx dy dz)) = (extBricks A).image (Brick.translate dx dy dz) := by
      ext y; simp only [mem_extBricks_iff, Finset.mem_image]
      constructor
      · rintro ⟨hy, hdisj, u, ⟨a, ha, rfl⟩, hadj⟩
        refine ⟨y.translate (-dx) (-dy) (-dz), ⟨?_, ?_, a, ha, ?_⟩, by ext <;> simp [Brick.translate]⟩
        · intro hmem; exact hy ⟨_, hmem, by ext <;> simp [Brick.translate]⟩
        · intro v hv
          have := hdisj (v.translate dx dy dz) ⟨v, hv, rfl⟩
          rw [← Brick.disjoint3D_translate dx dy dz]; simpa [Brick.translate] using this
        · rw [← Brick.adjacent_translate dx dy dz]; simpa [Brick.translate] using hadj
      · rintro ⟨b, ⟨hb, hdisj, a, ha, hadj⟩, rfl⟩
        refine ⟨fun ⟨v, hv, heq⟩ => hb (by rwa [Brick.translate_injective dx dy dz heq] at hv),
          fun u ⟨v, hv, huv⟩ => huv ▸ (Brick.disjoint3D_translate dx dy dz _ _).mpr (hdisj v hv),
          a.translate dx dy dz, ⟨a, ha, rfl⟩, (Brick.adjacent_translate dx dy dz _ _).mpr hadj⟩
    rw [himg, Finset.sum_image (fun a _ b _ h => Brick.translate_injective dx dy dz h)]
    apply Finset.sum_congr rfl; intro b _
    have h1 : insert (b.translate dx dy dz) (A.image (Brick.translate dx dy dz)) =
        (insert b A).image (Brick.translate dx dy dz) := (Finset.image_insert _ _ _).symm
    rw [h1, nonArtic_translate]
    have hiff := hP_tr dx dy dz (insert b A)
    by_cases h : P (insert b A)
    · simp only [h, hiff.mpr h, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  have hd4 : extWeight K P (S.image (d4z2 g)) = extWeight K P S := by
    unfold extWeight
    have himg : extBricks (S.image (d4z2 g)) = (extBricks S).image (d4z2 g) := by
      ext y; simp only [mem_extBricks_iff, Finset.mem_image]
      constructor
      · rintro ⟨hy, hdisj, u, ⟨a, ha, rfl⟩, hadj⟩
        obtain ⟨b, rfl⟩ := d4z2_surjective g y
        refine ⟨b, ⟨fun hb => hy ⟨b, hb, rfl⟩,
          fun v hv => (d4z2_disjoint3D g b v).mp (hdisj _ ⟨v, hv, rfl⟩),
          a, ha, (d4z2_adjacent g a b).mp hadj⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hdisj, a, ha, hadj⟩, rfl⟩
        refine ⟨fun ⟨v, hv, heq⟩ => hb (by rwa [d4z2_injective g heq] at hv),
          fun u ⟨v, hv, huv⟩ => huv ▸ (d4z2_disjoint3D g b v).mpr (hdisj v hv),
          d4z2 g a, ⟨a, ha, rfl⟩, (d4z2_adjacent g a b).mpr hadj⟩
    rw [himg, Finset.sum_image (fun a _ b _ h => d4z2_injective g h)]
    apply Finset.sum_congr rfl; intro b _
    have h1 : insert (d4z2 g b) (S.image (d4z2 g)) =
        (insert b S).image (d4z2 g) := (Finset.image_insert _ _ _).symm
    rw [h1, nonArtic_d4z2]
    have hiff := hP_d4 g (insert b S)
    by_cases h : P (insert b S)
    · simp only [h, hiff.mpr h, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  unfold d4z2Norm
  by_cases hS : S.Nonempty
  · have hSi : (S.image (d4z2 g)).Nonempty := hS.image _
    unfold transNorm; simp only [hSi, ↓reduceDIte]
    rw [htr, hd4]
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hSe; simp [transNorm, extWeight, extBricks]

/-! ### Part 4: Computable `List Brick` Mirror for Blazing-Fast `decide +kernel` Verification -/

def overlapXYBool (a b : Brick) : Bool :=
  decide (a.x < b.x + b.lx) && decide (b.x < a.x + a.lx) &&
  decide (a.y < b.y + b.ly) && decide (b.y < a.y + a.ly)

def disj3DBool (a b : Brick) : Bool :=
  !(a.z == b.z) || !overlapXYBool a b

def adjBool (a b : Brick) : Bool :=
  (a.z == b.z + 1 || b.z == a.z + 1) && overlapXYBool a b

private lemma overlapXYBool_eq (a b : Brick) : overlapXYBool a b = true ↔ Brick.overlapXY a b := by
  unfold overlapXYBool Brick.overlapXY; simp [and_assoc]

private lemma disj3DBool_eq (a b : Brick) : disj3DBool a b = true ↔ Brick.disjoint3D a b := by
  unfold disj3DBool Brick.disjoint3D
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, beq_iff_eq, overlapXYBool_eq]

private lemma adjBool_eq (a b : Brick) : adjBool a b = true ↔ Brick.adjacent a b := by
  unfold adjBool Brick.adjacent
  rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, overlapXYBool_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

def insertSortedB (b : Brick) : List Brick → List Brick
  | [] => [b]
  | h :: t => if brickLtB b h then b :: h :: t else if b == h then h :: t else h :: insertSortedB b t

def sortDedupB : List Brick → List Brick
  | [] => []
  | h :: t => insertSortedB h (sortDedupB t)

def transNormL (L : List Brick) : List Brick :=
  match sortDedupB L with
  | [] => []
  | m :: rest => (m :: rest).map (Brick.translate (-m.x) (-m.y) (-m.z))

def d4z2NormL (g : Fin 16) (L : List Brick) : List Brick :=
  transNormL (L.map (d4z2 g))

def rot180NormL (L : List Brick) : List Brick :=
  transNormL (L.map (fun b => Brick.rot90 (Brick.rot90 b)))

def isFix2L (L : List Brick) : Bool :=
  rot180NormL L == transNormL L

def adjNeighborsL (b : Brick) : List Brick :=
  ([-1, 1] : List ℤ).flatMap fun dz =>
  ([false, true] : List Bool).flatMap fun o2 =>
  let lx2 : ℤ := if o2 then 2 else 4
  let ly2 : ℤ := if o2 then 4 else 2
  let dxs : List ℤ := (List.range (b.lx + lx2 - 1).toNat).map fun i => (i : ℤ) - (lx2 - 1)
  let dys : List ℤ := (List.range (b.ly + ly2 - 1).toNat).map fun i => (i : ℤ) - (ly2 - 1)
  dxs.flatMap fun dx => dys.map fun dy => ⟨b.x + dx, b.y + dy, b.z + dz, o2⟩

def mergeDedupBAux : ℕ → List Brick → List Brick → List Brick
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => sortDedupB (xs ++ ys)
  | fuel + 1, x :: xs, y :: ys =>
    if brickLtB x y then x :: mergeDedupBAux fuel xs (y :: ys)
    else if x == y then x :: mergeDedupBAux fuel xs ys
    else y :: mergeDedupBAux fuel (x :: xs) ys

def mergeDedupB (xs ys : List Brick) : List Brick :=
  mergeDedupBAux (xs.length + ys.length) xs ys

def mergePairsB : List (List Brick) → List (List Brick)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeDedupB x y :: mergePairsB rest

def mergeAllB : ℕ → List (List Brick) → List Brick
  | _, [] => []
  | _, [x] => x
  | 0, xs => sortDedupB xs.flatten
  | fuel + 1, xs => mergeAllB fuel (mergePairsB xs)

def fastDedupB (L : List Brick) : List Brick :=
  mergeAllB 12 (L.map fun b => [b])

def extBricksL (S : List Brick) : List Brick :=
  fastDedupB ((S.flatMap adjNeighborsL).filter (fun b => !(S.contains b) && S.all (fun u => disj3DBool b u)))

/-- BFS connectivity check on a small list of bricks (`≤ 4`). -/
def isConnL (L : List Brick) : Bool :=
  match L with
  | [] => false
  | hd :: _ =>
    let step (vis : List Brick) : List Brick :=
      L.filter (fun b => vis.contains b || vis.any (fun u => adjBool u b))
    let v1 := step [hd]
    let v2 := step v1
    let v3 := step v2
    L.all (fun b => v3.contains b)

def isValidL (L : List Brick) : Bool :=
  !L.isEmpty &&
  L.all (fun a => L.all (fun b => a == b || disj3DBool a b)) &&
  isConnL L

def nonArticL (L : List Brick) : ℕ :=
  (L.filter (fun b => isConnL (L.erase b))).length

def extWeightL (K : ℕ) (onlyFix2 : Bool) (S : List Brick) : ℕ :=
  (extBricksL S).foldl (fun acc b =>
    let B := b :: S
    if !onlyFix2 || isFix2L B then acc + K / nonArticL B else acc) 0

/-- Single-pass pair `(extWeightL K false S, extWeightL K true S)` (2× faster, 2× less RAM). -/
def extWeightPairL (K : ℕ) (S : List Brick) : ℕ × ℕ :=
  (extBricksL S).foldl (fun acc b =>
    let B := b :: S
    let w := K / nonArticL B
    if isFix2L B then (acc.1 + w, acc.2 + w) else (acc.1 + w, acc.2)) (0, 0)

lemma extWeightPairL_eq (K : ℕ) (S : List Brick) :
    extWeightPairL K S = (extWeightL K false S, extWeightL K true S) := by
  unfold extWeightPairL extWeightL
  have hgen : ∀ (L : List Brick) (a1 a2 : ℕ),
      L.foldl (fun acc b =>
        let B := b :: S; let w := K / nonArticL B
        if isFix2L B then (acc.1 + w, acc.2 + w) else (acc.1 + w, acc.2)) (a1, a2) =
      (L.foldl (fun acc b => let B := b :: S; if !false || isFix2L B then acc + K / nonArticL B else acc) a1,
       L.foldl (fun acc b => let B := b :: S; if !true || isFix2L B then acc + K / nonArticL B else acc) a2) := by
    intro L; induction L with
    | nil => intro a1 a2; rfl
    | cons b t ih =>
      intro a1 a2
      simp only [List.foldl_cons, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.not_true, Bool.false_or]
      cases h : isFix2L (b :: S) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ih _ _
  exact hgen (extBricksL S) 0 0

def lexLtListB : List Brick → List Brick → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: t1, b :: t2 => brickLtB a b || (a == b && lexLtListB t1 t2)

def canonD4Z2L (L : List Brick) : List Brick :=
  (List.finRange 16).foldl (fun best g =>
    let cand := d4z2NormL g L
    if lexLtListB cand best then cand else best) (transNormL L)

def orbitSizeL (L : List Brick) : ℕ :=
  ((List.finRange 16).map (fun g => d4z2NormL g L)).dedup.length

def sumOrbExtPairL (K : ℕ) (L : List (List Brick)) : ℕ × ℕ × ℕ :=
  L.foldl (fun acc S =>
    let o := orbitSizeL S
    let p := extWeightPairL K S
    (acc.1 + o, acc.2.1 + o * p.1, acc.2.2 + o * p.2)) (0, 0, 0)

lemma sumOrbExtPairL_eq (K : ℕ) (L : List (List Brick)) :
    sumOrbExtPairL K L =
      ((L.map orbitSizeL).sum,
       (L.map (fun S => orbitSizeL S * extWeightL K false S)).sum,
       (L.map (fun S => orbitSizeL S * extWeightL K true S)).sum) := by
  unfold sumOrbExtPairL
  have hgen : ∀ (xs : List (List Brick)) (a0 a1 a2 : ℕ),
      xs.foldl (fun acc S =>
        let o := orbitSizeL S; let p := extWeightPairL K S
        (acc.1 + o, acc.2.1 + o * p.1, acc.2.2 + o * p.2)) (a0, a1, a2) =
      (a0 + (xs.map orbitSizeL).sum,
       a1 + (xs.map (fun S => orbitSizeL S * extWeightL K false S)).sum,
       a2 + (xs.map (fun S => orbitSizeL S * extWeightL K true S)).sum) := by
    intro xs; induction xs with
    | nil => intro a0 a1 a2; simp
    | cons S t ih =>
      intro a0 a1 a2
      rw [List.foldl_cons]
      dsimp only
      rw [ih, extWeightPairL_eq]
      simp only [List.map_cons, List.sum_cons]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  simpa using hgen L 0 0 0

-- Bridge lemmas from `List Brick` to `Finset Brick`
private lemma mem_insertSortedB (b : Brick) (L : List Brick) (x : Brick) :
    x ∈ insertSortedB b L ↔ x = b ∨ x ∈ L := by
  induction L with
  | nil => simp [insertSortedB]
  | cons h t ih =>
    unfold insertSortedB
    split_ifs with h1 h2
    · simp
    · simp only [beq_iff_eq] at h2; subst h2; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_sortDedupB (L : List Brick) (x : Brick) : x ∈ sortDedupB L ↔ x ∈ L := by
  induction L with
  | nil => simp [sortDedupB]
  | cons h t ih => simp [sortDedupB, mem_insertSortedB, ih]

private lemma sortDedupB_toFinset (L : List Brick) : (sortDedupB L).toFinset = L.toFinset := by
  ext x; simp [mem_sortDedupB]

private lemma insertSortedB_sorted_nodup {L : List Brick} (hs : L.Pairwise (· < ·)) (b : Brick) :
    (insertSortedB b L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [insertSortedB]
  | cons h t ih =>
    unfold insertSortedB
    rw [List.pairwise_cons] at hs
    split_ifs with h1 h2
    · rw [brickLtB_eq_true] at h1
      rw [List.pairwise_cons]; exact ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxt; exact h1; exact lt_trans h1 (hs.1 x hxt),
        List.pairwise_cons.mpr hs⟩
    · exact List.pairwise_cons.mpr hs
    · rw [List.pairwise_cons]
      have hhb : h < b := by
        have hne : b ≠ h := by simp only [beq_iff_eq] at h2; exact h2
        have hnlt : ¬(b < h) := fun hlt => h1 ((brickLtB_eq_true b h).mpr hlt)
        exact lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne)
      refine ⟨fun x hx => ?_, ih hs.2⟩
      rcases (mem_insertSortedB b t x).mp hx with rfl | hxt
      · exact hhb
      · exact hs.1 x hxt

private lemma sortDedupB_pairwise (L : List Brick) : (sortDedupB L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [sortDedupB]
  | cons h t ih => exact insertSortedB_sorted_nodup ih h

private lemma sortDedupB_nodup (L : List Brick) : (sortDedupB L).Nodup :=
  (sortDedupB_pairwise L).imp (fun h => ne_of_lt h)

private lemma transNormL_toFinset (L : List Brick) : (transNormL L).toFinset = transNorm L.toFinset := by
  unfold transNormL
  have hpw := sortDedupB_pairwise L
  cases hs : sortDedupB L with
  | nil =>
    have hL : L.toFinset = ∅ := by rw [← sortDedupB_toFinset, hs]; rfl
    rw [hL]; simp [transNorm]
  | cons m rest =>
    rw [hs] at hpw
    have hne : L.toFinset.Nonempty := by
      rw [← sortDedupB_toFinset, hs]; exact ⟨m, by simp⟩
    have hmin : L.toFinset.min' hne = m := by
      apply le_antisymm
      · exact Finset.min'_le _ m (by rw [← sortDedupB_toFinset, hs]; simp)
      · apply Finset.le_min'; intro y hy
        rw [← sortDedupB_toFinset, hs, List.mem_toFinset, List.mem_cons] at hy
        rcases hy with rfl | hyr
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw).1 y hyr)
    unfold transNorm; simp only [hne, ↓reduceDIte, hmin]
    rw [toFinset_map_eq, ← hs, sortDedupB_toFinset]


private lemma mem_mergeDedupBAux (fuel : ℕ) (xs ys : List Brick) (x : Brick) :
    x ∈ mergeDedupBAux fuel xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp [mergeDedupBAux]
    | cons a xs =>
      cases ys with
      | nil => simp [mergeDedupBAux]
      | cons b ys => simp [mergeDedupBAux, mem_sortDedupB]; tauto
  | succ f ih =>
    cases xs with
    | nil => simp [mergeDedupBAux]
    | cons a xs =>
      cases ys with
      | nil => simp [mergeDedupBAux]
      | cons b ys =>
        unfold mergeDedupBAux
        split_ifs with hlt heq
        · simp only [List.mem_cons, ih]; tauto
        · simp only [beq_iff_eq] at heq; subst heq; simp only [List.mem_cons, ih]; tauto
        · simp only [List.mem_cons, ih]; tauto

private lemma mem_mergeDedupB (xs ys : List Brick) (x : Brick) :
    x ∈ mergeDedupB xs ys ↔ x ∈ xs ∨ x ∈ ys := mem_mergeDedupBAux _ xs ys x

private lemma pairwise_mergeDedupBAux (fuel : ℕ) {xs ys : List Brick}
    (hx : xs.Pairwise (fun a b => brickLtB a b = true))
    (hy : ys.Pairwise (fun a b => brickLtB a b = true)) :
    (mergeDedupBAux fuel xs ys).Pairwise (fun a b => brickLtB a b = true) := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs with
    | nil => exact hy
    | cons a xs =>
      cases ys with
      | nil => exact hx
      | cons b ys => exact (sortDedupB_pairwise _).imp (fun h => (brickLtB_eq_true _ _).mpr h)
  | succ f ih =>
    cases xs with
    | nil => exact hy
    | cons a xs =>
      cases ys with
      | nil => exact hx
      | cons b ys =>
        unfold mergeDedupBAux
        split_ifs with hlt heq
        · rw [List.pairwise_cons] at hx ⊢
          refine ⟨fun z hz => ?_, ih hx.2 hy⟩
          rcases (mem_mergeDedupBAux f xs (b :: ys) z).mp hz with h1 | h2
          · exact hx.1 z h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact hlt
            · exact (brickLtB_eq_true a z).mpr (lt_trans ((brickLtB_eq_true a b).mp hlt) ((brickLtB_eq_true b z).mp ((List.pairwise_cons.mp hy).1 z h2')))
        · simp only [beq_iff_eq] at heq; subst heq
          rw [List.pairwise_cons] at hx hy ⊢
          refine ⟨fun z hz => ?_, ih hx.2 hy.2⟩
          rcases (mem_mergeDedupBAux f xs ys z).mp hz with h1 | h2
          · exact hx.1 z h1
          · exact hy.1 z h2
        · have hba : brickLtB b a = true := by
            rcases lt_trichotomy a b with h1 | h2 | h3
            · exact absurd ((brickLtB_eq_true a b).mpr h1) hlt
            · exact absurd (beq_iff_eq.mpr h2) heq
            · exact (brickLtB_eq_true b a).mpr h3
          rw [List.pairwise_cons] at hy ⊢
          refine ⟨fun z hz => ?_, ih hx hy.2⟩
          rcases (mem_mergeDedupBAux f (a :: xs) ys z).mp hz with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact hba
            · exact (brickLtB_eq_true b z).mpr (lt_trans ((brickLtB_eq_true b a).mp hba) ((brickLtB_eq_true a z).mp ((List.pairwise_cons.mp hx).1 z h1')))
          · exact hy.1 z h2

private lemma pairwise_mergeDedupB {xs ys : List Brick}
    (hx : xs.Pairwise (fun a b => brickLtB a b = true))
    (hy : ys.Pairwise (fun a b => brickLtB a b = true)) :
    (mergeDedupB xs ys).Pairwise (fun a b => brickLtB a b = true) :=
  pairwise_mergeDedupBAux _ hx hy

private lemma mem_mergePairsB (xss : List (List Brick)) (x : Brick) :
    (∃ xs ∈ mergePairsB xss, x ∈ xs) ↔ (∃ xs ∈ xss, x ∈ xs) := by
  fun_induction mergePairsB xss with
  | case1 => simp
  | case2 a => simp
  | case3 a b rest ih =>
    simp only [List.mem_cons, exists_eq_or_imp, mem_mergeDedupB, ih]
    tauto

private lemma pairwise_mergePairsB {xss : List (List Brick)}
    (h : ∀ xs ∈ xss, xs.Pairwise (fun a b => brickLtB a b = true)) :
    ∀ xs ∈ mergePairsB xss, xs.Pairwise (fun a b => brickLtB a b = true) := by
  fun_induction mergePairsB xss with
  | case1 => intro xs hxs; simp at hxs
  | case2 a => exact h
  | case3 a b rest ih =>
    intro xs hxs
    rcases List.mem_cons.mp hxs with rfl | hrest
    · exact pairwise_mergeDedupB (h a (by simp)) (h b (by simp))
    · exact ih (fun ys hys => h ys (by simp [hys])) xs hrest

private lemma mem_mergeAllB (fuel : ℕ) (xss : List (List Brick)) (x : Brick) :
    x ∈ mergeAllB fuel xss ↔ ∃ xs ∈ xss, x ∈ xs := by
  induction fuel generalizing xss with
  | zero =>
    cases xss with
    | nil => simp [mergeAllB]
    | cons a t =>
      cases t with
      | nil => simp [mergeAllB]
      | cons b t' => simp [mergeAllB, mem_sortDedupB]
  | succ f ih =>
    cases xss with
    | nil => simp [mergeAllB]
    | cons a t =>
      cases t with
      | nil => simp [mergeAllB]
      | cons b t' =>
        simp only [mergeAllB]
        rw [ih, mem_mergePairsB]

private lemma pairwise_mergeAllB (fuel : ℕ) {xss : List (List Brick)}
    (h : ∀ xs ∈ xss, xs.Pairwise (fun a b => brickLtB a b = true)) :
    (mergeAllB fuel xss).Pairwise (fun a b => brickLtB a b = true) := by
  induction fuel generalizing xss with
  | zero =>
    cases xss with
    | nil => simp [mergeAllB]
    | cons a t =>
      cases t with
      | nil => exact h a (by simp)
      | cons b t' => exact (sortDedupB_pairwise _).imp (fun h => (brickLtB_eq_true _ _).mpr h)
  | succ f ih =>
    cases xss with
    | nil => simp [mergeAllB]
    | cons a t =>
      cases t with
      | nil => exact h a (by simp)
      | cons b t' => exact ih (pairwise_mergePairsB h)

private lemma fastDedupB_toFinset (L : List Brick) : (fastDedupB L).toFinset = L.toFinset := by
  ext x; simp [fastDedupB, mem_mergeAllB]

private lemma fastDedupB_nodup (L : List Brick) : (fastDedupB L).Nodup :=
  (pairwise_mergeAllB 12 (fun xs hxs => by
    rcases List.mem_map.mp hxs with ⟨b, _, rfl⟩; simp)).imp (fun h heq => by
    subst heq; exact lt_irrefl _ ((brickLtB_eq_true _ _).mp h))

private lemma transNormL_pairwise (L : List Brick) : (transNormL L).Pairwise (· < ·) := by
  unfold transNormL
  have hpw := sortDedupB_pairwise L
  cases hs : sortDedupB L with
  | nil => simp
  | cons m rest =>
    rw [hs] at hpw
    exact hpw.map _ (fun a b hab => (brick_lt_translate_iff _ _ _ a b).mpr hab)

private lemma eq_of_pairwise_toFinset_eq {L₁ L₂ : List Brick}
    (h1 : L₁.Pairwise (· < ·)) (h2 : L₂.Pairwise (· < ·)) (heq : L₁.toFinset = L₂.toFinset) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b t =>
      have : b ∈ ([] : List Brick).toFinset := by rw [heq]; simp
      simp at this
  | cons a t1 ih =>
    cases L₂ with
    | nil =>
      have : a ∈ ([] : List Brick).toFinset := by rw [← heq]; simp
      simp at this
    | cons b t2 =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha : a ∈ (b :: t2).toFinset := by rw [← heq]; simp
        have hb : b ∈ (a :: t1).toFinset := by rw [heq]; simp
        simp only [List.mem_toFinset, List.mem_cons] at ha hb
        rcases ha with rfl | hat <;> rcases hb with hb0 | hbt
        · rfl
        · rfl
        · exact hb0.symm
        · exfalso; exact lt_asymm (h2.1 a hat) (h1.1 b hbt)
      subst hab; congr 1
      apply ih h1.2 h2.2
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [List.mem_toFinset, List.mem_cons] at hx ⊢
      constructor
      · intro hxt1
        have hne : x ≠ a := ne_of_gt (h1.1 x hxt1)
        rcases hx.mp (Or.inr hxt1) with rfl | hxt2; exact absurd rfl hne; exact hxt2
      · intro hxt2
        have hne : x ≠ a := ne_of_gt (h2.1 x hxt2)
        rcases hx.mpr (Or.inr hxt2) with rfl | hxt1; exact absurd rfl hne; exact hxt1

private lemma d4z2NormL_toFinset (g : Fin 16) (L : List Brick) :
    (d4z2NormL g L).toFinset = d4z2Norm g L.toFinset := by
  unfold d4z2NormL d4z2Norm
  rw [transNormL_toFinset, toFinset_map_eq]

private lemma isFix2L_iff (L : List Brick) :
    isFix2L L = true ↔ actC4 2 L.toFinset = transNorm L.toFinset := by
  unfold isFix2L rot180NormL actC4
  rw [beq_iff_eq]
  constructor
  · intro h
    have htf := congrArg List.toFinset h
    rw [transNormL_toFinset, transNormL_toFinset, toFinset_map_eq] at htf
    have hf : (fun b : Brick => b.rot90.rot90) = Brick.rot90^[2] := funext fun _ => rfl
    rwa [hf] at htf
  · intro h
    apply eq_of_pairwise_toFinset_eq (transNormL_pairwise _) (transNormL_pairwise _)
    rw [transNormL_toFinset, transNormL_toFinset, toFinset_map_eq]
    have hf : (fun b : Brick => b.rot90.rot90) = Brick.rot90^[2] := funext fun _ => rfl
    rwa [hf]

private lemma adjNeighborsL_toFinset (b : Brick) : (adjNeighborsL b).toFinset = adjNeighbors b := by
  ext x
  rw [List.mem_toFinset, mem_adjNeighbors_iff]
  simp only [adjNeighborsL, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨dz, hdz, o2, _, dx, ⟨i, hi, rfl⟩, dy, ⟨j, hj, rfl⟩, rfl⟩
    simp at hi hj
    rcases hi with ⟨i', hi', rfl⟩; rcases hj with ⟨j', hj', rfl⟩
    refine ⟨?_, ?_⟩
    · dsimp only; rcases hdz with rfl | rfl <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    · simp only [Brick.overlapXY, Brick.lx, Brick.ly] at hi' hj' ⊢
      cases hb : b.orient <;> cases o2 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hi' hj' ⊢ <;> omega
  · rintro ⟨hz, hx1, hx2, hy1, hy2⟩
    refine ⟨x.z - b.z, by rcases hz with h | h <;> [right; left] <;> omega,
      x.orient, by cases x.orient <;> simp,
      x.x - b.x, ⟨((x.x - b.x + ((if x.orient then 2 else 4) - 1)).toNat : ℤ), ?_, ?_⟩,
      x.y - b.y, ⟨((x.y - b.y + ((if x.orient then 4 else 2) - 1)).toNat : ℤ), ?_, ?_⟩, ?_⟩
    · simp; refine ⟨(x.x - b.x + ((if x.orient then 2 else 4) - 1)).toNat, ?_, ?_⟩
      · cases hb : b.orient <;> cases hx : x.orient <;> simp only [Brick.lx, hb, hx, ↓reduceIte, Bool.false_eq_true] at hx1 hx2 ⊢ <;> omega
      · cases hb : b.orient <;> cases hx : x.orient <;> simp only [Brick.lx, hb, hx, ↓reduceIte, Bool.false_eq_true] at hx1 hx2 ⊢ <;> omega
    · cases hb : b.orient <;> cases hx : x.orient <;> simp only [Brick.lx, hb, hx, ↓reduceIte, Bool.false_eq_true] at hx1 hx2 ⊢ <;> omega
    · simp; refine ⟨(x.y - b.y + ((if x.orient then 4 else 2) - 1)).toNat, ?_, ?_⟩
      · cases hb : b.orient <;> cases hx : x.orient <;> simp only [Brick.ly, hb, hx, ↓reduceIte, Bool.false_eq_true] at hy1 hy2 ⊢ <;> omega
      · cases hb : b.orient <;> cases hx : x.orient <;> simp only [Brick.ly, hb, hx, ↓reduceIte, Bool.false_eq_true] at hy1 hy2 ⊢ <;> omega
    · cases hb : b.orient <;> cases hx : x.orient <;> simp only [Brick.ly, hb, hx, ↓reduceIte, Bool.false_eq_true] at hy1 hy2 ⊢ <;> omega
    · rcases x with ⟨xx, xy, xz, xo⟩; simp

private lemma extBricksL_toFinset (S : List Brick) : (extBricksL S).toFinset = extBricks S.toFinset := by
  ext b
  rw [extBricksL, fastDedupB_toFinset, List.mem_toFinset, List.mem_filter, mem_extBricks_iff]
  simp only [List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true, disj3DBool_eq, List.mem_toFinset]
  constructor
  · rintro ⟨⟨u, hu, hbu⟩, hbS, hdisj⟩
    refine ⟨hbS, hdisj, u, hu, (mem_adjNeighbors_iff u b).mp (by rw [← adjNeighborsL_toFinset]; exact List.mem_toFinset.mpr hbu)⟩
  · rintro ⟨hbS, hdisj, u, hu, hadj⟩
    refine ⟨⟨u, hu, List.mem_toFinset.mp (by rw [adjNeighborsL_toFinset]; exact (mem_adjNeighbors_iff u b).mpr hadj)⟩, hbS, hdisj⟩

private lemma isConnL_iff {L : List Brick} (hlen : L.length ≤ 4) :
    isConnL L = true ↔
      L.toFinset.Nonempty ∧
      ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset,
        Relation.ReflTransGen (fun u v => u ∈ L.toFinset ∧ v ∈ L.toFinset ∧ Brick.adjacent u v) a b := by
  cases L with
  | nil => simp [isConnL]
  | cons hd tl =>
    let B := (hd :: tl).toFinset
    let step (vis : List Brick) : List Brick :=
      (hd :: tl).filter (fun b => vis.contains b || vis.any (fun u => adjBool u b))
    have hstep_mem : ∀ vis b, b ∈ step vis ↔ b ∈ B ∧ (b ∈ vis ∨ ∃ u ∈ vis, Brick.adjacent u b) := by
      intro vis b
      simp [step, B, List.mem_filter, List.contains_eq_mem, List.any_eq_true, adjBool_eq]
    have hreach : ∀ (k : ℕ) vis, (∀ u ∈ vis, u ∈ B ∧ Relation.ReflTransGen (fun p q => p ∈ B ∧ q ∈ B ∧ Brick.adjacent p q) hd u) →
        ∀ u ∈ step vis, u ∈ B ∧ Relation.ReflTransGen (fun p q => p ∈ B ∧ q ∈ B ∧ Brick.adjacent p q) hd u := by
      intro _ vis hvis u hu
      rw [hstep_mem] at hu
      rcases hu with ⟨huB, h1 | ⟨w, hw, hadj⟩⟩
      · exact hvis u h1
      · exact ⟨huB, Relation.ReflTransGen.tail (hvis w hw).2 ⟨(hvis w hw).1, huB, hadj⟩⟩
    have hsym : ∀ u v,
        Relation.ReflTransGen (fun p q => p ∈ B ∧ q ∈ B ∧ Brick.adjacent p q) u v →
        Relation.ReflTransGen (fun p q => p ∈ B ∧ q ∈ B ∧ Brick.adjacent p q) v u := by
      intro u v h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, Brick.adjacent_symm hs.2.2⟩ ih
    unfold isConnL; dsimp only
    simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro hall
      have h0 : ∀ u ∈ ([hd] : List Brick), u ∈ B ∧ Relation.ReflTransGen (fun p q => p ∈ B ∧ q ∈ B ∧ Brick.adjacent p q) hd u := by
        intro u hu; simp at hu; subst hu; exact ⟨by simp [B], Relation.ReflTransGen.refl⟩
      have h3 := hreach 3 _ (hreach 2 _ (hreach 1 _ h0))
      refine ⟨⟨hd, by simp⟩, fun a ha b hb => ?_⟩
      have ha3 := h3 a (hall a (List.mem_toFinset.mp ha))
      have hb3 := h3 b (hall b (List.mem_toFinset.mp hb))
      exact Relation.ReflTransGen.trans (hsym hd a ha3.2) hb3.2
    · rintro ⟨_, hconn⟩
      -- Any connected graph on ≤ 4 vertices has diameter ≤ 3!
      let v1 := step [hd]; let v2 := step v1; let v3 := step v2
      have hsub01 : ∀ x ∈ ([hd] : List Brick), x ∈ v1 := fun x hx => by
        have hxh : x = hd := List.mem_singleton.mp hx
        rw [hxh]; exact (hstep_mem [hd] hd).mpr ⟨by simp [B], Or.inl (by simp)⟩
      have hsub12 : ∀ x ∈ v1, x ∈ v2 := fun x hx =>
        (hstep_mem v1 x).mpr ⟨((hstep_mem [hd] x).mp hx).1, Or.inl hx⟩
      have hsub23 : ∀ x ∈ v2, x ∈ v3 := fun x hx =>
        (hstep_mem v2 x).mpr ⟨((hstep_mem v1 x).mp hx).1, Or.inl hx⟩
      have hfix : ∀ s, (∀ x ∈ s, x ∈ B) → hd ∈ s → (∀ x ∈ step s, x ∈ s) → ∀ b ∈ hd :: tl, b ∈ s := by
        intro s _ hhds hcl b hb
        have hp := hconn hd (by simp) b (List.mem_toFinset.mpr hb)
        clear hb
        induction hp with
        | refl => exact hhds
        | @tail c d _ hcd ih => exact hcl d ((hstep_mem s d).mpr ⟨hcd.2.1, Or.inr ⟨c, ih, hcd.2.2⟩⟩)
      -- By cardinality pigeonhole on subsets of `B` (`B.card ≤ 4`), one of `[hd], v1, v2, v3` is closed under `step`!
      have hBcard : B.card ≤ 4 := le_trans (List.toFinset_card_le _) hlen
      have hstep_sub : ∀ s, (step s).toFinset ⊆ B := fun s x hx => ((hstep_mem s x).mp (List.mem_toFinset.mp hx)).1
      by_cases h1 : ∀ x ∈ v1, x ∈ ([hd] : List Brick)
      · intro b hb; exact hsub23 b (hsub12 b (hsub01 b (hfix [hd] (by intro x hx; simp at hx; subst hx; simp [B]) (by simp) h1 b hb)))
      · by_cases h2 : ∀ x ∈ v2, x ∈ v1
        · intro b hb; exact hsub23 b (hsub12 b (hfix v1 (fun x hx => ((hstep_mem _ x).mp hx).1) (hsub01 hd (by simp)) h2 b hb))
        · by_cases h3 : ∀ x ∈ v3, x ∈ v2
          · intro b hb; exact hsub23 b (hfix v2 (fun x hx => ((hstep_mem _ x).mp hx).1) (hsub12 hd (hsub01 hd (by simp))) h3 b hb)
          · -- Strictly increasing chain `{hd} ⊂ v1.toFinset ⊂ v2.toFinset ⊂ v3.toFinset ⊆ B` ⇒ `v3.toFinset.card ≥ 4 ≥ B.card`, so `v3.toFinset = B`!
            push Not at h1 h2 h3
            obtain ⟨x1, hx1, hx1n⟩ := h1
            obtain ⟨x2, hx2, hx2n⟩ := h2
            obtain ⟨x3, hx3, hx3n⟩ := h3
            have hc1 : ({hd} : Finset Brick).card < v1.toFinset.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun x hx => List.mem_toFinset.mpr (hsub01 x (by simpa using hx)),
                 fun heq => hx1n (by
                   have hmem : x1 ∈ ({hd} : Finset Brick) := by rw [heq]; exact List.mem_toFinset.mpr hx1
                   exact List.mem_singleton.mpr (Finset.mem_singleton.mp hmem))⟩)
            have hc2 : v1.toFinset.card < v2.toFinset.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun x hx => List.mem_toFinset.mpr (hsub12 x (List.mem_toFinset.mp hx)),
                 fun heq => hx2n (List.mem_toFinset.mp (by rw [heq]; exact List.mem_toFinset.mpr hx2))⟩)
            have hc3 : v2.toFinset.card < v3.toFinset.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun x hx => List.mem_toFinset.mpr (hsub23 x (List.mem_toFinset.mp hx)),
                 fun heq => hx3n (List.mem_toFinset.mp (by rw [heq]; exact List.mem_toFinset.mpr hx3))⟩)
            have hv3_eq : v3.toFinset = B :=
              Finset.eq_of_subset_of_card_le (hstep_sub v2) (by simp at hc1; omega)
            intro b hb; change b ∈ v3; exact List.mem_toFinset.mp (by rw [hv3_eq]; exact List.mem_toFinset.mpr hb)

private lemma isValidL_iff {L : List Brick} (hlen : L.length ≤ 4) :
    isValidL L = true ↔ ValidBuilding L.toFinset := by
  unfold isValidL ValidBuilding
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, disj3DBool_eq, isConnL_iff hlen]
  constructor
  · rintro ⟨⟨_, hdisj⟩, hne, hconn⟩
    refine ⟨hne, fun a ha b hb hne => ?_, hconn⟩
    rcases hdisj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) with rfl | hd
    · exact absurd rfl hne
    · exact hd
  · rintro ⟨hne, hdisj, hconn⟩
    refine ⟨⟨?_, fun a ha b hb => ?_⟩, hne, hconn⟩
    · intro h; subst h; simp at hne
    · by_cases heq : a = b
      · left; exact heq
      · right; exact hdisj a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) heq

private lemma nonArticL_eq {L : List Brick} (hnod : L.Nodup) (hlen : L.length ≤ 4)
    (hdisj : ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset, a ≠ b → Brick.disjoint3D a b) :
    nonArticL L = nonArtic L.toFinset := by
  unfold nonArticL nonArtic
  rw [← List.toFinset_card_of_nodup (hnod.filter _)]
  congr 1
  ext b
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hbL, hc⟩
    have her_len : (L.erase b).length ≤ 4 := le_trans (List.length_erase_le) hlen
    have her_tf : (L.erase b).toFinset = L.toFinset.erase b := by
      ext x; simp [List.Nodup.mem_erase_iff hnod]
    have hconn := (isConnL_iff her_len).mp hc
    rw [her_tf] at hconn
    exact ⟨hbL, hconn.1, fun x hx y hy hne => hdisj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne, hconn.2⟩
  · rintro ⟨hbL, hv⟩
    have her_len : (L.erase b).length ≤ 4 := le_trans (List.length_erase_le) hlen
    have her_tf : (L.erase b).toFinset = L.toFinset.erase b := by
      ext x; simp [List.Nodup.mem_erase_iff hnod]
    refine ⟨hbL, (isConnL_iff her_len).mpr ?_⟩
    rw [her_tf]; exact ⟨hv.1, hv.2.2⟩

private lemma extWeightL_eq (K : ℕ) (onlyFix2 : Bool) {S : List Brick}
    (hnod : S.Nodup) (hlen : S.length ≤ 3) (hS : ValidBuilding S.toFinset) :
    extWeightL K onlyFix2 S =
      extWeight K (fun B => onlyFix2 = false ∨ actC4 2 B = transNorm B) S.toFinset := by
  classical
  unfold extWeightL extWeight
  have hfold : ∀ (L : List Brick) (acc : ℕ) (f : Brick → ℕ),
      L.foldl (fun a b => a + f b) acc = acc + (L.map f).sum := by
    intro L; induction L with
    | nil => intro acc f; simp
    | cons h t ih => intro acc f; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  let g (b : Brick) : ℕ := if !onlyFix2 || isFix2L (b :: S) then K / nonArticL (b :: S) else 0
  have hfold2 : (extBricksL S).foldl (fun acc b =>
      let B := b :: S
      if !onlyFix2 || isFix2L B then acc + K / nonArticL B else acc) 0 =
      (extBricksL S).foldl (fun acc b => acc + g b) 0 := by
    congr 1; funext acc b; dsimp [g]; split_ifs <;> simp
  rw [hfold2, hfold, zero_add]
  have hnod_ext : (extBricksL S).Nodup := fastDedupB_nodup _
  rw [← extBricksL_toFinset, ← List.sum_toFinset _ hnod_ext]
  apply Finset.sum_congr rfl
  intro b hb
  have hb_ext : b ∈ extBricks S.toFinset := by rwa [← extBricksL_toFinset]
  have hb_not : b ∉ S := by
    have := (mem_extBricks_iff S.toFinset b).mp hb_ext |>.1
    simpa using this
  have hvIns : ValidBuilding (insert b S.toFinset) := validBuilding_insert_of_ext hS hb_ext
  have hna : nonArticL (b :: S) = nonArtic (insert b S.toFinset) := by
    have h1 := nonArticL_eq (List.nodup_cons.mpr ⟨hb_not, hnod⟩) (by simp; omega)
      (by simpa [List.toFinset_cons] using hvIns.2.1)
    simpa [List.toFinset_cons] using h1
  dsimp [g]
  rw [hna]
  have hcond : (!onlyFix2 || isFix2L (b :: S)) = true ↔ (onlyFix2 = false ∨ actC4 2 (insert b S.toFinset) = transNorm (insert b S.toFinset)) := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', isFix2L_iff, List.toFinset_cons]
  by_cases h1 : (!onlyFix2 || isFix2L (b :: S)) = true
  · simp only [h1, hcond.mp h1, ↓reduceIte]
  · simp only [h1, mt hcond.mpr h1, ↓reduceIte, Bool.false_eq_true]

private lemma orbitSizeL_eq (L : List Brick) :
    orbitSizeL L = ((Finset.univ : Finset (Fin 16)).image (fun g => d4z2Norm g L.toFinset)).card := by
  unfold orbitSizeL
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  have hbij : ((List.finRange 16).map (fun g => d4z2NormL g L)).dedup.toFinset.image List.toFinset =
      (Finset.univ : Finset (Fin 16)).image (fun g => d4z2Norm g L.toFinset) := by
    ext X
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_dedup, List.mem_map,
      List.mem_finRange, true_and, Finset.mem_univ]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, (d4z2NormL_toFinset g L).symm⟩
    · rintro ⟨g, rfl⟩; exact ⟨d4z2NormL g L, ⟨g, rfl⟩, d4z2NormL_toFinset g L⟩
  rw [← hbij, Finset.card_image_of_injOn]
  intro A hA B hB heq
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_dedup, List.mem_map, List.mem_finRange, true_and] at hA hB
  obtain ⟨g1, rfl⟩ := hA; obtain ⟨g2, rfl⟩ := hB
  exact eq_of_pairwise_toFinset_eq (transNormL_pairwise _) (transNormL_pairwise _) heq

/-! ### Part 5: `D₄ × ℤ₂` Orbit Decomposition Theorem & `decide +kernel` Verification -/

private def d4z2Mul (a b : Fin 16) : Fin 16 :=
  let r1 := a.val % 4
  let m1 := (a.val / 4) % 2
  let f1 := a.val / 8
  let r2 := b.val % 4
  let m2 := (b.val / 4) % 2
  let f2 := b.val / 8
  let r3 := if m1 == 1 then (r1 + (4 - r2) % 4) % 4 else (r1 + r2) % 4
  let m3 := (m1 + m2) % 2
  let f3 := (f1 + f2) % 2
  ⟨r3 + 4 * m3 + 8 * f3, by dsimp only [r3, m3, f3]; split_ifs <;> omega⟩

private def d4z2Inv (a : Fin 16) : Fin 16 :=
  let r := a.val % 4
  let m := (a.val / 4) % 2
  let f := a.val / 8
  let r' := if m == 1 then r else (4 - r) % 4
  ⟨r' + 4 * m + 8 * f, by dsimp only [r', r, m, f]; split_ifs <;> omega⟩

private lemma rot90_reflX (x : Brick) : reflX (Brick.rot90 x) = Brick.rot90^[3] (reflX x) := by
  rcases x with ⟨px, py, pz, o⟩; cases o <;> simp [Brick.rot90, reflX, Brick.lx, Brick.ly, Function.iterate_succ_apply']

private lemma rot90_flipZ (x : Brick) : flipZ (Brick.rot90 x) = Brick.rot90 (flipZ x) := by
  rcases x with ⟨px, py, pz, o⟩; cases o <;> simp [Brick.rot90, flipZ, Brick.ly]

private lemma reflX_flipZ (x : Brick) : reflX (flipZ x) = flipZ (reflX x) := by
  rcases x with ⟨px, py, pz, o⟩; cases o <;> simp [reflX, flipZ, Brick.lx]

private lemma rot90_iter_reflX (k : ℕ) (x : Brick) :
    reflX (Brick.rot90^[k] x) = Brick.rot90^[(3 * k) % 4] (reflX x) := by
  have h4 : ∀ n c, Brick.rot90^[n % 4] c = Brick.rot90^[n] c := by
    intro n c
    have hmul : ∀ q u, Brick.rot90^[4 * q] u = u := by
      intro q; induction q with
      | zero => intro u; rfl
      | succ t ih => intro u; rw [show 4 * (t + 1) = 4 + 4 * t by ring, Function.iterate_add_apply, ih, Brick.rot90_four]
    conv_rhs => rw [← Nat.div_add_mod n 4, Function.iterate_add_apply, hmul]
  rw [h4]
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', rot90_reflX, ih, ← Function.iterate_add_apply]
    congr 1; ring

private lemma rot90_iter_flipZ (k : ℕ) (x : Brick) :
    flipZ (Brick.rot90^[k] x) = Brick.rot90^[k] (flipZ x) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', rot90_flipZ, ih]

private lemma d4z2_eq_iter (g : Fin 16) (x : Brick) :
    d4z2 g x = Brick.rot90^[g.val % 4] (reflX^[(g.val / 4) % 2] (flipZ^[g.val / 8] x)) := by
  unfold d4z2
  have hm : (g.val / 4) % 2 = 0 ∨ (g.val / 4) % 2 = 1 := by omega
  have hf : g.val / 8 = 0 ∨ g.val / 8 = 1 := by omega
  rcases hm with hm | hm <;> rcases hf with hf | hf <;>
    (have h8 : (g.val ≥ 8) ↔ g.val / 8 = 1 := by omega) <;>
    simp [hm, hf, h8]

private lemma d4z2_mul_apply (a b : Fin 16) (x : Brick) :
    d4z2 a (d4z2 b x) = d4z2 (d4z2Mul a b) x := by
  have h4 : ∀ n c, Brick.rot90^[n % 4] c = Brick.rot90^[n] c := by
    intro n c
    have hmul : ∀ q u, Brick.rot90^[4 * q] u = u := by
      intro q; induction q with
      | zero => intro u; rfl
      | succ t ih => intro u; rw [show 4 * (t + 1) = 4 + 4 * t by ring, Function.iterate_add_apply, ih, Brick.rot90_four]
    conv_rhs => rw [← Nat.div_add_mod n 4, Function.iterate_add_apply, hmul]
  have h2r : ∀ n c, reflX^[n % 2] c = reflX^[n] c := by
    intro n c
    have hmul : ∀ q u, reflX^[2 * q] u = u := by
      intro q; induction q with
      | zero => intro u; rfl
      | succ t ih => intro u; rw [show 2 * (t + 1) = 2 + 2 * t by ring, Function.iterate_add_apply, ih]; exact reflX_invol u
    conv_rhs => rw [← Nat.div_add_mod n 2, Function.iterate_add_apply, hmul]
  have h2f : ∀ n c, flipZ^[n % 2] c = flipZ^[n] c := by
    intro n c
    have hmul : ∀ q u, flipZ^[2 * q] u = u := by
      intro q; induction q with
      | zero => intro u; rfl
      | succ t ih => intro u; rw [show 2 * (t + 1) = 2 + 2 * t by ring, Function.iterate_add_apply, ih]; exact flipZ_invol u
    conv_rhs => rw [← Nat.div_add_mod n 2, Function.iterate_add_apply, hmul]
  rw [d4z2_eq_iter, d4z2_eq_iter, d4z2_eq_iter]
  -- Move flipZ^[a.val/8] past rot90 and reflX
  have hrf : ∀ m f c, flipZ^[f] (reflX^[m] c) = reflX^[m] (flipZ^[f] c) := by
    intro m f
    have h1 : ∀ f c, flipZ^[f] (reflX c) = reflX (flipZ^[f] c) := by
      intro f; induction f with
      | zero => intro c; rfl
      | succ t ih => intro c; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, reflX_flipZ]
    induction m with
    | zero => intro c; rfl
    | succ t ih => intro c; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ih]
  have hrotf : ∀ k f c, flipZ^[f] (Brick.rot90^[k] c) = Brick.rot90^[k] (flipZ^[f] c) := by
    intro k f; induction f with
    | zero => intro c; rfl
    | succ t ih => intro c; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rot90_iter_flipZ]
  rw [hrotf, hrf, ← Function.iterate_add_apply]
  have hm1 : (a.val / 4) % 2 = 0 ∨ (a.val / 4) % 2 = 1 := by omega
  rcases hm1 with hm1 | hm1
  · rw [hm1, Function.iterate_zero_apply, ← Function.iterate_add_apply]
    have hmod_r : (d4z2Mul a b).val % 4 = (a.val % 4 + b.val % 4) % 4 := by
      unfold d4z2Mul; simp [hm1]; omega
    have hmod_m : ((d4z2Mul a b).val / 4) % 2 = ((b.val / 4) % 2) := by
      unfold d4z2Mul; simp [hm1]; omega
    have hmod_f : (d4z2Mul a b).val / 8 = (a.val / 8 + b.val / 8) % 2 := by
      unfold d4z2Mul; simp [hm1]; omega
    rw [hmod_r, hmod_m, hmod_f, h4, h2f]
  · rw [hm1, Function.iterate_one, rot90_iter_reflX, ← Function.iterate_add_apply]
    have h1r : ∀ c, reflX (reflX^[(b.val / 4) % 2] c) = reflX^[1 + (b.val / 4) % 2] c := fun c => by
      rw [Function.iterate_add_apply, Function.iterate_one]
    rw [h1r]
    have hmod_r : (d4z2Mul a b).val % 4 = (a.val % 4 + (3 * (b.val % 4)) % 4) % 4 := by
      unfold d4z2Mul; simp [hm1]; omega
    have hmod_m : ((d4z2Mul a b).val / 4) % 2 = (1 + (b.val / 4) % 2) % 2 := by
      unfold d4z2Mul; simp [hm1]; omega
    have hmod_f : (d4z2Mul a b).val / 8 = (a.val / 8 + b.val / 8) % 2 := by
      unfold d4z2Mul; simp [hm1]; omega
    rw [hmod_r, hmod_m, hmod_f, h4, h2r, h2f]

private lemma d4z2_inv_apply (a : Fin 16) (x : Brick) :
    d4z2 (d4z2Inv a) (d4z2 a x) = x := by
  rw [d4z2_mul_apply]
  have hzero : d4z2Mul (d4z2Inv a) a = 0 := by fin_cases a <;> decide
  rw [hzero, d4z2_eq_iter]; rfl

private lemma d4z2Norm_group_action (g₁ g₂ : Fin 16) (B : Finset Brick) :
    ∃ g₃ : Fin 16, d4z2Norm g₁ (d4z2Norm g₂ B) = d4z2Norm g₃ B := by
  refine ⟨d4z2Mul g₁ g₂, ?_⟩
  by_cases hB : B.Nonempty
  · unfold d4z2Norm
    have hBi : (B.image (d4z2 g₂)).Nonempty := hB.image _
    set m := (B.image (d4z2 g₂)).min' hBi
    have htn : transNorm (B.image (d4z2 g₂)) =
        (B.image (d4z2 g₂)).image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
      unfold transNorm; simp only [hBi, ↓reduceDIte, m]
    rw [htn]
    obtain ⟨dx', dy', dz', htr⟩ := d4z2_translate g₁ (-m.x) (-m.y) (-m.z)
    have himg : ((B.image (d4z2 g₂)).image (Brick.translate (-m.x) (-m.y) (-m.z))).image (d4z2 g₁) =
        (B.image (d4z2 (d4z2Mul g₁ g₂))).image (Brick.translate dx' dy' dz') := by
      simp only [Finset.image_image]; apply Finset.image_congr; intro b _
      simp only [Function.comp_apply, htr, d4z2_mul_apply]
    rw [himg, transNorm_translate]
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe; simp [d4z2Norm, transNorm]

private lemma d4z2Norm_inv (g : Fin 16) (B : Finset Brick) (hN : transNorm B = B) :
    ∃ g' : Fin 16, d4z2Norm g' (d4z2Norm g B) = B := by
  refine ⟨d4z2Inv g, ?_⟩
  by_cases hB : B.Nonempty
  · unfold d4z2Norm
    have hBi : (B.image (d4z2 g)).Nonempty := hB.image _
    set m := (B.image (d4z2 g)).min' hBi
    have htn : transNorm (B.image (d4z2 g)) =
        (B.image (d4z2 g)).image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
      unfold transNorm; simp only [hBi, ↓reduceDIte, m]
    rw [htn]
    obtain ⟨dx', dy', dz', htr⟩ := d4z2_translate (d4z2Inv g) (-m.x) (-m.y) (-m.z)
    have himg : ((B.image (d4z2 g)).image (Brick.translate (-m.x) (-m.y) (-m.z))).image (d4z2 (d4z2Inv g)) =
        B.image (Brick.translate dx' dy' dz') := by
      simp only [Finset.image_image]; apply Finset.image_congr; intro b _
      simp only [Function.comp_apply, htr, d4z2_inv_apply]
    rw [himg, transNorm_translate, hN]
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe; simp [d4z2Norm, transNorm]

/-- Strict lexicographic ordering check on a list of canonical representatives (guarantees pairwise disjoint orbits!). -/
def checkStrictLex : List (List Brick) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => lexLtListB a b && checkStrictLex (b :: t)

private lemma lexLtListB_trans {a b c : List Brick}
    (h1 : lexLtListB a b = true) (h2 : lexLtListB b c = true) : lexLtListB a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLtListB] at h1
    | cons _ _ =>
      cases c with
      | nil => simp [lexLtListB] at h2
      | cons _ _ => rfl
  | cons x t1 ih =>
    cases b with
    | nil => simp [lexLtListB] at h1
    | cons y t2 =>
      cases c with
      | nil => simp [lexLtListB] at h2
      | cons z t3 =>
        simp only [lexLtListB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, brickLtB_eq_true] at h1 h2 ⊢
        rcases h1 with hxy | ⟨rfl, ht12⟩ <;> rcases h2 with hyz | ⟨rfl, ht23⟩
        · exact Or.inl (lt_trans hxy hyz)
        · exact Or.inl hxy
        · exact Or.inl hyz
        · exact Or.inr ⟨rfl, ih ht12 ht23⟩

private lemma lexLtListB_irrefl (a : List Brick) : lexLtListB a a = false := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    unfold lexLtListB
    have hx : brickLtB x x = false := by
      cases h : brickLtB x x
      · rfl
      · exfalso; exact lt_irrefl x ((brickLtB_eq_true x x).mp h)
    simp [hx, ih]

private lemma lexLtListB_total_or_eq (a b : List Brick) :
    a = b ∨ lexLtListB a b = true ∨ lexLtListB b a = true := by
  induction a generalizing b with
  | nil => cases b with | nil => exact Or.inl rfl | cons _ _ => exact Or.inr (Or.inl rfl)
  | cons x t1 ih =>
    cases b with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y t2 =>
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inr (Or.inl (by simp [lexLtListB, (brickLtB_eq_true x y).mpr hlt]))
      · rcases ih t2 with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp [lexLtListB, h1]))
        · exact Or.inr (Or.inr (by simp [lexLtListB, h2]))
      · exact Or.inr (Or.inr (by simp [lexLtListB, (brickLtB_eq_true y x).mpr hgt]))

private lemma checkStrictLex_nodup {L : List (List Brick)} (h : checkStrictLex L = true) :
    L.Pairwise (fun a b => lexLtListB a b = true) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [checkStrictLex, Bool.and_eq_true] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      exact ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxt'
        · exact h.1
        · exact lexLtListB_trans h.1 (hpw.1 x hxt'), List.pairwise_cons.mpr hpw⟩

/-- Check every representative in `reps` is a valid canonical `n`-brick building of length `n`. -/
def checkCanonReps (n : ℕ) (reps : List (List Brick)) : Bool :=
  checkStrictLex reps &&
  reps.all (fun L => (L.length == n) && isValidL L && (transNormL L == L) && (canonD4Z2L L == L))

/-- Key orbit-collapse theorem: if `reps` passes `checkCanonReps n` and its orbit sizes sum to `|normFinset n|`,
then `normFinset n` is the disjoint union of the `D₄ × ℤ₂` orbits of `reps`, and for `P = True` or `P = isFix2`,
`∑ S ∈ normFinset n, extWeight K P S = ∑ L ∈ reps, orbitSizeL L * extWeightL K onlyFix2 L`! -/
theorem orbit_sum_eq {n K : ℕ} (hn3 : n ≤ 3) (onlyFix2 : Bool)
    (reps : List (List Brick))
    (hcheck : checkCanonReps n reps = true)
    (hcard_sum : (reps.map orbitSizeL).sum = (normFinset n).card) :
    ∑ S ∈ normFinset n, extWeight K (fun B => onlyFix2 = false ∨ actC4 2 B = transNorm B) S =
      (reps.map (fun L => orbitSizeL L * extWeightL K onlyFix2 L)).sum := by
  classical
  simp only [checkCanonReps, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcheck
  obtain ⟨hlex, hall⟩ := hcheck
  have hpw := checkStrictLex_nodup hlex
  have hreps_nodup : reps.Nodup := hpw.imp (fun h heq => by rw [heq, lexLtListB_irrefl] at h; exact Bool.false_ne_true h)
  let orb (L : List Brick) : Finset (Finset Brick) :=
    (Finset.univ : Finset (Fin 16)).image (fun g => d4z2Norm g L.toFinset)
  -- Each `L ∈ reps` satisfies `L.toFinset ∈ normFinset n`, `L.Nodup`, and `orb L ⊆ normFinset n`
  have hrep_mem : ∀ L ∈ reps, L.toFinset ∈ normFinset n ∧ L.Nodup ∧ L.length = n := by
    intro L hL
    have h := hall L hL
    obtain ⟨⟨⟨hlen, hval⟩, htn⟩, _⟩ := h
    have hnod : L.Nodup := by
      rw [← htn]; exact (transNormL_pairwise L).imp (fun hlt => ne_of_lt hlt)
    have hv := (isValidL_iff (by omega)).mp hval
    have htn_fs : transNorm L.toFinset = L.toFinset := by
      rw [← transNormL_toFinset, htn]
    exact ⟨mem_normFinset.mpr ⟨hv, by rw [List.toFinset_card_of_nodup hnod, hlen], htn_fs⟩, hnod, hlen⟩
  -- Orbits of distinct `L₁, L₂ ∈ reps` are disjoint (since `canonD4Z2L L = L` is constant on orbits!)
  have hcanon_le : ∀ L g, lexLtListB (canonD4Z2L L) (d4z2NormL g L) = true ∨ canonD4Z2L L = d4z2NormL g L := by
    intro L g
    -- `foldl` min over `List.finRange 16` is `≤` every element in the list!
    have hfold_min : ∀ (gs : List (Fin 16)) (init : List Brick),
        (∀ x, (lexLtListB init x = true ∨ init = x) →
          let res := gs.foldl (fun best h => let c := d4z2NormL h L; if lexLtListB c best then c else best) init
          lexLtListB res x = true ∨ res = x) ∧
        (∀ h ∈ gs,
          let res := gs.foldl (fun best h => let c := d4z2NormL h L; if lexLtListB c best then c else best) init
          lexLtListB res (d4z2NormL h L) = true ∨ res = d4z2NormL h L) := by
      intro gs
      induction gs with
      | nil => intro init; exact ⟨fun _ hx => hx, fun _ hh => by simp at hh⟩
      | cons h tl ih =>
        intro init
        let nxt := if lexLtListB (d4z2NormL h L) init then d4z2NormL h L else init
        have h1 := ih nxt
        have hnxt_le_init : lexLtListB nxt init = true ∨ nxt = init := by
          dsimp [nxt]; split_ifs with hc; exact Or.inl hc; exact Or.inr rfl
        have hnxt_le_h : lexLtListB nxt (d4z2NormL h L) = true ∨ nxt = d4z2NormL h L := by
          dsimp [nxt]; split_ifs with hc
          · exact Or.inr rfl
          · rcases lexLtListB_total_or_eq init (d4z2NormL h L) with rfl | hlt | hgt
            · exact Or.inr rfl
            · exact Or.inl hlt
            · exact absurd hgt hc
        refine ⟨fun x hx => h1.1 x ?_, fun k hk => ?_⟩
        · rcases hnxt_le_init with hlt | heq
          · rcases hx with hx1 | rfl; exact Or.inl (lexLtListB_trans hlt hx1); exact Or.inl hlt
          · rw [heq]; exact hx
        · rcases List.mem_cons.mp hk with rfl | hktl
          · exact h1.1 _ hnxt_le_h
          · exact h1.2 k hktl
    exact (hfold_min (List.finRange 16) (transNormL L)).2 g (List.mem_finRange g)
  have hdisj_orbs : Set.PairwiseDisjoint (reps.toFinset : Set (List Brick)) orb := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (orb L₁) (orb L₂)
    rw [Finset.disjoint_left]; intro B hB1 hB2
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hB1 hB2
    obtain ⟨g1, rfl⟩ := hB1
    obtain ⟨g2, hEq⟩ := hB2
    have hL₁_mem := List.mem_toFinset.mp hL₁
    have hL₂_mem := List.mem_toFinset.mp hL₂
    have htn1 : transNorm L₁.toFinset = L₁.toFinset := (mem_normFinset.mp (hrep_mem L₁ hL₁_mem).1).2.2
    have htn2 : transNorm L₂.toFinset = L₂.toFinset := (mem_normFinset.mp (hrep_mem L₂ hL₂_mem).1).2.2
    -- `L₁.toFinset` is in the `D₄ × ℤ₂` orbit of `L₂.toFinset` and vice versa!
    obtain ⟨g1', hg1'⟩ := d4z2Norm_inv g1 L₁.toFinset htn1
    obtain ⟨g12, hg12⟩ := d4z2Norm_group_action g1' g2 L₂.toFinset
    have hL1_img : d4z2Norm g12 L₂.toFinset = L₁.toFinset := by
      rw [← hg12, hEq, hg1']
    have hL1_list : d4z2NormL g12 L₂ = L₁ := by
      apply eq_of_pairwise_toFinset_eq (transNormL_pairwise _)
      · rw [← (hall L₁ hL₁_mem).1.2]; exact transNormL_pairwise _
      · change (d4z2NormL g12 L₂).toFinset = L₁.toFinset; rw [d4z2NormL_toFinset, hL1_img]
    obtain ⟨g2', hg2'⟩ := d4z2Norm_inv g2 L₂.toFinset htn2
    obtain ⟨g21, hg21⟩ := d4z2Norm_group_action g2' g1 L₁.toFinset
    have hL2_img : d4z2Norm g21 L₁.toFinset = L₂.toFinset := by
      rw [← hg21, ← hEq, hg2']
    have hL2_list : d4z2NormL g21 L₁ = L₂ := by
      apply eq_of_pairwise_toFinset_eq (transNormL_pairwise _)
      · rw [← (hall L₂ hL₂_mem).1.2]; exact transNormL_pairwise _
      · change (d4z2NormL g21 L₁).toFinset = L₂.toFinset; rw [d4z2NormL_toFinset, hL2_img]
    have hc1 := hcanon_le L₂ g12; rw [(hall L₂ hL₂_mem).2, hL1_list] at hc1
    have hc2 := hcanon_le L₁ g21; rw [(hall L₁ hL₁_mem).2, hL2_list] at hc2
    rcases hc1 with h12 | rfl
    · rcases hc2 with h21 | rfl
      · have := lexLtListB_trans h12 h21; rw [lexLtListB_irrefl] at this; exact Bool.false_ne_true this
      · exact hne rfl
    · exact hne rfl
  -- Union of orbits ⊆ `normFinset n` and has cardinality = `(reps.map orbitSizeL).sum = (normFinset n).card`!
  have hunion_sub : reps.toFinset.biUnion orb ⊆ normFinset n := by
    intro B hB
    rcases Finset.mem_biUnion.mp hB with ⟨L, hL, hBo⟩
    rcases Finset.mem_image.mp hBo with ⟨g, _, rfl⟩
    exact d4z2Norm_mem_normFinset g (hrep_mem L (List.mem_toFinset.mp hL)).1
  have hunion_card : (reps.toFinset.biUnion orb).card = (normFinset n).card := by
    rw [Finset.card_biUnion hdisj_orbs, ← hcard_sum, ← List.sum_toFinset _ hreps_nodup]
    apply Finset.sum_congr rfl; intro L _; exact (orbitSizeL_eq L).symm
  have hunion_eq : normFinset n = reps.toFinset.biUnion orb :=
    (Finset.eq_of_subset_of_card_le hunion_sub hunion_card.ge).symm
  -- Rewrite sum over `normFinset n` using `hunion_eq` + `extWeight_d4z2Norm`!
  let P : Finset Brick → Prop := fun B => onlyFix2 = false ∨ actC4 2 B = transNorm B
  have hP_tr : ∀ dx dy dz B, P (B.image (Brick.translate dx dy dz)) ↔ P B := by
    intro dx dy dz B
    have hact : actC4 2 (B.image (Brick.translate dx dy dz)) = actC4 2 B := by
      unfold actC4
      have himg : (B.image (Brick.translate dx dy dz)).image (Brick.rot90^[2]) =
          (B.image (Brick.rot90^[2])).image (Brick.translate (-dx) (-dy) dz) := by
        simp only [Finset.image_image]; apply Finset.image_congr; intro b _
        simp only [Function.comp_apply, Function.iterate_succ_apply', Function.iterate_zero_apply, Brick.rot90_translate]
      change transNorm ((B.image (Brick.translate dx dy dz)).image (Brick.rot90^[2])) =
          transNorm (B.image (Brick.rot90^[2]))
      rw [himg, transNorm_translate]
    simp only [P, hact, transNorm_translate]
  have hP_d4 : ∀ g B, P (B.image (d4z2 g)) ↔ P B := by
    intro g B
    have hiff : actC4 2 (B.image (d4z2 g)) = transNorm (B.image (d4z2 g)) ↔ actC4 2 B = transNorm B := by
      have h1 : actC4 2 (B.image (d4z2 g)) = actC4 2 (d4z2Norm g B) := by
        unfold d4z2Norm
        by_cases hB : B.Nonempty
        · have hBi : (B.image (d4z2 g)).Nonempty := hB.image _
          set m := (B.image (d4z2 g)).min' hBi
          have htn : transNorm (B.image (d4z2 g)) =
              (B.image (d4z2 g)).image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
            unfold transNorm; simp only [hBi, ↓reduceDIte, m]
          rw [htn]; unfold actC4
          have himg : ((B.image (d4z2 g)).image (Brick.translate (-m.x) (-m.y) (-m.z))).image (Brick.rot90^[2]) =
              ((B.image (d4z2 g)).image (Brick.rot90^[2])).image (Brick.translate m.x m.y (-m.z)) := by
            simp only [Finset.image_image]; apply Finset.image_congr; intro b _
            simp only [Function.comp_apply, Function.iterate_succ_apply', Function.iterate_zero_apply, Brick.rot90_translate, neg_neg]
          change transNorm ((B.image (d4z2 g)).image (Brick.rot90^[2])) =
              transNorm (((B.image (d4z2 g)).image (Brick.translate (-m.x) (-m.y) (-m.z))).image (Brick.rot90^[2]))
          rw [himg, transNorm_translate]
        · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
          subst hBe; simp [actC4, transNorm]
      rw [h1, d4z2Norm_comm_actC4_2]
      change d4z2Norm g (actC4 2 B) = d4z2Norm g B ↔ actC4 2 B = transNorm B
      have h2 : d4z2Norm g B = d4z2Norm g (transNorm B) := by
        by_cases hB : B.Nonempty
        · set m := B.min' hB
          have htn : transNorm B = B.image (Brick.translate (-m.x) (-m.y) (-m.z)) := by
            unfold transNorm; simp only [hB, ↓reduceDIte, m]
          unfold d4z2Norm
          rw [htn]
          obtain ⟨dx', dy', dz', htr⟩ := d4z2_translate g (-m.x) (-m.y) (-m.z)
          have himg : (B.image (Brick.translate (-m.x) (-m.y) (-m.z))).image (d4z2 g) =
              (B.image (d4z2 g)).image (Brick.translate dx' dy' dz') := by
            simp only [Finset.image_image]; apply Finset.image_congr; intro b _; exact htr b
          rw [himg, transNorm_translate]
        · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
          subst hBe; simp [d4z2Norm, transNorm]
      rw [h2]
      constructor
      · intro heq
        obtain ⟨g', hg'⟩ := d4z2Norm_inv g (actC4 2 B) (transNorm_idemp _)
        have h3 := congrArg (d4z2Norm g') heq
        rw [hg'] at h3
        -- Same `g'` inverts `d4z2Norm g (transNorm B)` since `transNorm (transNorm B) = transNorm B`!
        obtain ⟨g'', hg''⟩ := d4z2Norm_inv g (transNorm B) (transNorm_idemp _)
        -- Actually use injectivity of `d4z2Norm g` on normalized sets!
        have hinj : ∀ A₁ A₂, transNorm A₁ = A₁ → transNorm A₂ = A₂ → d4z2Norm g A₁ = d4z2Norm g A₂ → A₁ = A₂ := by
          intro A₁ A₂ hA₁ hA₂ hEq
          by_cases h1 : A₁.Nonempty
          · by_cases h2 : A₂.Nonempty
            · obtain ⟨dx, dy, dz, htr⟩ := eq_translate_of_transNorm_eq (h1.image _) (h2.image _) hEq
              have hA2_img : A₂.image (d4z2 g) = (A₁.image (d4z2 g)).image (Brick.translate dx dy dz) := htr
              let g_inv := d4z2Inv g
              have hg_inv : ∀ x, d4z2 g_inv (d4z2 g x) = x := d4z2_inv_apply g
              obtain ⟨dx', dy', dz', htr'⟩ := d4z2_translate g_inv dx dy dz
              have hA2_eq : A₂ = A₁.image (Brick.translate dx' dy' dz') := by
                have := congrArg (Finset.image (d4z2 g_inv)) hA2_img
                simp only [Finset.image_image] at this
                have hL : A₂.image (d4z2 g_inv ∘ d4z2 g) = A₂ := by
                  conv_rhs => rw [← Finset.image_id (s := A₂)]
                  apply Finset.image_congr; intro x _; exact hg_inv x
                have hR : A₁.image (d4z2 g_inv ∘ Brick.translate dx dy dz ∘ d4z2 g) = A₁.image (Brick.translate dx' dy' dz') := by
                  apply Finset.image_congr; intro x _; simp only [Function.comp_apply, htr', hg_inv]
                rw [hL, hR] at this; exact this
              rw [← hA₂, hA2_eq, transNorm_translate, hA₁]
            · have hA2e : A₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2; subst hA2e
              have hc := congrArg Finset.card hEq
              simp only [d4z2Norm, transNorm_card, Finset.card_image_of_injective _ (d4z2_injective g), Finset.card_empty] at hc
              exact absurd (Finset.card_pos.mpr h1) (by omega)
          · have hA1e : A₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1; subst hA1e
            have hc := congrArg Finset.card hEq
            simp only [d4z2Norm, transNorm_card, Finset.card_image_of_injective _ (d4z2_injective g), Finset.card_empty] at hc
            exact (Finset.card_eq_zero.mp hc.symm).symm
        exact hinj _ _ (transNorm_idemp _) (transNorm_idemp _) heq
      · intro heq; rw [heq]
    simp only [P, hiff]
  rw [hunion_eq, Finset.sum_biUnion hdisj_orbs, ← List.sum_toFinset _ hreps_nodup]
  apply Finset.sum_congr rfl
  intro L hL
  have hLm := List.mem_toFinset.mp hL
  obtain ⟨hLn, hnod, hlen⟩ := hrep_mem L hLm
  rw [orbitSizeL_eq L]
  have hconst : ∀ S ∈ orb L, extWeight K P S = extWeight K P L.toFinset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨g, _, rfl⟩
    exact extWeight_d4z2Norm K P hP_tr hP_d4 g L.toFinset
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      extWeightL_eq K onlyFix2 hnod (by omega) (mem_normFinset.mp hLn).1]


end LegoMu.SmallCounts
