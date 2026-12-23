/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace LegoMu

namespace Brick

lemma lx_pos (b : Brick) : 0 < b.lx := by
  cases h : b.orient <;> simp [lx, h]

lemma ly_pos (b : Brick) : 0 < b.ly := by
  cases h : b.orient <;> simp [ly, h]

lemma lx_rot90 (b : Brick) : b.rot90.lx = b.ly := by
  cases h : b.orient <;> simp [rot90, lx, ly, h]

lemma ly_rot90 (b : Brick) : b.rot90.ly = b.lx := by
  cases h : b.orient <;> simp [rot90, lx, ly, h]

lemma lx_translate (dx dy dz : ℤ) (b : Brick) : (b.translate dx dy dz).lx = b.lx := rfl
lemma ly_translate (dx dy dz : ℤ) (b : Brick) : (b.translate dx dy dz).ly = b.ly := rfl

lemma overlapXY_symm {a b : Brick} (h : overlapXY a b) : overlapXY b a :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma overlapXY_refl (a : Brick) : overlapXY a a := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> have := lx_pos a <;> have := ly_pos a <;> omega

lemma disjoint3D_symm {a b : Brick} (h : disjoint3D a b) : disjoint3D b a := by
  rcases h with hz | ho
  · exact Or.inl hz.symm
  · exact Or.inr (fun h' => ho (overlapXY_symm h'))

lemma adjacent_symm {a b : Brick} (h : adjacent a b) : adjacent b a :=
  ⟨h.1.symm, overlapXY_symm h.2⟩

lemma adjacent_ne {a b : Brick} (h : adjacent a b) : a ≠ b := by
  intro heq; subst heq; rcases h.1 with h1 | h1 <;> omega

lemma translate_zero (b : Brick) : b.translate 0 0 0 = b := by
  cases b; simp [translate]

lemma translate_translate (dx₁ dy₁ dz₁ dx₂ dy₂ dz₂ : ℤ) (b : Brick) :
    (b.translate dx₁ dy₁ dz₁).translate dx₂ dy₂ dz₂ =
      b.translate (dx₁ + dx₂) (dy₁ + dy₂) (dz₁ + dz₂) := by
  cases b; simp [translate, add_assoc]

lemma translate_injective (dx dy dz : ℤ) : Function.Injective (translate dx dy dz) := by
  intro a b h
  rcases a with ⟨ax, ay, az, ao⟩
  rcases b with ⟨bx, by_, bz, bo⟩
  simp only [translate, mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4⟩
  subst h4
  have hx : ax = bx := by omega
  have hy : ay = by_ := by omega
  have hz : az = bz := by omega
  subst hx; subst hy; subst hz; rfl

lemma rot90_four (b : Brick) : rot90^[4] b = b := by
  rcases b with ⟨x, y, z, o⟩
  cases o <;> simp [Function.iterate_succ_apply', rot90, ly]

lemma rot90_injective : Function.Injective rot90 := by
  intro a b h
  have h4 := congrArg (rot90^[3]) h
  have ha : rot90^[3] (rot90 a) = a := by
    simpa [Function.iterate_succ_apply] using rot90_four a
  have hb : rot90^[3] (rot90 b) = b := by
    simpa [Function.iterate_succ_apply] using rot90_four b
  rw [ha, hb] at h4
  exact h4

lemma rot90_translate (dx dy dz : ℤ) (b : Brick) :
    rot90 (b.translate dx dy dz) = (rot90 b).translate (-dy) dx dz := by
  rcases b with ⟨x, y, z, o⟩
  cases o <;> simp [rot90, translate, ly] <;> omega

lemma overlapXY_translate (dx dy dz : ℤ) (a b : Brick) :
    overlapXY (a.translate dx dy dz) (b.translate dx dy dz) ↔ overlapXY a b := by
  rcases a with ⟨ax, ay, az, ao⟩
  rcases b with ⟨bx, by_, bz, bo⟩
  cases ao <;> cases bo <;> simp [overlapXY, translate, lx, ly] <;>
    (constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩)

lemma overlapXY_rot90 (a b : Brick) : overlapXY (rot90 a) (rot90 b) ↔ overlapXY a b := by
  rcases a with ⟨ax, ay, az, ao⟩
  rcases b with ⟨bx, by_, bz, bo⟩
  cases ao <;> cases bo <;> simp [overlapXY, rot90, lx, ly] <;>
    (constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩)

lemma disjoint3D_translate (dx dy dz : ℤ) (a b : Brick) :
    disjoint3D (a.translate dx dy dz) (b.translate dx dy dz) ↔ disjoint3D a b := by
  unfold disjoint3D
  rw [overlapXY_translate]
  simp only [translate]
  constructor <;> rintro (h | h)
  · exact Or.inl (by omega)
  · exact Or.inr h
  · exact Or.inl (by omega)
  · exact Or.inr h

lemma disjoint3D_rot90 (a b : Brick) : disjoint3D (rot90 a) (rot90 b) ↔ disjoint3D a b := by
  unfold disjoint3D
  rw [overlapXY_rot90]
  rfl

lemma adjacent_translate (dx dy dz : ℤ) (a b : Brick) :
    adjacent (a.translate dx dy dz) (b.translate dx dy dz) ↔ adjacent a b := by
  unfold adjacent
  rw [overlapXY_translate]
  simp only [translate]
  constructor <;> rintro ⟨h | h, ho⟩
  · exact ⟨Or.inl (by omega), ho⟩
  · exact ⟨Or.inr (by omega), ho⟩
  · exact ⟨Or.inl (by omega), ho⟩
  · exact ⟨Or.inr (by omega), ho⟩

lemma adjacent_rot90 (a b : Brick) : adjacent (rot90 a) (rot90 b) ↔ adjacent a b := by
  unfold adjacent
  rw [overlapXY_rot90]
  rfl

lemma rot90_iter_injective (k : ℕ) : Function.Injective (rot90^[k]) :=
  rot90_injective.iterate k

lemma overlapXY_rot90_iter (k : ℕ) (a b : Brick) :
    overlapXY (rot90^[k] a) (rot90^[k] b) ↔ overlapXY a b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', overlapXY_rot90, ih]

lemma disjoint3D_rot90_iter (k : ℕ) (a b : Brick) :
    disjoint3D (rot90^[k] a) (rot90^[k] b) ↔ disjoint3D a b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', disjoint3D_rot90, ih]

lemma adjacent_rot90_iter (k : ℕ) (a b : Brick) :
    adjacent (rot90^[k] a) (rot90^[k] b) ↔ adjacent a b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', adjacent_rot90, ih]

lemma rot90_iter_translate (k : ℕ) (dx dy dz : ℤ) :
    ∃ dx' dy' : ℤ, ∀ b : Brick, rot90^[k] (b.translate dx dy dz) = (rot90^[k] b).translate dx' dy' dz := by
  induction k generalizing dx dy with
  | zero => exact ⟨dx, dy, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨dx', dy', h⟩ := ih (-dy) dx
    refine ⟨dx', dy', fun b => ?_⟩
    rw [Function.iterate_succ_apply, rot90_translate, h, ← Function.iterate_succ_apply]

lemma rot90_iter_mod4 (k : ℕ) (b : Brick) : rot90^[k] b = rot90^[k % 4] b := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
  suffices ∀ q (x : Brick), rot90^[4 * q] x = x by rw [this]
  intro q
  induction q with
  | zero => intro x; rfl
  | succ q ih =>
    intro x
    rw [Nat.mul_succ, Function.iterate_add_apply, rot90_four, ih]

end Brick

/-- A rigid motion `f` preserving `disjoint3D` and `adjacent` preserves `ValidBuilding`. -/
lemma ValidBuilding.image_of_rigid {B : Finset Brick} (hB : ValidBuilding B)
    (f : Brick → Brick) (_hf_inj : Function.Injective f)
    (hf_disj : ∀ a b, Brick.disjoint3D (f a) (f b) ↔ Brick.disjoint3D a b)
    (hf_adj : ∀ a b, Brick.adjacent (f a) (f b) ↔ Brick.adjacent a b) :
    ValidBuilding (B.image f) := by
  rcases hB with ⟨hne, hdisj, hconn⟩
  refine ⟨hne.image f, ?_, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    exact (hf_disj a' b').mpr (hdisj a' ha' b' hb' (fun h => hab (congrArg f h)))
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    have hp := hconn a' ha' b' hb'
    clear hb
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨hu, hv, hadj⟩
      exact (ih hu).tail ⟨Finset.mem_image_of_mem f hu, Finset.mem_image_of_mem f hv, (hf_adj _ _).mpr hadj⟩

lemma ValidBuilding.of_equiv {A B : Finset Brick} (hA : ValidBuilding A) (hAB : EquivBuilding A B) :
    ValidBuilding B := by
  rcases hAB with ⟨r, dx, dy, dz, rfl⟩
  apply hA.image_of_rigid
  · exact (Brick.translate_injective dx dy dz).comp (Brick.rot90_iter_injective r.val)
  · intro a b; rw [Brick.disjoint3D_translate, Brick.disjoint3D_rot90_iter]
  · intro a b; rw [Brick.adjacent_translate, Brick.adjacent_rot90_iter]

lemma EquivBuilding.card_eq {A B : Finset Brick} (hAB : EquivBuilding A B) : A.card = B.card := by
  rcases hAB with ⟨r, dx, dy, dz, rfl⟩
  exact (Finset.card_image_of_injective A
    ((Brick.translate_injective dx dy dz).comp (Brick.rot90_iter_injective r.val))).symm

lemma EquivBuilding.refl (A : Finset Brick) : EquivBuilding A A := by
  refine ⟨⟨0, by omega⟩, 0, 0, 0, ?_⟩
  ext b
  simp [Brick.translate_zero]

lemma EquivBuilding.symm {A B : Finset Brick} (h : EquivBuilding A B) : EquivBuilding B A := by
  rcases h with ⟨r, dx, dy, dz, rfl⟩
  let k : ℕ := (4 - r.val) % 4
  obtain ⟨dx', dy', hcomm⟩ := Brick.rot90_iter_translate k (-dx) (-dy) (-dz)
  refine ⟨⟨k, Nat.mod_lt _ (by omega)⟩, dx', dy', -dz, ?_⟩
  rw [Finset.image_image]
  symm
  convert Finset.image_id (s := A) using 2
  funext b
  simp only [Function.comp_apply, id_eq]
  have htr : ((Brick.rot90^[r.val] b).translate dx dy dz).translate (-dx) (-dy) (-dz) =
      Brick.rot90^[r.val] b := by
    rw [Brick.translate_translate]; simp [Brick.translate_zero]
  rw [← hcomm, htr, ← Function.iterate_add_apply, Brick.rot90_iter_mod4]
  have hmod : (k + r.val) % 4 = 0 := by
    have hr := r.isLt
    dsimp [k]; omega
  rw [hmod]; rfl

lemma EquivBuilding.trans {A B C : Finset Brick}
    (h1 : EquivBuilding A B) (h2 : EquivBuilding B C) : EquivBuilding A C := by
  rcases h1 with ⟨r1, dx1, dy1, dz1, rfl⟩
  rcases h2 with ⟨r2, dx2, dy2, dz2, rfl⟩
  obtain ⟨dx', dy', hcomm⟩ := Brick.rot90_iter_translate r2.val dx1 dy1 dz1
  refine ⟨⟨(r2.val + r1.val) % 4, Nat.mod_lt _ (by omega)⟩, dx' + dx2, dy' + dy2, dz1 + dz2, ?_⟩
  rw [Finset.image_image]
  congr 1
  funext b
  simp only [Function.comp_apply]
  rw [hcomm, Brick.translate_translate, ← Function.iterate_add_apply, Brick.rot90_iter_mod4]

end LegoMu
