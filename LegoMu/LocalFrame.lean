/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.Symmetry
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace LegoMu

/-- The 46 canonical relative adjacent placements on one face of a horizontal 2×4 brick,
ordered lexicographically by `(x, y, orient)` (left-to-right). -/
def relPos (j : Fin 46) : ℤ × ℤ × Bool :=
  match j.val with
  | 0 => (-3, -1, false)
  | 1 => (-3, 0, false)
  | 2 => (-3, 1, false)
  | 3 => (-2, -1, false)
  | 4 => (-2, 0, false)
  | 5 => (-2, 1, false)
  | 6 => (-1, -3, true)
  | 7 => (-1, -2, true)
  | 8 => (-1, -1, false)
  | 9 => (-1, -1, true)
  | 10 => (-1, 0, false)
  | 11 => (-1, 0, true)
  | 12 => (-1, 1, false)
  | 13 => (-1, 1, true)
  | 14 => (0, -3, true)
  | 15 => (0, -2, true)
  | 16 => (0, -1, false)
  | 17 => (0, -1, true)
  | 18 => (0, 0, false)
  | 19 => (0, 0, true)
  | 20 => (0, 1, false)
  | 21 => (0, 1, true)
  | 22 => (1, -3, true)
  | 23 => (1, -2, true)
  | 24 => (1, -1, false)
  | 25 => (1, -1, true)
  | 26 => (1, 0, false)
  | 27 => (1, 0, true)
  | 28 => (1, 1, false)
  | 29 => (1, 1, true)
  | 30 => (2, -3, true)
  | 31 => (2, -2, true)
  | 32 => (2, -1, false)
  | 33 => (2, -1, true)
  | 34 => (2, 0, false)
  | 35 => (2, 0, true)
  | 36 => (2, 1, false)
  | 37 => (2, 1, true)
  | 38 => (3, -3, true)
  | 39 => (3, -2, true)
  | 40 => (3, -1, false)
  | 41 => (3, -1, true)
  | 42 => (3, 0, false)
  | 43 => (3, 0, true)
  | 44 => (3, 1, false)
  | 45 => (3, 1, true)
  | _ => (0, 0, false)

/-- Reverse offset index: if `(u, d') = placeRel4 v d up j`, then `(placeRel4 u d' (!up) (revOff j)).1 = v`. -/
def revOff (j : Fin 46) : Fin 46 :=
  match j.val with
  | 0 => ⟨44, by omega⟩
  | 1 => ⟨42, by omega⟩
  | 2 => ⟨40, by omega⟩
  | 3 => ⟨36, by omega⟩
  | 4 => ⟨34, by omega⟩
  | 5 => ⟨32, by omega⟩
  | 6 => ⟨38, by omega⟩
  | 7 => ⟨30, by omega⟩
  | 8 => ⟨28, by omega⟩
  | 9 => ⟨22, by omega⟩
  | 10 => ⟨26, by omega⟩
  | 11 => ⟨14, by omega⟩
  | 12 => ⟨24, by omega⟩
  | 13 => ⟨6, by omega⟩
  | 14 => ⟨39, by omega⟩
  | 15 => ⟨31, by omega⟩
  | 16 => ⟨20, by omega⟩
  | 17 => ⟨23, by omega⟩
  | 18 => ⟨18, by omega⟩
  | 19 => ⟨15, by omega⟩
  | 20 => ⟨16, by omega⟩
  | 21 => ⟨7, by omega⟩
  | 22 => ⟨41, by omega⟩
  | 23 => ⟨33, by omega⟩
  | 24 => ⟨12, by omega⟩
  | 25 => ⟨25, by omega⟩
  | 26 => ⟨10, by omega⟩
  | 27 => ⟨17, by omega⟩
  | 28 => ⟨8, by omega⟩
  | 29 => ⟨9, by omega⟩
  | 30 => ⟨43, by omega⟩
  | 31 => ⟨35, by omega⟩
  | 32 => ⟨5, by omega⟩
  | 33 => ⟨27, by omega⟩
  | 34 => ⟨4, by omega⟩
  | 35 => ⟨19, by omega⟩
  | 36 => ⟨3, by omega⟩
  | 37 => ⟨11, by omega⟩
  | 38 => ⟨45, by omega⟩
  | 39 => ⟨37, by omega⟩
  | 40 => ⟨2, by omega⟩
  | 41 => ⟨29, by omega⟩
  | 42 => ⟨1, by omega⟩
  | 43 => ⟨21, by omega⟩
  | 44 => ⟨0, by omega⟩
  | 45 => ⟨13, by omega⟩
  | _ => ⟨0, by omega⟩

/-- Base-frame brick for offset `j` at `z = 0` (vertical layer shift applied separately). -/
def relBrick0 (j : Fin 46) : Brick :=
  let (rx, ry, ro) := relPos j
  ⟨rx, ry, 0, ro⟩

/-- Direction compatibility: `d : Fin 4` matches `v.orient` iff `d.val % 2 = 1 ↔ v.orient = true`. -/
def DirMatches (v : Brick) (d : Fin 4) : Prop :=
  (d.val % 2 == 1) = v.orient

/-- Rigid `C₄` frame map sending `Brick.base` to `v` (rotated by `d : Fin 4`) with vertical offset `dz`. -/
def frame4 (v : Brick) (d : Fin 4) (dz : ℤ) (b : Brick) : Brick :=
  let r0 := Brick.rot90^[d.val] Brick.base
  Brick.translate (v.x - r0.x) (v.y - r0.y) (v.z + dz) (Brick.rot90^[d.val] b)

/-- Place a neighbor at relative offset `j : Fin 46` on face `up` of brick `v` (oriented in `C₄` direction `d`). -/
def placeRel (v : Brick) (d : Fin 4) (up : Bool) (j : Fin 46) : Brick :=
  frame4 v d (if up then 1 else -1) (relBrick0 j)

/-- Child `C₄` direction when stepping from direction `d` via offset `j`. -/
def childDir (d : Fin 4) (j : Fin 46) : Fin 4 :=
  ⟨(d.val + if (relPos j).2.2 then 1 else 0) % 4, Nat.mod_lt _ (by omega)⟩

/-- Boolean compatibility (strict disjointness in XY) of two relative placements on the same face. -/
def compatBool (i j : Fin 46) : Bool :=
  i != j && !decide (Brick.overlapXY (relBrick0 i) (relBrick0 j))

/-- Bitmask (`Nat`) of placements compatible with `i`. -/
def compatMask (i : Fin 46) : Nat :=
  (List.finRange 46).foldl (fun acc j => if compatBool i j then acc ||| (1 <<< j.val) else acc) 0

/-- Test bit `k` of a `Nat` bitmask. -/
@[inline] def testBit (m k : Nat) : Bool := (m >>> k) &&& 1 == 1

/-- Boolean blocking predicate: does child `k` of `relBrick0 j` overlap `relBrick0 q` in XY? -/
def blockBool (q j k : Fin 46) : Bool :=
  decide (Brick.overlapXY (placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) true k) (relBrick0 q))

/-- Bitmask (`Nat`) of positions `k` in child `j`'s frame blocked by brick at offset `q` from parent. -/
def blockMask (q j : Fin 46) : Nat :=
  (List.finRange 46).foldl (fun acc k => if blockBool q j k then acc ||| (1 <<< k.val) else acc) 0

lemma frame4_base {v : Brick} {d : Fin 4} (hd : DirMatches v d) :
    frame4 v d 0 Brick.base = v := by
  rcases v with ⟨vx, vy, vz, vo⟩
  rcases d with ⟨dv, hdv⟩
  unfold DirMatches at hd
  unfold frame4 Brick.base
  interval_cases dv <;> cases vo <;> simp [Brick.rot90, Brick.translate, Brick.ly] at hd ⊢

lemma frame4_overlapXY (v : Brick) (d : Fin 4) (dz₁ dz₂ : ℤ) (a b : Brick) :
    Brick.overlapXY (frame4 v d dz₁ a) (frame4 v d dz₂ b) ↔ Brick.overlapXY a b := by
  unfold frame4
  rw [show (Brick.translate (v.x - (Brick.rot90^[d.val] Brick.base).x)
        (v.y - (Brick.rot90^[d.val] Brick.base).y) (v.z + dz₂) (Brick.rot90^[d.val] b)) =
      (Brick.translate (v.x - (Brick.rot90^[d.val] Brick.base).x)
        (v.y - (Brick.rot90^[d.val] Brick.base).y) (v.z + dz₁) (Brick.rot90^[d.val] b)).translate 0 0 (dz₂ - dz₁) by
      cases Brick.rot90^[d.val] b; simp [Brick.translate]; omega]
  have hz : ∀ (u w : Brick) (δ : ℤ), Brick.overlapXY u (w.translate 0 0 δ) ↔ Brick.overlapXY u w := by
    intro u w δ; rcases u with ⟨ux,uy,uz,uo⟩; rcases w with ⟨wx,wy,wz,wo⟩
    simp [Brick.overlapXY, Brick.translate, Brick.lx, Brick.ly]
  rw [hz, Brick.overlapXY_translate, Brick.overlapXY_rot90_iter]

lemma frame4_injective (v : Brick) (d : Fin 4) (dz : ℤ) :
    Function.Injective (frame4 v d dz) :=
  (Brick.translate_injective _ _ _).comp (Brick.rot90_iter_injective d.val)

lemma placeRel_z (v : Brick) (d : Fin 4) (up : Bool) (j : Fin 46) :
    (placeRel v d up j).z = if up then v.z + 1 else v.z - 1 := by
  have hzrot : ∀ (k : ℕ) (u : Brick), (Brick.rot90^[k] u).z = u.z := by
    intro k; induction k with
    | zero => intro u; rfl
    | succ k ih => intro u; rw [Function.iterate_succ_apply', Brick.rot90]; exact ih u
  unfold placeRel frame4 relBrick0
  rcases relPos j with ⟨rx, ry, ro⟩
  simp only [Brick.translate, hzrot]
  cases up <;> simp [sub_eq_add_neg]

lemma placeRel_dirMatches {v : Brick} {d : Fin 4} (hd : DirMatches v d) (up : Bool) (j : Fin 46) :
    DirMatches (placeRel v d up j) (childDir d j) := by
  rcases v with ⟨vx, vy, vz, vo⟩
  rcases d with ⟨dv, hdv⟩
  unfold DirMatches at hd ⊢
  obtain ⟨rx, ry, ro, hj⟩ : ∃ rx ry ro, relPos j = (rx, ry, ro) := ⟨_, _, _, rfl⟩
  unfold placeRel frame4 childDir relBrick0
  simp only [hj]
  interval_cases dv <;> cases vo <;> cases ro <;> simp [Brick.rot90, Brick.translate] at hd ⊢

lemma relPos_injective : Function.Injective relPos := by
  decide +kernel

lemma placeRel_injective (v : Brick) (d : Fin 4) (up : Bool) :
    Function.Injective (placeRel v d up) := by
  intro i j hij
  have hrb := frame4_injective v d (if up then 1 else -1) hij
  apply relPos_injective
  unfold relBrick0 at hrb
  rcases hi : relPos i with ⟨xi, yi, oi⟩
  rcases hj : relPos j with ⟨xj, yj, oj⟩
  rw [hi, hj] at hrb
  simp only [Brick.mk.injEq] at hrb
  rcases hrb with ⟨rfl, rfl, _, rfl⟩
  rfl

lemma relBrick0_overlap_base (j : Fin 46) : Brick.overlapXY Brick.base (relBrick0 j) := by
  decide +kernel +revert

lemma placeRel_adjacent {v : Brick} {d : Fin 4} (hd : DirMatches v d) (up : Bool) (j : Fin 46) :
    Brick.adjacent v (placeRel v d up j) := by
  refine ⟨?_, ?_⟩
  · rw [placeRel_z]; cases up <;> simp
  · conv_lhs => rw [← frame4_base hd]
    unfold placeRel
    rw [frame4_overlapXY]
    exact relBrick0_overlap_base j

/-- Exact `C₄` equivariant frame composition: `placeRel (placeRel v d up₁ j) (childDir d j) up₂ k`
equals `frame4 v d (dz₁ + dz₂) (placeRel (relBrick0 j) (childDir 0 j) up₂ k)`! -/
lemma placeRel_placeRel_eq_frame4 (v : Brick) (d : Fin 4) (up₁ up₂ : Bool) (j k : Fin 46) :
    placeRel (placeRel v d up₁ j) (childDir d j) up₂ k =
      frame4 v d (if up₁ then 1 else -1)
        (placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) up₂ k) := by
  rcases v with ⟨vx, vy, vz, vo⟩
  rcases d with ⟨dv, hdv⟩
  obtain ⟨xj, yj, oj, hj⟩ : ∃ xj yj oj, relPos j = (xj, yj, oj) := ⟨_, _, _, rfl⟩
  obtain ⟨xk, yk, ok, hk⟩ : ∃ xk yk ok, relPos k = (xk, yk, ok) := ⟨_, _, _, rfl⟩
  unfold placeRel frame4 childDir relBrick0
  simp only [hj, hk]
  interval_cases dv <;> cases up₁ <;> cases up₂ <;> cases oj <;> cases ok <;>
    simp [Brick.rot90, Brick.translate, Brick.base, Brick.ly] <;> omega

lemma revOff_spec_base (j : Fin 46) :
    placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) false (revOff j) = ⟨0, 0, -1, false⟩ := by
  decide +kernel +revert

lemma placeRel_rev {v : Brick} {d : Fin 4} (hd : DirMatches v d) (up : Bool) (j : Fin 46) :
    placeRel (placeRel v d up j) (childDir d j) (!up) (revOff j) = v := by
  rw [placeRel_placeRel_eq_frame4]
  have hxy : placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) (!up) (revOff j) =
      ⟨0, 0, if !up then 1 else -1, false⟩ := by
    have h0 := revOff_spec_base j
    have hz := placeRel_z (relBrick0 j) (childDir ⟨0, by omega⟩ j) (!up) (revOff j)
    have hsame_xy : ∀ b1 b2 : Bool,
        (placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) b1 (revOff j)).x =
        (placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) b2 (revOff j)).x ∧
        (placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) b1 (revOff j)).y =
        (placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) b2 (revOff j)).y ∧
        (placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) b1 (revOff j)).orient =
        (placeRel (relBrick0 j) (childDir ⟨0, by omega⟩ j) b2 (revOff j)).orient := by
      intro b1 b2; unfold placeRel frame4; simp [Brick.translate]
    rcases hsame_xy (!up) false with ⟨hx, hy, ho⟩
    ext
    · rw [hx, h0]
    · rw [hy, h0]
    · rw [hz]; unfold relBrick0; rcases relPos j with ⟨xj, yj, oj⟩; cases up <;> simp
    · rw [ho, h0]
  rw [hxy]
  have hstep : frame4 v d (if up then 1 else -1) ⟨0, 0, if !up then 1 else -1, false⟩ =
      frame4 v d 0 Brick.base := by
    unfold frame4 Brick.base
    rcases d with ⟨dv, hdv⟩
    interval_cases dv <;> cases up <;> simp [Brick.rot90, Brick.translate, Brick.ly]
  rw [hstep, frame4_base hd]

lemma placeRel_overlapXY_iff (v : Brick) (d : Fin 4) (up₁ up₂ : Bool) (i j : Fin 46) :
    Brick.overlapXY (placeRel v d up₁ i) (placeRel v d up₂ j) ↔ Brick.overlapXY (relBrick0 i) (relBrick0 j) := by
  unfold placeRel
  rw [frame4_overlapXY]

lemma placeRel_disjoint_iff (v : Brick) (d : Fin 4) (up : Bool) (i j : Fin 46) :
    (i ≠ j ∧ Brick.disjoint3D (placeRel v d up i) (placeRel v d up j)) ↔ compatBool i j = true := by
  unfold compatBool
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [Brick.disjoint3D, placeRel_z, placeRel_z, placeRel_overlapXY_iff]
  simp

lemma placeRel_block_iff (v : Brick) (d : Fin 4) (up₁ up₂ up₃ : Bool) (q j k : Fin 46) :
    Brick.overlapXY (placeRel (placeRel v d up₁ j) (childDir d j) up₂ k) (placeRel v d up₃ q) ↔
      blockBool q j k = true := by
  rw [placeRel_placeRel_eq_frame4]
  change Brick.overlapXY (frame4 v d _ _) (frame4 v d _ (relBrick0 q)) ↔ _
  rw [frame4_overlapXY]
  unfold blockBool
  rw [decide_eq_true_eq]
  have hxy : ∀ (a b : Brick), a.x = b.x → a.y = b.y → a.orient = b.orient →
      (Brick.overlapXY a (relBrick0 q) ↔ Brick.overlapXY b (relBrick0 q)) := by
    intro a b hx hy ho
    simp only [Brick.overlapXY, Brick.lx, Brick.ly, hx, hy, ho]
  apply hxy <;> (unfold placeRel frame4; simp [Brick.translate])

/-- Every brick adjacent to `v` (with matching `d : Fin 4`) equals `placeRel v d up j` for some `(up, j)`. -/
lemma exists_placeRel_of_adjacent {v u : Brick} {d : Fin 4} (hd : DirMatches v d)
    (hadj : Brick.adjacent v u) :
    ∃ (up : Bool) (j : Fin 46), u = placeRel v d up j := by
  rcases hadj with ⟨hz, ho⟩
  have hup : ∃ up : Bool, u.z = if up then v.z + 1 else v.z - 1 := by
    rcases hz with h1 | h1
    · exact ⟨true, by simp; omega⟩
    · exact ⟨false, by simp; omega⟩
  rcases hup with ⟨up, hzu⟩
  -- Pull `u` back to base frame by inverse of `frame4 v d (if up then 1 else -1)`!
  let r0 := Brick.rot90^[d.val] Brick.base
  let kinv : ℕ := (4 - d.val) % 4
  let u0 := Brick.rot90^[kinv] (u.translate (-(v.x - r0.x)) (-(v.y - r0.y)) (-(v.z + if up then 1 else -1)))
  have hu_eq : frame4 v d (if up then 1 else -1) u0 = u := by
    unfold frame4
    dsimp only [u0, r0, kinv]
    rcases d with ⟨dv, hdv⟩
    rcases u with ⟨ux, uy, uz, uo⟩
    interval_cases dv <;> cases uo <;> simp [Brick.rot90, Brick.translate, Brick.base, Brick.ly] <;> omega
  have hu0_z : u0.z = 0 := by
    have hzrot : ∀ (k : ℕ) (w : Brick), (Brick.rot90^[k] w).z = w.z := by
      intro k; induction k with
      | zero => intro w; rfl
      | succ k ih => intro w; rw [Function.iterate_succ_apply', Brick.rot90]; exact ih w
    dsimp only [u0]; rw [hzrot]; simp only [Brick.translate]; cases up <;> simp at hzu ⊢ <;> omega
  have hu0_ov : Brick.overlapXY Brick.base u0 := by
    rw [← frame4_overlapXY v d 0 (if up then 1 else -1) Brick.base u0, frame4_base hd, hu_eq]
    exact ho
  have hbounds : (if u0.orient then -1 ≤ u0.x ∧ u0.x ≤ 3 ∧ -3 ≤ u0.y ∧ u0.y ≤ 1
                  else -3 ≤ u0.x ∧ u0.x ≤ 3 ∧ -1 ≤ u0.y ∧ u0.y ≤ 1) := by
    rcases u0 with ⟨ux, uy, uz, uo⟩
    cases uo <;> simp [Brick.overlapXY, Brick.base, Brick.lx, Brick.ly] at hu0_ov ⊢ <;> omega
  have hmem : ∀ (a b : ℤ) (c : Bool),
      (if c then -1 ≤ a ∧ a ≤ 3 ∧ -3 ≤ b ∧ b ≤ 1 else -3 ≤ a ∧ a ≤ 3 ∧ -1 ≤ b ∧ b ≤ 1) →
      ∃ j : Fin 46, relPos j = (a, b, c) := by
    intro a b c hb
    have ha : a + 3 ≥ 0 ∧ a + 3 ≤ 6 := by cases c <;> simp at hb <;> omega
    have hbb : b + 3 ≥ 0 ∧ b + 3 ≤ 4 := by cases c <;> simp at hb <;> omega
    let ia : Fin 7 := ⟨(a + 3).toNat, by omega⟩
    let ib : Fin 5 := ⟨(b + 3).toNat, by omega⟩
    have hfin : ∀ (x : Fin 7) (y : Fin 5) (o : Bool),
        (if o then 2 ≤ x.val ∧ x.val ≤ 6 ∧ 0 ≤ y.val ∧ y.val ≤ 4
         else 0 ≤ x.val ∧ x.val ≤ 6 ∧ 2 ≤ y.val ∧ y.val ≤ 4) →
        ∃ j : Fin 46, relPos j = ((x.val : ℤ) - 3, (y.val : ℤ) - 3, o) := by
      decide +kernel
    have hcond : (if c then 2 ≤ ia.val ∧ ia.val ≤ 6 ∧ 0 ≤ ib.val ∧ ib.val ≤ 4
                  else 0 ≤ ia.val ∧ ia.val ≤ 6 ∧ 2 ≤ ib.val ∧ ib.val ≤ 4) := by
      dsimp [ia, ib]; cases c <;> simp at hb ⊢ <;> omega
    obtain ⟨j, hj⟩ := hfin ia ib c hcond
    refine ⟨j, ?_⟩
    rw [hj]; dsimp [ia, ib]; ext <;> simp <;> omega
  obtain ⟨j, hj⟩ := hmem u0.x u0.y u0.orient hbounds
  refine ⟨up, j, ?_⟩
  have hrb : relBrick0 j = u0 := by
    unfold relBrick0; rw [hj]; ext <;> simp [hu0_z]
  unfold placeRel
  rw [hrb, hu_eq]

lemma testBit_foldl_or (f : Fin 46 → Bool) (l : List (Fin 46)) (acc : Nat) (k : Fin 46)
    (hl : l.Nodup) :
    testBit (l.foldl (fun a x => if f x then a ||| (1 <<< x.val) else a) acc) k.val =
      (testBit acc k.val || (decide (k ∈ l) && f k)) := by
  induction l generalizing acc with
  | nil => simp [testBit]
  | cons x xs ih =>
    have hnd : xs.Nodup := (List.nodup_cons.mp hl).2
    have hnx : x ∉ xs := (List.nodup_cons.mp hl).1
    simp only [List.foldl_cons]
    rw [ih _ hnd]
    have hstep : testBit (if f x then acc ||| (1 <<< x.val) else acc) k.val =
        (testBit acc k.val || (decide (k = x) && f x)) := by
      unfold testBit
      cases hfx : f x
      · simp
      · simp only [↓reduceIte, Bool.and_true]
        by_cases hkx : k = x
        · subst hkx
          simp only [decide_true, Bool.or_true, beq_iff_eq]
          have hbit : (((acc ||| (1 <<< k.val)) >>> k.val) &&& 1) = 1 := by
            rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
            have h1 : ((1 <<< k.val) >>> k.val) = 1 := by
              rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul, Nat.div_self (Nat.two_pow_pos _)]
            rw [h1]
            have h2 : (acc >>> k.val) &&& 1 = 0 ∨ (acc >>> k.val) &&& 1 = 1 := by
              have := Nat.and_one_is_mod (acc >>> k.val); omega
            rcases h2 with h0 | h1'
            · simp [h0]
            · simp [h1']
          exact hbit
        · simp only [decide_eq_false hkx, Bool.or_false]
          have hne : x.val ≠ k.val := fun h => hkx (Fin.ext h.symm)
          have hzero : (((1 <<< x.val) >>> k.val) &&& 1) = 0 := by
            rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : 2 ^ x.val < 2 ^ k.val := Nat.pow_lt_pow_right (by omega) hlt
              rw [Nat.div_eq_of_lt this]
            · have hex : ∃ d, x.val = k.val + (d + 1) := ⟨x.val - k.val - 1, by omega⟩
              rcases hex with ⟨d, hd⟩
              rw [hd, pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), pow_succ]; omega
          rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hzero, Nat.or_zero]
    rw [hstep]
    by_cases hkx : k = x
    · subst hkx; simp [hnx]
    · simp [hkx]

lemma testBit_compatMask (i j : Fin 46) : testBit (compatMask i) j.val = compatBool i j := by
  unfold compatMask
  rw [testBit_foldl_or _ _ _ _ (List.nodup_finRange 46)]
  simp [testBit]

lemma testBit_blockMask (q j k : Fin 46) : testBit (blockMask q j) k.val = blockBool q j k := by
  unfold blockMask
  rw [testBit_foldl_or _ _ _ _ (List.nodup_finRange 46)]
  simp [testBit]

end LegoMu
