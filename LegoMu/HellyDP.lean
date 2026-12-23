/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LocalFrame
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace LegoMu

/-- Trace of placement `j : Fin 46` inside the canonical `2 × 4` footprint `[0, 4) × {0, 1}`:
`(rowMask, c0, c1)` where `rowMask ∈ {1 (row 0), 2 (row 1), 3 (both)}`, `0 ≤ c0 < c1 ≤ 4`. -/
def relTrace (j : Fin 46) : Nat × Nat × Nat :=
  let (rx, ry, ro) := relPos j
  let lx : ℤ := if ro then 2 else 4
  let ly : ℤ := if ro then 4 else 2
  let c0 : Nat := (max 0 rx).toNat
  let c1 : Nat := (min 4 (rx + lx)).toNat
  let r0 : Nat := if ry ≤ 0 ∧ 0 < ry + ly then 1 else 0
  let r1 : Nat := if ry ≤ 1 ∧ 1 < ry + ly then 2 else 0
  (r0 + r1, c0, c1)

/-- Two traces intersect iff they share a row and their column intervals overlap. -/
def traceOverlap (t₁ t₂ : Nat × Nat × Nat) : Bool :=
  ((t₁.1 &&& t₂.1) != 0) && (t₁.2.1 < t₂.2.2) && (t₂.2.1 < t₁.2.2)

/-- Helly's theorem on the `2 × 4` face: two placements adjacent to `Brick.base` overlap in XY
iff their traces inside `[0, 4) × {0, 1}` intersect! -/
lemma helly_trace_iff (i j : Fin 46) :
    decide (Brick.overlapXY (relBrick0 i) (relBrick0 j)) = traceOverlap (relTrace i) (relTrace j) := by
  decide +kernel +revert

lemma relTrace_valid (j : Fin 46) :
    let (rt, c0, c1) := relTrace j
    (rt = 1 ∨ rt = 2 ∨ rt = 3) ∧ c0 < c1 ∧ c1 ≤ 4 := by
  decide +kernel +revert

/-- A subset `S : Finset (Fin 46)` is pairwise compatible (no two bricks overlap in XY). -/
def IsIndepFace (S : Finset (Fin 46)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → compatBool i j = true

instance (S : Finset (Fin 46)) : Decidable (IsIndepFace S) := by
  unfold IsIndepFace; infer_instance

/-- All subsets `S ⊆ Fin 46` that are pairwise non-overlapping and lie strictly inside the
remaining frontier region `[i, 4) × {0} ∪ [j, 4) × {1}`. -/
def FitsFrontier (i j : Nat) (k : Fin 46) : Bool :=
  let (rt, c0, _) := relTrace k
  match rt with
  | 1 => i ≤ c0
  | 2 => j ≤ c0
  | _ => i ≤ c0 && j ≤ c0

/-- Strict CBV forcing combinator for `Nat` inside the Lean kernel (`decide +kernel`):
forces evaluation of `n` before passing it to continuation `k`, preventing exponential
re-evaluation of DAG `let` bindings in both kernel reduction and kernel typechecking. -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

lemma forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

lemma forceNat_bind {α : Type} (n : Nat) (k : Nat → α) (P : α → Prop)
    (h : ∀ x, x = n → P (k x)) : P (forceNat n k) := by
  rw [forceNat_eq]; exact h n rfl

/-- Exact integer 4-column DP with denominator `Q`:
computes `Q^8 * ∑_{S indep} ∏_{k ∈ S} (W k / Q)`. -/
def dpFaceInt (W : Fin 46 → Nat) (Q : Nat) : Nat :=
  let bucket (rt c0 c1 : Nat) : Nat :=
    (List.finRange 46).foldl (fun acc k =>
      if relTrace k == (rt, c0, c1) then acc + W k else acc) 0
  let t1_01 := bucket 1 0 1; let t1_02 := bucket 1 0 2; let t1_03 := bucket 1 0 3; let t1_04 := bucket 1 0 4
  let t1_12 := bucket 1 1 2; let t1_13 := bucket 1 1 3; let t1_14 := bucket 1 1 4
  let t1_23 := bucket 1 2 3; let t1_24 := bucket 1 2 4; let t1_34 := bucket 1 3 4
  let t2_01 := bucket 2 0 1; let t2_02 := bucket 2 0 2; let t2_03 := bucket 2 0 3; let t2_04 := bucket 2 0 4
  let t2_12 := bucket 2 1 2; let t2_13 := bucket 2 1 3; let t2_14 := bucket 2 1 4
  let t2_23 := bucket 2 2 3; let t2_24 := bucket 2 2 4; let t2_34 := bucket 2 3 4
  let t12_01 := bucket 3 0 1; let t12_02 := bucket 3 0 2; let t12_03 := bucket 3 0 3; let t12_04 := bucket 3 0 4
  let t12_12 := bucket 3 1 2; let t12_13 := bucket 3 1 3; let t12_14 := bucket 3 1 4
  let t12_23 := bucket 3 2 3; let t12_24 := bucket 3 2 4; let t12_34 := bucket 3 3 4
  forceNat (Q * Q) fun Q2 =>
  forceNat (Q2 * Q) fun Q3 =>
  forceNat (Q3 * Q2) fun Q5 =>
  forceNat (Q5 * Q2) fun Q7 =>
  forceNat 1 fun f44 =>
  forceNat (Q * f44 + t1_34 * f44) fun f34 =>
  forceNat (Q * f44 + t2_34 * f44) fun f43 =>
  forceNat (Q * f43 + t1_34 * f43 + t12_34 * Q * f44) fun f33 =>
  forceNat (Q * f34 + t1_23 * f34 + t1_24 * Q * f44) fun f24 =>
  forceNat (Q * f43 + t2_23 * f43 + t2_24 * Q * f44) fun f42 =>
  forceNat (Q * f33 + t1_23 * f33 + t1_24 * Q * f43) fun f23 =>
  forceNat (Q * f33 + t2_23 * f33 + t2_24 * Q * f34) fun f32 =>
  forceNat (Q * f32 + t1_23 * f32 + t1_24 * Q * f42 + t12_23 * Q * f33 + t12_24 * Q3 * f44) fun f22 =>
  forceNat (Q * f24 + t1_12 * f24 + t1_13 * Q * f34 + t1_14 * Q2 * f44) fun f14 =>
  forceNat (Q * f42 + t2_12 * f42 + t2_13 * Q * f43 + t2_14 * Q2 * f44) fun f41 =>
  forceNat (Q * f23 + t1_12 * f23 + t1_13 * Q * f33 + t1_14 * Q2 * f43) fun f13 =>
  forceNat (Q * f32 + t2_12 * f32 + t2_13 * Q * f33 + t2_14 * Q2 * f34) fun f31 =>
  forceNat (Q * f22 + t1_12 * f22 + t1_13 * Q * f32 + t1_14 * Q2 * f42) fun f12 =>
  forceNat (Q * f22 + t2_12 * f22 + t2_13 * Q * f23 + t2_14 * Q2 * f24) fun f21 =>
  forceNat (Q * f21 + t1_12 * f21 + t1_13 * Q * f31 + t1_14 * Q2 * f41
              + t12_12 * Q * f22 + t12_13 * Q3 * f33 + t12_14 * Q5 * f44) fun f11 =>
  forceNat (Q * f41 + t2_01 * f41 + t2_02 * Q * f42 + t2_03 * Q2 * f43 + t2_04 * Q3 * f44) fun f40 =>
  forceNat (Q * f31 + t2_01 * f31 + t2_02 * Q * f32 + t2_03 * Q2 * f33 + t2_04 * Q3 * f34) fun f30 =>
  forceNat (Q * f21 + t2_01 * f21 + t2_02 * Q * f22 + t2_03 * Q2 * f23 + t2_04 * Q3 * f24) fun f20 =>
  forceNat (Q * f11 + t2_01 * f11 + t2_02 * Q * f12 + t2_03 * Q2 * f13 + t2_04 * Q3 * f14) fun f10 =>
  Q * f10 + t1_01 * f10 + t1_02 * Q * f20 + t1_03 * Q2 * f30 + t1_04 * Q3 * f40
    + t12_01 * Q * f11 + t12_02 * Q3 * f22 + t12_03 * Q5 * f33 + t12_04 * Q7 * f44

/-- Real-valued recursive frontier DP `dpRec w i j` matching the exact subset sum over
`{S : Finset (Fin 46) | IsIndepFace S ∧ ∀ k ∈ S, FitsFrontier i j k}`! -/
def bucketReal (w : Fin 46 → ℝ) (rt c0 c1 : Nat) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin 46 => relTrace k == (rt, c0, c1)), w k

/-- Exact frontier sum over all independent subsets fitting in `[i, 4)×{0} ∪ [j, 4)×{1}`. -/
def frontierSum (w : Fin 46 → ℝ) (i j : Nat) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin 46))).filter
    (fun S => IsIndepFace S ∧ ∀ k ∈ S, FitsFrontier i j k = true), ∏ k ∈ S, w k

lemma foldl_bucket_eq (W : Fin 46 → Nat) (Q : Nat) (rt c0 c1 : Nat) :
    (((List.finRange 46).foldl (fun acc k =>
      if relTrace k == (rt, c0, c1) then acc + W k else acc) 0 : Nat) : ℝ) / (Q : ℝ) =
      bucketReal (fun k => (W k : ℝ) / (Q : ℝ)) rt c0 c1 := by
  have hfold : ∀ (l : List (Fin 46)) (init : Nat),
      (l.foldl (fun acc k => if relTrace k == (rt, c0, c1) then acc + W k else acc) init : Nat) =
      init + (l.filter (fun k => relTrace k == (rt, c0, c1))).foldl (fun acc k => acc + W k) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.filter_cons]
      cases h : (relTrace x == (rt, c0, c1))
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, ih, List.foldl_cons, Nat.zero_add]
        have hshift : ∀ (ys : List (Fin 46)) (a : Nat),
            ys.foldl (fun acc k => acc + W k) a = a + ys.foldl (fun acc k => acc + W k) 0 := by
          intro ys; induction ys with
          | nil => intro a; simp
          | cons y ys ihy =>
            intro a; simp only [List.foldl_cons, Nat.zero_add]
            rw [ihy (a + W y), ihy (W y)]; omega
        rw [hshift _ (W x)]; omega
  have hsum : ∀ (l : List (Fin 46)), l.Nodup →
      ((l.foldl (fun acc k => acc + W k) 0 : Nat) : ℝ) = ∑ k ∈ l.toFinset, (W k : ℝ) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.foldl_cons, Nat.zero_add, List.toFinset_cons]
      have hshift : ∀ (ys : List (Fin 46)) (a : Nat),
          ys.foldl (fun acc k => acc + W k) a = a + ys.foldl (fun acc k => acc + W k) 0 := by
        intro ys; induction ys with
        | nil => intro a; simp
        | cons y ys ihy =>
          intro a; simp only [List.foldl_cons, Nat.zero_add]
          rw [ihy (a + W y), ihy (W y)]; omega
      rw [hshift xs (W x), Nat.cast_add, ih hnd', Finset.sum_insert (by simpa using hx)]
  rw [hfold, Nat.zero_add, hsum _ ((List.nodup_finRange 46).filter _)]
  have hset : ((List.finRange 46).filter (fun k => relTrace k == (rt, c0, c1))).toFinset =
      Finset.univ.filter (fun k : Fin 46 => relTrace k == (rt, c0, c1)) := by
    ext k; simp
  rw [hset, bucketReal, div_eq_mul_inv, Finset.sum_mul]; simp only [div_eq_mul_inv]

-- Now prove the exact recurrence relations for `frontierSum w i j`!
lemma frontierSum_44 (w : Fin 46 → ℝ) : frontierSum w 4 4 = 1 := by
  unfold frontierSum
  have hfilt : (Finset.univ : Finset (Finset (Fin 46))).filter
      (fun S => IsIndepFace S ∧ ∀ k ∈ S, FitsFrontier 4 4 k = true) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hfit⟩
      by_contra hne
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hfk := hfit k hk
      have hv := relTrace_valid k
      unfold FitsFrontier at hfk
      rcases htr : relTrace k with ⟨rt, c0, c1⟩
      rw [htr] at hfk hv
      rcases hv with ⟨hrt | hrt | hrt, hc0, hc1⟩ <;> subst hrt <;> simp at hfk <;> omega
    · rintro rfl
      exact ⟨fun i hi => by simp at hi, fun k hk => by simp at hk⟩
  rw [hfilt, Finset.sum_singleton, Finset.prod_empty]

/-- Step lemma for `i < j ≤ 4`: partition valid subsets in `[i,4)×{0} ∪ [j,4)×{1}` by whether
cell `(i, 0)` is uncovered (`frontierSum w (i+1) j`) or covered by a unique row-0 brick `[i, c1)`
(`bucketReal w 1 i c1 * frontierSum w c1 j`). -/
lemma frontierSum_lt {w : Fin 46 → ℝ} {i j : Nat} (hij : i < j) (_hj : j ≤ 4) :
    frontierSum w i j = frontierSum w (i + 1) j +
      ∑ c1 ∈ Finset.Icc (i + 1) 4, bucketReal w 1 i c1 * frontierSum w c1 j := by
  -- Every S fitting (i, j) has at most ONE brick k with c0 = i (since j > i, no row-1 or both-row brick can have c0 = i!).
  have hno_other : ∀ k : Fin 46, FitsFrontier i j k = true → (relTrace k).2.1 = i → (relTrace k).1 = 1 := by
    intro k hfit hc0
    have hv := relTrace_valid k
    unfold FitsFrontier at hfit
    rcases htr : relTrace k with ⟨rt, a, b⟩
    rw [htr] at hfit hv hc0; dsimp at hc0; subst hc0
    rcases hv with ⟨rfl | rfl | rfl, _, _⟩
    · rfl
    · simp at hfit; omega
    · simp at hfit; omega
  -- Define the active set of placements starting at column `i` on row 0:
  let A : Finset (Fin 46) := Finset.univ.filter (fun k => (relTrace k).1 = 1 ∧ (relTrace k).2.1 = i)
  -- Helper: for any k ∈ A with c1 = (relTrace k).2.2, a brick m fitting (i, j) is compatible with k
  -- iff m fits (c1, j)!
  have hcompat_fit : ∀ k ∈ A, ∀ m : Fin 46, FitsFrontier i j m = true → m ≠ k →
      (compatBool k m = true ↔ FitsFrontier (relTrace k).2.2 j m = true) := by
    intro k hk m hfm hne
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    unfold compatBool
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, hne.symm, not_false_eq_true, true_and]
    rw [← decide_eq_false_iff_not, helly_trace_iff]
    unfold traceOverlap FitsFrontier at hfm ⊢
    have hvk := relTrace_valid k; have hvm := relTrace_valid m
    rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
    rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
    rw [hrk] at hk hvk; rw [hrm] at hfm hvm
    dsimp only at hk ⊢
    rcases hk with ⟨rfl, rfl⟩
    rcases hvm with ⟨rfl | rfl | rfl, hm0, hm1⟩ <;> simp at hfm ⊢ <;> omega
  -- Partition `FS(i, j)` into `FS(i+1, j)` (S ∩ A = ∅) and fibers `{S | k ∈ S}` for `k ∈ A`!
  let FS (a b : Nat) := (Finset.univ : Finset (Finset (Fin 46))).filter
    (fun S => IsIndepFace S ∧ ∀ k ∈ S, FitsFrontier a b k = true)
  have hpart : FS i j = FS (i + 1) j ∪ A.biUnion (fun k => (FS (relTrace k).2.2 j).image (insert k)) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, FS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hind, hfit⟩
      by_cases hex : ∃ k ∈ S, k ∈ A
      · right
        rcases hex with ⟨k, hkS, hkA⟩
        refine ⟨k, hkA, S.erase k, ⟨?_, ?_⟩, Finset.insert_erase hkS⟩
        · intro a ha b hb hab
          exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
        · intro m hm
          have hmS := Finset.mem_of_mem_erase hm
          have hne := (Finset.mem_erase.mp hm).1
          exact (hcompat_fit k hkA m (hfit m hmS) hne).mp (hind k hkS m hmS hne.symm)
      · left
        refine ⟨hind, fun m hmS => ?_⟩
        have hfm := hfit m hmS
        have hnotA : m ∉ A := fun h => hex ⟨m, hmS, h⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotA
        have hvm := relTrace_valid m
        unfold FitsFrontier at hfm ⊢
        rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
        rw [hrm] at hfm hvm hnotA
        dsimp only at hnotA
        rcases hvm with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at hfm ⊢
        · have : m0 ≠ i := hnotA rfl; omega
        · exact hfm
        · refine ⟨by omega, hfm.2⟩
    · rintro (⟨hind, hfit⟩ | ⟨k, hkA, T, ⟨hindT, hfitT⟩, rfl⟩)
      · refine ⟨hind, fun m hm => ?_⟩
        have hfm := hfit m hm
        have hvm := relTrace_valid m
        unfold FitsFrontier at hfm ⊢
        rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
        rw [hrm] at hfm hvm
        rcases hvm with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at hfm ⊢ <;> omega
      · have hvk := relTrace_valid k
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
        have hfk : FitsFrontier i j k = true := by
          unfold FitsFrontier; rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
          rw [hrk] at hkA; dsimp at hkA; rw [hkA.1, hkA.2]; simp
        have hfitT' : ∀ m ∈ T, FitsFrontier i j m = true := by
          intro m hm
          have hfm := hfitT m hm
          have hvm := relTrace_valid m
          unfold FitsFrontier at hfm ⊢
          rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
          rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
          rw [hrk] at hfm hkA hvk; rw [hrm] at hfm hvm; dsimp at hkA hfm
          rcases hvm with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at hfm ⊢ <;> omega
        have hk_not_T : k ∉ T := by
          intro hkT
          have hfm := hfitT k hkT
          unfold FitsFrontier at hfm
          rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
          rw [hrk] at hfm hkA hvk; dsimp at hkA; rw [hkA.1, hkA.2] at hfm hvk
          simp at hfm; omega
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haT <;> rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact absurd rfl hab
          · exact (hcompat_fit a (by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkA) b (hfitT' b hbT) hab.symm).mpr (hfitT b hbT)
          · have h1 := (hcompat_fit b (by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkA) a (hfitT' a haT) hab).mpr (hfitT a haT)
            unfold compatBool at h1 ⊢
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not] at h1 ⊢
            exact ⟨h1.1.symm, fun h => h1.2 (Brick.overlapXY_symm h)⟩
          · exact hindT a haT b hbT hab
        · intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hmT
          · exact hfk
          · exact hfitT' m hmT
  -- Check disjointness of the union and biUnion!
  have hdisj_top : Disjoint (FS (i + 1) j) (A.biUnion (fun k => (FS (relTrace k).2.2 j).image (insert k))) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [Finset.mem_biUnion, Finset.mem_image] at hS2
    rcases hS2 with ⟨k, hkA, T, _, rfl⟩
    have hfk := (Finset.mem_filter.mp hS1).2.2 k (Finset.mem_insert_self k T)
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
    unfold FitsFrontier at hfk
    rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
    rw [hrk] at hfk hkA; dsimp at hkA; rw [hkA.1, hkA.2] at hfk
    simp at hfk
  have hdisj_A : Set.PairwiseDisjoint (A : Set (Fin 46)) (fun k => (FS (relTrace k).2.2 j).image (insert k)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨T₂, _, hEq⟩
    have hk₂_in : k₂ ∈ insert k₁ T₁ := hEq ▸ Finset.mem_insert_self k₂ T₂
    have hk₂_T₁ : k₂ ∈ T₁ := (Finset.mem_insert.mp hk₂_in).resolve_left hne.symm
    have hfit2 := (Finset.mem_filter.mp hT₁).2.2 k₂ hk₂_T₁
    have hv1 := relTrace_valid k₁
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    unfold FitsFrontier at hfit2
    rcases hr1 : relTrace k₁ with ⟨rt1, a0, a1⟩
    rcases hr2 : relTrace k₂ with ⟨rt2, b0, b1⟩
    rw [hr1] at hfit2 hk₁ hv1; rw [hr2] at hfit2 hk₂; dsimp at hk₁ hk₂ hfit2
    rw [hk₂.1, hk₂.2] at hfit2; simp at hfit2; omega
  -- Compute sum!
  change ∑ S ∈ FS i j, ∏ m ∈ S, w m = ∑ S ∈ FS (i + 1) j, ∏ m ∈ S, w m +
    ∑ c1 ∈ Finset.Icc (i + 1) 4, bucketReal w 1 i c1 * frontierSum w c1 j
  rw [hpart, Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_A]
  congr 1
  -- For each k ∈ A, sum over (FS k1 j).image (insert k) equals w k * frontierSum w k1 j!
  have hfiber : ∀ k ∈ A, ∑ S ∈ (FS (relTrace k).2.2 j).image (insert k), ∏ m ∈ S, w m =
      w k * frontierSum w (relTrace k).2.2 j := by
    intro k hkA
    have hk_not : ∀ T ∈ FS (relTrace k).2.2 j, k ∉ T := by
      intro T hT hkT
      have hfm := (Finset.mem_filter.mp hT).2.2 k hkT
      have hvk := relTrace_valid k
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
      unfold FitsFrontier at hfm
      rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
      rw [hrk] at hfm hkA hvk; dsimp at hkA; rw [hkA.1, hkA.2] at hfm hvk
      simp at hfm; omega
    rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
      have h := congrArg (fun s => s.erase k) heq
      rwa [Finset.erase_insert (hk_not T₁ hT₁), Finset.erase_insert (hk_not T₂ hT₂)] at h)]
    change ∑ T ∈ FS (relTrace k).2.2 j, ∏ m ∈ insert k T, w m = w k * ∑ T ∈ FS (relTrace k).2.2 j, ∏ m ∈ T, w m
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.prod_insert (hk_not T hT)]
  rw [Finset.sum_congr rfl hfiber]
  -- Group `k ∈ A` by `c1 = (relTrace k).2.2 ∈ Icc (i+1) 4`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => (relTrace k).2.2) (t := Finset.Icc (i + 1) 4)]
  · apply Finset.sum_congr rfl
    intro c1 _
    have hcongr : ∀ k ∈ A.filter (fun k => (relTrace k).2.2 = c1),
        w k * frontierSum w (relTrace k).2.2 j = w k * frontierSum w c1 j := by
      intro k hk; simp only [Finset.mem_filter] at hk; rw [hk.2]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    congr 1
    unfold bucketReal
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
    rcases relTrace k with ⟨rt, a, b⟩
    simp [Prod.mk.injEq]; tauto
  · intro k hkA
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
    have hvk := relTrace_valid k; rcases hr : relTrace k with ⟨rt, a, b⟩
    rw [hr] at hkA hvk; dsimp at hkA ⊢; simp only [Finset.mem_Icc]; omega

/-- Symmetric step lemma for `j < i ≤ 4` (advancing row 1). -/
lemma frontierSum_gt {w : Fin 46 → ℝ} {i j : Nat} (hji : j < i) (_hi : i ≤ 4) :
    frontierSum w i j = frontierSum w i (j + 1) +
      ∑ c1 ∈ Finset.Icc (j + 1) 4, bucketReal w 2 j c1 * frontierSum w i c1 := by
  let A : Finset (Fin 46) := Finset.univ.filter (fun k => (relTrace k).1 = 2 ∧ (relTrace k).2.1 = j)
  have hcompat_fit : ∀ k ∈ A, ∀ m : Fin 46, FitsFrontier i j m = true → m ≠ k →
      (compatBool k m = true ↔ FitsFrontier i (relTrace k).2.2 m = true) := by
    intro k hk m hfm hne
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    unfold compatBool
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, hne.symm, not_false_eq_true, true_and]
    rw [← decide_eq_false_iff_not, helly_trace_iff]
    unfold traceOverlap FitsFrontier at hfm ⊢
    have hvk := relTrace_valid k; have hvm := relTrace_valid m
    rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
    rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
    rw [hrk] at hk hvk; rw [hrm] at hfm hvm
    dsimp only at hk ⊢
    rcases hk with ⟨rfl, rfl⟩
    rcases hvm with ⟨rfl | rfl | rfl, hm0, hm1⟩ <;> simp at hfm ⊢ <;> omega
  let FS (a b : Nat) := (Finset.univ : Finset (Finset (Fin 46))).filter
    (fun S => IsIndepFace S ∧ ∀ k ∈ S, FitsFrontier a b k = true)
  have hpart : FS i j = FS i (j + 1) ∪ A.biUnion (fun k => (FS i (relTrace k).2.2).image (insert k)) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, FS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hind, hfit⟩
      by_cases hex : ∃ k ∈ S, k ∈ A
      · right
        rcases hex with ⟨k, hkS, hkA⟩
        refine ⟨k, hkA, S.erase k, ⟨?_, ?_⟩, Finset.insert_erase hkS⟩
        · intro a ha b hb hab
          exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
        · intro m hm
          have hmS := Finset.mem_of_mem_erase hm
          have hne := (Finset.mem_erase.mp hm).1
          exact (hcompat_fit k hkA m (hfit m hmS) hne).mp (hind k hkS m hmS hne.symm)
      · left
        refine ⟨hind, fun m hmS => ?_⟩
        have hfm := hfit m hmS
        have hnotA : m ∉ A := fun h => hex ⟨m, hmS, h⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotA
        have hvm := relTrace_valid m
        unfold FitsFrontier at hfm ⊢
        rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
        rw [hrm] at hfm hvm hnotA
        dsimp only at hnotA
        rcases hvm with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at hfm ⊢
        · exact hfm
        · have : m0 ≠ j := hnotA rfl; omega
        · refine ⟨hfm.1, by omega⟩
    · rintro (⟨hind, hfit⟩ | ⟨k, hkA, T, ⟨hindT, hfitT⟩, rfl⟩)
      · refine ⟨hind, fun m hm => ?_⟩
        have hfm := hfit m hm
        have hvm := relTrace_valid m
        unfold FitsFrontier at hfm ⊢
        rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
        rw [hrm] at hfm hvm
        rcases hvm with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at hfm ⊢ <;> omega
      · have hvk := relTrace_valid k
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
        have hfk : FitsFrontier i j k = true := by
          unfold FitsFrontier; rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
          rw [hrk] at hkA; dsimp at hkA; rw [hkA.1, hkA.2]; simp
        have hfitT' : ∀ m ∈ T, FitsFrontier i j m = true := by
          intro m hm
          have hfm := hfitT m hm
          have hvm := relTrace_valid m
          unfold FitsFrontier at hfm ⊢
          rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
          rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
          rw [hrk] at hfm hkA hvk; rw [hrm] at hfm hvm; dsimp at hkA hfm
          rcases hvm with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at hfm ⊢ <;> omega
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haT <;> rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact absurd rfl hab
          · exact (hcompat_fit a (by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkA) b (hfitT' b hbT) hab.symm).mpr (hfitT b hbT)
          · have h1 := (hcompat_fit b (by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkA) a (hfitT' a haT) hab).mpr (hfitT a haT)
            unfold compatBool at h1 ⊢
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not] at h1 ⊢
            exact ⟨h1.1.symm, fun h => h1.2 (Brick.overlapXY_symm h)⟩
          · exact hindT a haT b hbT hab
        · intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hmT
          · exact hfk
          · exact hfitT' m hmT
  have hdisj_top : Disjoint (FS i (j + 1)) (A.biUnion (fun k => (FS i (relTrace k).2.2).image (insert k))) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [Finset.mem_biUnion, Finset.mem_image] at hS2
    rcases hS2 with ⟨k, hkA, T, _, rfl⟩
    have hfk := (Finset.mem_filter.mp hS1).2.2 k (Finset.mem_insert_self k T)
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
    unfold FitsFrontier at hfk
    rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
    rw [hrk] at hfk hkA; dsimp at hkA; rw [hkA.1, hkA.2] at hfk
    simp at hfk
  have hdisj_A : Set.PairwiseDisjoint (A : Set (Fin 46)) (fun k => (FS i (relTrace k).2.2).image (insert k)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨T₂, _, hEq⟩
    have hk₂_in : k₂ ∈ insert k₁ T₁ := hEq ▸ Finset.mem_insert_self k₂ T₂
    have hk₂_T₁ : k₂ ∈ T₁ := (Finset.mem_insert.mp hk₂_in).resolve_left hne.symm
    have hfit2 := (Finset.mem_filter.mp hT₁).2.2 k₂ hk₂_T₁
    have hv1 := relTrace_valid k₁
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    unfold FitsFrontier at hfit2
    rcases hr1 : relTrace k₁ with ⟨rt1, a0, a1⟩
    rcases hr2 : relTrace k₂ with ⟨rt2, b0, b1⟩
    rw [hr1] at hfit2 hk₁ hv1; rw [hr2] at hfit2 hk₂; dsimp at hk₁ hk₂ hfit2
    rw [hk₂.1, hk₂.2] at hfit2; simp at hfit2; omega
  change ∑ S ∈ FS i j, ∏ m ∈ S, w m = ∑ S ∈ FS i (j + 1), ∏ m ∈ S, w m +
    ∑ c1 ∈ Finset.Icc (j + 1) 4, bucketReal w 2 j c1 * frontierSum w i c1
  rw [hpart, Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_A]
  congr 1
  have hfiber : ∀ k ∈ A, ∑ S ∈ (FS i (relTrace k).2.2).image (insert k), ∏ m ∈ S, w m =
      w k * frontierSum w i (relTrace k).2.2 := by
    intro k hkA
    have hk_not : ∀ T ∈ FS i (relTrace k).2.2, k ∉ T := by
      intro T hT hkT
      have hfm := (Finset.mem_filter.mp hT).2.2 k hkT
      have hvk := relTrace_valid k
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
      unfold FitsFrontier at hfm
      rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
      rw [hrk] at hfm hkA hvk; dsimp at hkA; rw [hkA.1, hkA.2] at hfm hvk
      simp at hfm; omega
    rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
      have h := congrArg (fun s => s.erase k) heq
      rwa [Finset.erase_insert (hk_not T₁ hT₁), Finset.erase_insert (hk_not T₂ hT₂)] at h)]
    change ∑ T ∈ FS i (relTrace k).2.2, ∏ m ∈ insert k T, w m = w k * ∑ T ∈ FS i (relTrace k).2.2, ∏ m ∈ T, w m
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.prod_insert (hk_not T hT)]
  rw [Finset.sum_congr rfl hfiber]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => (relTrace k).2.2) (t := Finset.Icc (j + 1) 4)]
  · apply Finset.sum_congr rfl
    intro c1 _
    have hcongr : ∀ k ∈ A.filter (fun k => (relTrace k).2.2 = c1),
        w k * frontierSum w i (relTrace k).2.2 = w k * frontierSum w i c1 := by
      intro k hk; simp only [Finset.mem_filter] at hk; rw [hk.2]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    congr 1
    unfold bucketReal
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
    rcases relTrace k with ⟨rt, a, b⟩
    simp [Prod.mk.injEq]; tauto
  · intro k hkA
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
    have hvk := relTrace_valid k; rcases hr : relTrace k with ⟨rt, a, b⟩
    rw [hr] at hkA hvk; dsimp at hkA ⊢; simp only [Finset.mem_Icc]; omega

/-- Diagonal step lemma for `i < 4`: partition valid subsets in `[i,4)×{0,1}` by whether cell
`(i, 0)` is uncovered (`frontierSum w (i+1) i`), covered by a row-0 brick `[i, c1)`
(`bucketReal w 1 i c1 * frontierSum w c1 i`), or covered by a both-row brick `[i, c1)`
(`bucketReal w 3 i c1 * frontierSum w c1 c1`). -/
lemma frontierSum_eq {w : Fin 46 → ℝ} {i : Nat} (hi : i < 4) :
    frontierSum w i i = frontierSum w (i + 1) i +
      (∑ c1 ∈ Finset.Icc (i + 1) 4, bucketReal w 1 i c1 * frontierSum w c1 i) +
      (∑ c1 ∈ Finset.Icc (i + 1) 4, bucketReal w 3 i c1 * frontierSum w c1 c1) := by
  let A : Finset (Fin 46) := Finset.univ.filter (fun k => ((relTrace k).1 = 1 ∨ (relTrace k).1 = 3) ∧ (relTrace k).2.1 = i)
  let nextI (k : Fin 46) : Nat := (relTrace k).2.2
  let nextJ (k : Fin 46) : Nat := if (relTrace k).1 = 3 then (relTrace k).2.2 else i
  have hcompat_fit : ∀ k ∈ A, ∀ m : Fin 46, FitsFrontier i i m = true → m ≠ k →
      (compatBool k m = true ↔ FitsFrontier (nextI k) (nextJ k) m = true) := by
    intro k hk m hfm hne
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    unfold compatBool
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, hne.symm, not_false_eq_true, true_and]
    rw [← decide_eq_false_iff_not, helly_trace_iff]
    have hvk := relTrace_valid k; have hvm := relTrace_valid m
    unfold traceOverlap FitsFrontier at hfm ⊢
    dsimp only [nextI, nextJ] at hfm ⊢
    have hsplit : ∀ (tk tm : Nat × Nat × Nat),
        ((match tm.1 with | 1 => decide (i ≤ tm.2.1) | 2 => decide (i ≤ tm.2.1) | _ => decide (i ≤ tm.2.1) && decide (i ≤ tm.2.1)) = true) →
        ((tk.1 = 1 ∨ tk.1 = 3) ∧ tk.2.1 = i) →
        ((tk.1 = 1 ∨ tk.1 = 2 ∨ tk.1 = 3) ∧ tk.2.1 < tk.2.2 ∧ tk.2.2 ≤ 4) →
        ((tm.1 = 1 ∨ tm.1 = 2 ∨ tm.1 = 3) ∧ tm.2.1 < tm.2.2 ∧ tm.2.2 ≤ 4) →
        (((tk.1 &&& tm.1 != 0 && decide (tk.2.1 < tm.2.2) && decide (tm.2.1 < tk.2.2)) = false) ↔
         ((match tm.1 with | 1 => decide (tk.2.2 ≤ tm.2.1) | 2 => decide ((if tk.1 = 3 then tk.2.2 else i) ≤ tm.2.1) | _ => decide (tk.2.2 ≤ tm.2.1) && decide ((if tk.1 = 3 then tk.2.2 else i) ≤ tm.2.1)) = true)) := by
      rintro ⟨rtk, k0, k1⟩ ⟨rtm, m0, m1⟩ h1 h2 h3 h4
      dsimp only at h1 h2 h3 h4 ⊢
      rcases h2 with ⟨rfl | rfl, rfl⟩ <;> rcases h4 with ⟨rfl | rfl | rfl, hm0, hm1⟩ <;> simp at h1 ⊢ <;> omega
    exact hsplit (relTrace k) (relTrace m) hfm hk (by rcases h : relTrace k with ⟨a, b, c⟩; rw [h] at hvk; exact hvk) (by rcases h : relTrace m with ⟨a, b, c⟩; rw [h] at hvm; exact hvm)
  let FS (a b : Nat) := (Finset.univ : Finset (Finset (Fin 46))).filter
    (fun S => IsIndepFace S ∧ ∀ k ∈ S, FitsFrontier a b k = true)
  have hpart : FS i i = FS (i + 1) i ∪ A.biUnion (fun k => (FS (nextI k) (nextJ k)).image (insert k)) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, FS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hind, hfit⟩
      by_cases hex : ∃ k ∈ S, k ∈ A
      · right
        rcases hex with ⟨k, hkS, hkA⟩
        refine ⟨k, hkA, S.erase k, ⟨?_, ?_⟩, Finset.insert_erase hkS⟩
        · intro a ha b hb hab
          exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
        · intro m hm
          have hmS := Finset.mem_of_mem_erase hm
          have hne := (Finset.mem_erase.mp hm).1
          exact (hcompat_fit k hkA m (hfit m hmS) hne).mp (hind k hkS m hmS hne.symm)
      · left
        refine ⟨hind, fun m hmS => ?_⟩
        have hfm := hfit m hmS
        have hnotA : m ∉ A := fun h => hex ⟨m, hmS, h⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotA
        have hvm := relTrace_valid m
        unfold FitsFrontier at hfm ⊢
        rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
        rw [hrm] at hfm hvm hnotA
        dsimp only at hnotA
        rcases hvm with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at hfm ⊢
        · have : m0 ≠ i := hnotA (Or.inl rfl); omega
        · exact hfm
        · have : m0 ≠ i := hnotA (Or.inr rfl); omega
    · rintro (⟨hind, hfit⟩ | ⟨k, hkA, T, ⟨hindT, hfitT⟩, rfl⟩)
      · refine ⟨hind, fun m hm => ?_⟩
        have hfm := hfit m hm
        have hvm := relTrace_valid m
        unfold FitsFrontier at hfm ⊢
        rcases hrm : relTrace m with ⟨rtm, m0, m1⟩
        rw [hrm] at hfm hvm
        rcases hvm with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at hfm ⊢ <;> omega
      · have hvk := relTrace_valid k
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
        have hfk : FitsFrontier i i k = true := by
          unfold FitsFrontier; rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
          rw [hrk] at hkA; dsimp at hkA; rcases hkA with ⟨rfl | rfl, rfl⟩ <;> simp
        have hfitT' : ∀ m ∈ T, FitsFrontier i i m = true := by
          intro m hm
          have hfm := hfitT m hm
          have hvm := relTrace_valid m
          unfold FitsFrontier at hfm ⊢
          dsimp only [nextI, nextJ] at hfm ⊢
          have hstep : ∀ (tk tm : Nat × Nat × Nat),
              ((match tm.1 with | 1 => decide (tk.2.2 ≤ tm.2.1) | 2 => decide ((if tk.1 = 3 then tk.2.2 else i) ≤ tm.2.1) | _ => decide (tk.2.2 ≤ tm.2.1) && decide ((if tk.1 = 3 then tk.2.2 else i) ≤ tm.2.1)) = true) →
              ((tk.1 = 1 ∨ tk.1 = 3) ∧ tk.2.1 = i) →
              ((tk.1 = 1 ∨ tk.1 = 2 ∨ tk.1 = 3) ∧ tk.2.1 < tk.2.2 ∧ tk.2.2 ≤ 4) →
              ((tm.1 = 1 ∨ tm.1 = 2 ∨ tm.1 = 3) ∧ tm.2.1 < tm.2.2 ∧ tm.2.2 ≤ 4) →
              ((match tm.1 with | 1 => decide (i ≤ tm.2.1) | 2 => decide (i ≤ tm.2.1) | _ => decide (i ≤ tm.2.1) && decide (i ≤ tm.2.1)) = true) := by
            rintro ⟨rtk, k0, k1⟩ ⟨rtm, m0, m1⟩ h1 h2 h3 h4
            dsimp only at h1 h2 h3 h4 ⊢
            rcases h2 with ⟨rfl | rfl, rfl⟩ <;> rcases h4 with ⟨rfl | rfl | rfl, _, _⟩ <;> simp at h1 ⊢ <;> omega
          exact hstep (relTrace k) (relTrace m) hfm hkA (by rcases h : relTrace k with ⟨a, b, c⟩; rw [h] at hvk; exact hvk) (by rcases h : relTrace m with ⟨a, b, c⟩; rw [h] at hvm; exact hvm)
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haT <;> rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact absurd rfl hab
          · exact (hcompat_fit a (by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkA) b (hfitT' b hbT) hab.symm).mpr (hfitT b hbT)
          · have h1 := (hcompat_fit b (by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkA) a (hfitT' a haT) hab).mpr (hfitT a haT)
            unfold compatBool at h1 ⊢
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not] at h1 ⊢
            exact ⟨h1.1.symm, fun h => h1.2 (Brick.overlapXY_symm h)⟩
          · exact hindT a haT b hbT hab
        · intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hmT
          · exact hfk
          · exact hfitT' m hmT
  have hdisj_top : Disjoint (FS (i + 1) i) (A.biUnion (fun k => (FS (nextI k) (nextJ k)).image (insert k))) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [Finset.mem_biUnion, Finset.mem_image] at hS2
    rcases hS2 with ⟨k, hkA, T, _, rfl⟩
    have hfk := (Finset.mem_filter.mp hS1).2.2 k (Finset.mem_insert_self k T)
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
    unfold FitsFrontier at hfk
    rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
    rw [hrk] at hfk hkA; dsimp at hkA; rcases hkA with ⟨rfl | rfl, rfl⟩ <;> simp at hfk
  have hdisj_A : Set.PairwiseDisjoint (A : Set (Fin 46)) (fun k => (FS (nextI k) (nextJ k)).image (insert k)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨T₂, _, hEq⟩
    have hk₂_in : k₂ ∈ insert k₁ T₁ := hEq ▸ Finset.mem_insert_self k₂ T₂
    have hk₂_T₁ : k₂ ∈ T₁ := (Finset.mem_insert.mp hk₂_in).resolve_left hne.symm
    have hfit2 := (Finset.mem_filter.mp hT₁).2.2 k₂ hk₂_T₁
    have hv1 := relTrace_valid k₁
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    unfold FitsFrontier nextI nextJ at hfit2
    rcases hr1 : relTrace k₁ with ⟨rt1, a0, a1⟩
    rcases hr2 : relTrace k₂ with ⟨rt2, b0, b1⟩
    rw [hr1] at hfit2 hk₁ hv1; rw [hr2] at hfit2 hk₂; dsimp at hk₁ hk₂ hfit2
    rcases hk₁ with ⟨rfl | rfl, rfl⟩ <;> rcases hk₂ with ⟨rfl | rfl, rfl⟩ <;> simp at hfit2 <;> omega
  change ∑ S ∈ FS i i, ∏ m ∈ S, w m = ∑ S ∈ FS (i + 1) i, ∏ m ∈ S, w m +
    (∑ c1 ∈ Finset.Icc (i + 1) 4, bucketReal w 1 i c1 * frontierSum w c1 i) +
    (∑ c1 ∈ Finset.Icc (i + 1) 4, bucketReal w 3 i c1 * frontierSum w c1 c1)
  rw [hpart, Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_A, add_assoc]
  congr 1
  have hfiber : ∀ k ∈ A, ∑ S ∈ (FS (nextI k) (nextJ k)).image (insert k), ∏ m ∈ S, w m =
      w k * frontierSum w (nextI k) (nextJ k) := by
    intro k hkA
    have hk_not : ∀ T ∈ FS (nextI k) (nextJ k), k ∉ T := by
      intro T hT hkT
      have hfm := (Finset.mem_filter.mp hT).2.2 k hkT
      have hvk := relTrace_valid k
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hkA
      unfold FitsFrontier nextI nextJ at hfm
      rcases hrk : relTrace k with ⟨rtk, k0, k1⟩
      rw [hrk] at hfm hkA hvk; dsimp at hkA hfm; rcases hkA with ⟨rfl | rfl, rfl⟩ <;> simp at hfm <;> omega
    rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
      have h := congrArg (fun s => s.erase k) heq
      rwa [Finset.erase_insert (hk_not T₁ hT₁), Finset.erase_insert (hk_not T₂ hT₂)] at h)]
    change ∑ T ∈ FS (nextI k) (nextJ k), ∏ m ∈ insert k T, w m = w k * ∑ T ∈ FS (nextI k) (nextJ k), ∏ m ∈ T, w m
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.prod_insert (hk_not T hT)]
  rw [Finset.sum_congr rfl hfiber]
  -- Split A into A1 (row 0) and A3 (both rows)
  let A1 := A.filter (fun k => (relTrace k).1 = 1)
  let A3 := A.filter (fun k => (relTrace k).1 = 3)
  have hA_split : A = A1 ∪ A3 := by
    ext k; simp only [A1, A3, Finset.mem_union, Finset.mem_filter, A, Finset.mem_univ, true_and]
    tauto
  have hA_disj : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]; intro k h1 h3
    simp only [A1, A3, Finset.mem_filter] at h1 h3; omega
  rw [hA_split, Finset.sum_union hA_disj]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => (relTrace k).2.2) (t := Finset.Icc (i + 1) 4)]
    · apply Finset.sum_congr rfl
      intro c1 _
      have hcongr : ∀ k ∈ A1.filter (fun k => (relTrace k).2.2 = c1),
          w k * frontierSum w (nextI k) (nextJ k) = w k * frontierSum w c1 i := by
        intro k hk
        simp only [A1, Finset.mem_filter] at hk
        unfold nextI nextJ; rw [hk.1.2, hk.2]; simp
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      congr 1
      unfold bucketReal; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      rcases relTrace k with ⟨rt, a, b⟩; simp [Prod.mk.injEq]; tauto
    · intro k hk; simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hvk := relTrace_valid k; rcases hr : relTrace k with ⟨rt, a, b⟩
      rw [hr] at hk hvk; dsimp at hk ⊢; simp only [Finset.mem_Icc]; omega
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => (relTrace k).2.2) (t := Finset.Icc (i + 1) 4)]
    · apply Finset.sum_congr rfl
      intro c1 _
      have hcongr : ∀ k ∈ A3.filter (fun k => (relTrace k).2.2 = c1),
          w k * frontierSum w (nextI k) (nextJ k) = w k * frontierSum w c1 c1 := by
        intro k hk
        simp only [A3, Finset.mem_filter] at hk
        unfold nextI nextJ; rw [hk.1.2, hk.2]; simp
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      congr 1
      unfold bucketReal; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp only [A3, A, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      rcases relTrace k with ⟨rt, a, b⟩; simp [Prod.mk.injEq]; tauto
    · intro k hk; simp only [A3, A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hvk := relTrace_valid k; rcases hr : relTrace k with ⟨rt, a, b⟩
      rw [hr] at hk hvk; dsimp at hk ⊢; simp only [Finset.mem_Icc]; omega

private lemma alg_lt1 {Q : Nat} (hQr : (Q : ℝ) ≠ 0) (a b c : Nat) (x : ℝ)
    (hx : (a : ℝ) / (Q : ℝ) ^ b = x) :
    ((Q * a + c * a : Nat) : ℝ) / (Q : ℝ) ^ (b + 1) = x + (c : ℝ) / (Q : ℝ) * x := by
  rw [← hx]; push_cast; field_simp [hQr]; ring

private lemma alg_lt2 {Q : Nat} (hQr : (Q : ℝ) ≠ 0) (a1 a2 c1 c2 e : Nat) (x1 x2 : ℝ)
    (h1 : (a1 : ℝ) / (Q : ℝ) ^ (e + 1) = x1) (h2 : (a2 : ℝ) / (Q : ℝ) ^ e = x2) :
    ((Q * a1 + c1 * a1 + c2 * Q * a2 : Nat) : ℝ) / (Q : ℝ) ^ (e + 2) =
      x1 + ((c1 : ℝ) / (Q : ℝ) * x1 + (c2 : ℝ) / (Q : ℝ) * x2) := by
  rw [← h1, ← h2]; push_cast; field_simp [hQr]; ring

private lemma alg_lt3 {Q : Nat} (hQr : (Q : ℝ) ≠ 0) (a1 a2 a3 c1 c2 c3 e : Nat) (x1 x2 x3 : ℝ)
    (h1 : (a1 : ℝ) / (Q : ℝ) ^ (e + 2) = x1) (h2 : (a2 : ℝ) / (Q : ℝ) ^ (e + 1) = x2)
    (h3 : (a3 : ℝ) / (Q : ℝ) ^ e = x3) :
    ((Q * a1 + c1 * a1 + c2 * Q * a2 + c3 * (Q * Q) * a3 : Nat) : ℝ) / (Q : ℝ) ^ (e + 3) =
      x1 + ((c1 : ℝ) / (Q : ℝ) * x1 + (c2 : ℝ) / (Q : ℝ) * x2 + (c3 : ℝ) / (Q : ℝ) * x3) := by
  rw [← h1, ← h2, ← h3]; push_cast; field_simp [hQr]; ring

private lemma alg_lt4 {Q : Nat} (hQr : (Q : ℝ) ≠ 0) (a1 a2 a3 a4 c1 c2 c3 c4 e : Nat)
    (x1 x2 x3 x4 : ℝ)
    (h1 : (a1 : ℝ) / (Q : ℝ) ^ (e + 3) = x1) (h2 : (a2 : ℝ) / (Q : ℝ) ^ (e + 2) = x2)
    (h3 : (a3 : ℝ) / (Q : ℝ) ^ (e + 1) = x3) (h4 : (a4 : ℝ) / (Q : ℝ) ^ e = x4) :
    ((Q * a1 + c1 * a1 + c2 * Q * a2 + c3 * (Q * Q) * a3 + c4 * ((Q * Q) * Q) * a4 : Nat) : ℝ) / (Q : ℝ) ^ (e + 4) =
      x1 + ((c1 : ℝ) / (Q : ℝ) * x1 + (c2 : ℝ) / (Q : ℝ) * x2 + (c3 : ℝ) / (Q : ℝ) * x3 + (c4 : ℝ) / (Q : ℝ) * x4) := by
  rw [← h1, ← h2, ← h3, ← h4]; push_cast; field_simp [hQr]; ring

private lemma alg_eq1 {Q : Nat} (hQr : (Q : ℝ) ≠ 0) (a1 b1 c1 d1 : Nat) (x1 y1 : ℝ)
    (h1 : (a1 : ℝ) / (Q : ℝ) ^ 1 = x1) (h2 : (b1 : ℝ) / (Q : ℝ) ^ 0 = y1) :
    ((Q * a1 + c1 * a1 + d1 * Q * b1 : Nat) : ℝ) / (Q : ℝ) ^ 2 =
      x1 + (c1 : ℝ) / (Q : ℝ) * x1 + (d1 : ℝ) / (Q : ℝ) * y1 := by
  rw [← h1, ← h2]; push_cast; field_simp [hQr]

private lemma alg_eq2 {Q : Nat} (hQr : (Q : ℝ) ≠ 0) (a1 a2 b1 b2 c1 c2 d1 d2 : Nat)
    (x1 x2 y1 y2 : ℝ)
    (h1 : (a1 : ℝ) / (Q : ℝ) ^ 3 = x1) (h2 : (a2 : ℝ) / (Q : ℝ) ^ 2 = x2)
    (h3 : (b1 : ℝ) / (Q : ℝ) ^ 2 = y1) (h4 : (b2 : ℝ) / (Q : ℝ) ^ 0 = y2) :
    ((Q * a1 + c1 * a1 + c2 * Q * a2 + d1 * Q * b1 + d2 * ((Q * Q) * Q) * b2 : Nat) : ℝ) / (Q : ℝ) ^ 4 =
      x1 + ((c1 : ℝ) / (Q : ℝ) * x1 + (c2 : ℝ) / (Q : ℝ) * x2) +
        ((d1 : ℝ) / (Q : ℝ) * y1 + (d2 : ℝ) / (Q : ℝ) * y2) := by
  rw [← h1, ← h2, ← h3, ← h4]; push_cast; field_simp [hQr]; ring

private lemma alg_eq3 {Q : Nat} (hQr : (Q : ℝ) ≠ 0)
    (a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 : Nat) (x1 x2 x3 y1 y2 y3 : ℝ)
    (h1 : (a1 : ℝ) / (Q : ℝ) ^ 5 = x1) (h2 : (a2 : ℝ) / (Q : ℝ) ^ 4 = x2) (h3 : (a3 : ℝ) / (Q : ℝ) ^ 3 = x3)
    (h4 : (b1 : ℝ) / (Q : ℝ) ^ 4 = y1) (h5 : (b2 : ℝ) / (Q : ℝ) ^ 2 = y2) (h6 : (b3 : ℝ) / (Q : ℝ) ^ 0 = y3) :
    ((Q * a1 + c1 * a1 + c2 * Q * a2 + c3 * (Q * Q) * a3 +
      d1 * Q * b1 + d2 * ((Q * Q) * Q) * b2 + d3 * (((Q * Q) * Q) * (Q * Q)) * b3 : Nat) : ℝ) / (Q : ℝ) ^ 6 =
      x1 + ((c1 : ℝ) / (Q : ℝ) * x1 + (c2 : ℝ) / (Q : ℝ) * x2 + (c3 : ℝ) / (Q : ℝ) * x3) +
        ((d1 : ℝ) / (Q : ℝ) * y1 + (d2 : ℝ) / (Q : ℝ) * y2 + (d3 : ℝ) / (Q : ℝ) * y3) := by
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]; push_cast; field_simp [hQr]; ring

private lemma alg_eq4 {Q : Nat} (hQr : (Q : ℝ) ≠ 0)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : Nat)
    (x1 x2 x3 x4 y1 y2 y3 y4 : ℝ)
    (h1 : (a1 : ℝ) / (Q : ℝ) ^ 7 = x1) (h2 : (a2 : ℝ) / (Q : ℝ) ^ 6 = x2)
    (h3 : (a3 : ℝ) / (Q : ℝ) ^ 5 = x3) (h4 : (a4 : ℝ) / (Q : ℝ) ^ 4 = x4)
    (h5 : (b1 : ℝ) / (Q : ℝ) ^ 6 = y1) (h6 : (b2 : ℝ) / (Q : ℝ) ^ 4 = y2)
    (h7 : (b3 : ℝ) / (Q : ℝ) ^ 2 = y3) (h8 : (b4 : ℝ) / (Q : ℝ) ^ 0 = y4) :
    ((Q * a1 + c1 * a1 + c2 * Q * a2 + c3 * (Q * Q) * a3 + c4 * ((Q * Q) * Q) * a4 +
      d1 * Q * b1 + d2 * ((Q * Q) * Q) * b2 + d3 * (((Q * Q) * Q) * (Q * Q)) * b3 +
      d4 * ((((Q * Q) * Q) * (Q * Q)) * (Q * Q)) * b4 : Nat) : ℝ) / (Q : ℝ) ^ 8 =
      x1 + ((c1 : ℝ) / (Q : ℝ) * x1 + (c2 : ℝ) / (Q : ℝ) * x2 + (c3 : ℝ) / (Q : ℝ) * x3 + (c4 : ℝ) / (Q : ℝ) * x4) +
        ((d1 : ℝ) / (Q : ℝ) * y1 + (d2 : ℝ) / (Q : ℝ) * y2 + (d3 : ℝ) / (Q : ℝ) * y3 + (d4 : ℝ) / (Q : ℝ) * y4) := by
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]; push_cast; field_simp [hQr]; ring

/-- Main Helly DP theorem: `(dpFaceInt W Q : ℝ) / Q^8 = ∑_{S indep} ∏_{k ∈ S} (W k / Q)`! -/
theorem dpFaceInt_eq_indep_sum (W : Fin 46 → Nat) {Q : Nat} (hQ : 0 < Q) :
    (dpFaceInt W Q : ℝ) / (Q : ℝ) ^ 8 =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 46))).filter IsIndepFace,
        ∏ k ∈ S, ((W k : ℝ) / (Q : ℝ)) := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  let w : Fin 46 → ℝ := fun k => (W k : ℝ) / (Q : ℝ)
  -- First show `frontierSum w 0 0` equals the RHS (every brick fits in `[0,4)×{0,1}`!)
  have h00 : frontierSum w 0 0 =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 46))).filter IsIndepFace, ∏ k ∈ S, w k := by
    unfold frontierSum
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _ k _
    have hvk := relTrace_valid k
    unfold FitsFrontier
    rcases hr : relTrace k with ⟨rt, c0, c1⟩
    rw [hr] at hvk
    rcases hvk with ⟨rfl | rfl | rfl, _, _⟩ <;> simp
  rw [← h00]
  -- Step-by-step exact correspondence `f_{i,j} / Q^(8 - i - j) = frontierSum w i j`!
  have hsum1 : ∀ (f : Nat → ℝ), ∑ c ∈ Finset.Icc 4 4, f c = f 4 := by
    intro f; simp
  have hsum2 : ∀ (f : Nat → ℝ), ∑ c ∈ Finset.Icc 3 4, f c = f 3 + f 4 := by
    intro f
    rw [show Finset.Icc 3 4 = insert 3 {4} by decide, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsum3 : ∀ (f : Nat → ℝ), ∑ c ∈ Finset.Icc 2 4, f c = f 2 + f 3 + f 4 := by
    intro f
    rw [show Finset.Icc 2 4 = insert 2 (insert 3 {4}) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  have hsum4 : ∀ (f : Nat → ℝ), ∑ c ∈ Finset.Icc 1 4, f c = f 1 + f 2 + f 3 + f 4 := by
    intro f
    rw [show Finset.Icc 1 4 = insert 1 (insert 2 (insert 3 {4})) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc, add_assoc]
  unfold dpFaceInt
  extract_lets bucket t1_01 t1_02 t1_03 t1_04 t1_12 t1_13 t1_14 t1_23 t1_24 t1_34
    t2_01 t2_02 t2_03 t2_04 t2_12 t2_13 t2_14 t2_23 t2_24 t2_34
    t12_01 t12_02 t12_03 t12_04 t12_12 t12_13 t12_14 t12_23 t12_24 t12_34
  have hbkt : ∀ rt c0 c1, bucketReal w rt c0 c1 = (bucket rt c0 c1 : ℝ) / (Q : ℝ) := by
    intro rt c0 c1; exact (foldl_bucket_eq W Q rt c0 c1).symm
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro Q2 hQ2
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro Q3 hQ3
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro Q5 hQ5
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro Q7 hQ7
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f44 hf44
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f34 hf34
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f43 hf43
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f33 hf33
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f24 hf24
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f42 hf42
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f23 hf23
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f32 hf32
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f22 hf22
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f14 hf14
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f41 hf41
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f13 hf13
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f31 hf31
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f12 hf12
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f21 hf21
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f11 hf11
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f40 hf40
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f30 hf30
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f20 hf20
  apply forceNat_bind _ _ (fun (r : Nat) => (r : ℝ) / (Q : ℝ) ^ 8 = frontierSum w 0 0); intro f10 hf10
  have h44 : (f44 : ℝ) / (Q : ℝ) ^ 0 = frontierSum w 4 4 := by rw [hf44]; simp [frontierSum_44]
  have h34 : (f34 : ℝ) / (Q : ℝ) ^ 1 = frontierSum w 3 4 := by
    rw [hf34, frontierSum_lt (by omega) (by omega), hsum1, hbkt]; exact alg_lt1 hQr f44 0 t1_34 _ h44
  have h43 : (f43 : ℝ) / (Q : ℝ) ^ 1 = frontierSum w 4 3 := by
    rw [hf43, frontierSum_gt (by omega) (by omega), hsum1, hbkt]; exact alg_lt1 hQr f44 0 t2_34 _ h44
  have h33 : (f33 : ℝ) / (Q : ℝ) ^ 2 = frontierSum w 3 3 := by
    rw [hf33, frontierSum_eq (by omega), hsum1, hsum1, hbkt, hbkt]; exact alg_eq1 hQr f43 f44 t1_34 t12_34 _ _ h43 h44
  have h24 : (f24 : ℝ) / (Q : ℝ) ^ 2 = frontierSum w 2 4 := by
    rw [hf24, frontierSum_lt (by omega) (by omega), hsum2, hbkt, hbkt]; exact alg_lt2 hQr f34 f44 t1_23 t1_24 0 _ _ h34 h44
  have h42 : (f42 : ℝ) / (Q : ℝ) ^ 2 = frontierSum w 4 2 := by
    rw [hf42, frontierSum_gt (by omega) (by omega), hsum2, hbkt, hbkt]; exact alg_lt2 hQr f43 f44 t2_23 t2_24 0 _ _ h43 h44
  have h23 : (f23 : ℝ) / (Q : ℝ) ^ 3 = frontierSum w 2 3 := by
    rw [hf23, frontierSum_lt (by omega) (by omega), hsum2, hbkt, hbkt]; exact alg_lt2 hQr f33 f43 t1_23 t1_24 1 _ _ h33 h43
  have h32 : (f32 : ℝ) / (Q : ℝ) ^ 3 = frontierSum w 3 2 := by
    rw [hf32, frontierSum_gt (by omega) (by omega), hsum2, hbkt, hbkt]; exact alg_lt2 hQr f33 f34 t2_23 t2_24 1 _ _ h33 h34
  have h22 : (f22 : ℝ) / (Q : ℝ) ^ 4 = frontierSum w 2 2 := by
    rw [hf22, hQ3, hQ2, frontierSum_eq (by omega), hsum2, hsum2, hbkt, hbkt, hbkt, hbkt]
    exact alg_eq2 hQr f32 f42 f33 f44 t1_23 t1_24 t12_23 t12_24 _ _ _ _ h32 h42 h33 h44
  have h14 : (f14 : ℝ) / (Q : ℝ) ^ 3 = frontierSum w 1 4 := by
    rw [hf14, hQ2, frontierSum_lt (by omega) (by omega), hsum3, hbkt, hbkt, hbkt]; exact alg_lt3 hQr f24 f34 f44 t1_12 t1_13 t1_14 0 _ _ _ h24 h34 h44
  have h41 : (f41 : ℝ) / (Q : ℝ) ^ 3 = frontierSum w 4 1 := by
    rw [hf41, hQ2, frontierSum_gt (by omega) (by omega), hsum3, hbkt, hbkt, hbkt]; exact alg_lt3 hQr f42 f43 f44 t2_12 t2_13 t2_14 0 _ _ _ h42 h43 h44
  have h13 : (f13 : ℝ) / (Q : ℝ) ^ 4 = frontierSum w 1 3 := by
    rw [hf13, hQ2, frontierSum_lt (by omega) (by omega), hsum3, hbkt, hbkt, hbkt]; exact alg_lt3 hQr f23 f33 f43 t1_12 t1_13 t1_14 1 _ _ _ h23 h33 h43
  have h31 : (f31 : ℝ) / (Q : ℝ) ^ 4 = frontierSum w 3 1 := by
    rw [hf31, hQ2, frontierSum_gt (by omega) (by omega), hsum3, hbkt, hbkt, hbkt]; exact alg_lt3 hQr f32 f33 f34 t2_12 t2_13 t2_14 1 _ _ _ h32 h33 h34
  have h12 : (f12 : ℝ) / (Q : ℝ) ^ 5 = frontierSum w 1 2 := by
    rw [hf12, hQ2, frontierSum_lt (by omega) (by omega), hsum3, hbkt, hbkt, hbkt]; exact alg_lt3 hQr f22 f32 f42 t1_12 t1_13 t1_14 2 _ _ _ h22 h32 h42
  have h21 : (f21 : ℝ) / (Q : ℝ) ^ 5 = frontierSum w 2 1 := by
    rw [hf21, hQ2, frontierSum_gt (by omega) (by omega), hsum3, hbkt, hbkt, hbkt]; exact alg_lt3 hQr f22 f23 f24 t2_12 t2_13 t2_14 2 _ _ _ h22 h23 h24
  have h11 : (f11 : ℝ) / (Q : ℝ) ^ 6 = frontierSum w 1 1 := by
    rw [hf11, hQ5, hQ3, hQ2, frontierSum_eq (by omega), hsum3, hsum3, hbkt, hbkt, hbkt, hbkt, hbkt, hbkt]
    exact alg_eq3 hQr f21 f31 f41 f22 f33 f44 t1_12 t1_13 t1_14 t12_12 t12_13 t12_14 _ _ _ _ _ _ h21 h31 h41 h22 h33 h44
  have h40 : (f40 : ℝ) / (Q : ℝ) ^ 4 = frontierSum w 4 0 := by
    rw [hf40, hQ3, hQ2, frontierSum_gt (by omega) (by omega), hsum4, hbkt, hbkt, hbkt, hbkt]; exact alg_lt4 hQr f41 f42 f43 f44 t2_01 t2_02 t2_03 t2_04 0 _ _ _ _ h41 h42 h43 h44
  have h30 : (f30 : ℝ) / (Q : ℝ) ^ 5 = frontierSum w 3 0 := by
    rw [hf30, hQ3, hQ2, frontierSum_gt (by omega) (by omega), hsum4, hbkt, hbkt, hbkt, hbkt]; exact alg_lt4 hQr f31 f32 f33 f34 t2_01 t2_02 t2_03 t2_04 1 _ _ _ _ h31 h32 h33 h34
  have h20 : (f20 : ℝ) / (Q : ℝ) ^ 6 = frontierSum w 2 0 := by
    rw [hf20, hQ3, hQ2, frontierSum_gt (by omega) (by omega), hsum4, hbkt, hbkt, hbkt, hbkt]; exact alg_lt4 hQr f21 f22 f23 f24 t2_01 t2_02 t2_03 t2_04 2 _ _ _ _ h21 h22 h23 h24
  have h10 : (f10 : ℝ) / (Q : ℝ) ^ 7 = frontierSum w 1 0 := by
    rw [hf10, hQ3, hQ2, frontierSum_gt (by omega) (by omega), hsum4, hbkt, hbkt, hbkt, hbkt]; exact alg_lt4 hQr f11 f12 f13 f14 t2_01 t2_02 t2_03 t2_04 3 _ _ _ _ h11 h12 h13 h14
  rw [hQ7, hQ5, hQ3, hQ2, frontierSum_eq (by omega), hsum4, hsum4, hbkt, hbkt, hbkt, hbkt, hbkt, hbkt, hbkt, hbkt]
  exact alg_eq4 hQr f10 f20 f30 f40 f11 f22 f33 f44 t1_01 t1_02 t1_03 t1_04 t12_01 t12_02 t12_03 t12_04 _ _ _ _ _ _ _ _ h10 h20 h30 h40 h11 h22 h33 h44

/-- Partitioning independent face subsets by their minimum element `u = S.min' hne`
(the exact algebraic identity underlying the L2.5 first-sibling-fixed face sum). -/
theorem firstSibling_indep_sum
    (allow : Fin 46 → Bool) (w0 : Fin 46 → ℝ) (w1 : Fin 46 → Fin 46 → ℝ) :
    1 + ∑ u : Fin 46, (if allow u then
      w0 u * ∑ T ∈ (Finset.univ : Finset (Finset (Fin 46))).filter IsIndepFace,
        ∏ k ∈ T, (if allow k && compatBool u k && decide (u < k) then w1 u k else 0)
      else 0) =
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 46))).filter
        (fun S => IsIndepFace S ∧ ∀ k ∈ S, allow k = true),
      if hne : S.Nonempty then
        w0 (S.min' hne) * ∏ k ∈ S.erase (S.min' hne), w1 (S.min' hne) k
      else 1 := by
  let All := (Finset.univ : Finset (Finset (Fin 46))).filter
    (fun S => IsIndepFace S ∧ ∀ k ∈ S, allow k = true)
  let Fiber (u : Fin 46) := (Finset.univ : Finset (Finset (Fin 46))).filter
    (fun T => IsIndepFace T ∧ ∀ k ∈ T, allow k = true ∧ compatBool u k = true ∧ u < k)
  let AllowU := (Finset.univ : Finset (Fin 46)).filter (fun u => allow u = true)
  -- Partition `All` into `{∅}` and `⋃_{u ∈ AllowU} (Fiber u).image (insert u)`
  have hpart : All = {∅} ∪ AllowU.biUnion (fun u => (Fiber u).image (insert u)) := by
    ext S
    simp only [All, AllowU, Fiber, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hind, hall⟩
      by_cases hne : S.Nonempty
      · right
        let u := S.min' hne
        have huS : u ∈ S := Finset.min'_mem S hne
        refine ⟨u, hall u huS, S.erase u, ⟨?_, ?_⟩, Finset.insert_erase huS⟩
        · intro a ha b hb hab
          exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
        · intro k hk
          have hkS := Finset.mem_of_mem_erase hk
          have hne_ku : k ≠ u := (Finset.mem_erase.mp hk).1
          have hle : u ≤ k := Finset.min'_le S k hkS
          exact ⟨hall k hkS, hind u huS k hkS hne_ku.symm, lt_of_le_of_ne hle hne_ku.symm⟩
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
    · rintro (rfl | ⟨u, hau, T, ⟨hindT, hallT⟩, rfl⟩)
      · exact ⟨fun a ha => by simp at ha, fun k hk => by simp at hk⟩
      · refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haT <;> rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact absurd rfl hab
          · exact (hallT b hbT).2.1
          · have h1 := (hallT a haT).2.1
            unfold compatBool at h1 ⊢
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not] at h1 ⊢
            exact ⟨h1.1.symm, fun h => h1.2 (Brick.overlapXY_symm h)⟩
          · exact hindT a haT b hbT hab
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hkT
          · exact hau
          · exact (hallT k hkT).1
  have hdisj0 : Disjoint ({∅} : Finset (Finset (Fin 46)))
      (AllowU.biUnion (fun u => (Fiber u).image (insert u))) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [Finset.mem_singleton] at hS1; subst hS1
    simp only [Finset.mem_biUnion, Finset.mem_image] at hS2
    rcases hS2 with ⟨u, _, T, _, hEq⟩
    exact Finset.insert_ne_empty u T hEq
  have hdisjU : Set.PairwiseDisjoint (AllowU : Set (Fin 46))
      (fun u => (Fiber u).image (insert u)) := by
    intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨T₂, hT₂, hEq⟩
    have hu₂_in : u₂ ∈ insert u₁ T₁ := hEq ▸ Finset.mem_insert_self u₂ T₂
    have hu₂_T₁ : u₂ ∈ T₁ := (Finset.mem_insert.mp hu₂_in).resolve_left hne.symm
    have hlt1 : u₁ < u₂ := ((Finset.mem_filter.mp hT₁).2.2 u₂ hu₂_T₁).2.2
    have hu₁_in : u₁ ∈ insert u₂ T₂ := hEq.symm ▸ Finset.mem_insert_self u₁ T₁
    have hu₁_T₂ : u₁ ∈ T₂ := (Finset.mem_insert.mp hu₁_in).resolve_left hne
    have hlt2 : u₂ < u₁ := ((Finset.mem_filter.mp hT₂).2.2 u₁ hu₁_T₂).2.2
    exact lt_asymm hlt1 hlt2
  -- Rewrite RHS using the partition
  change _ = ∑ S ∈ All, _
  rw [hpart, Finset.sum_union hdisj0, Finset.sum_singleton, Finset.sum_biUnion hdisjU]
  simp only [Finset.not_nonempty_empty, ↓reduceDIte]
  apply congrArg (1 + ·)
  rw [← Finset.sum_filter (p := fun u => allow u = true)]
  apply Finset.sum_congr rfl
  intro u _
  have hcongr_inner : ∑ T ∈ Fiber u,
        ∏ k ∈ T, (if allow k && compatBool u k && decide (u < k) then w1 u k else 0) =
      ∑ T ∈ Fiber u, ∏ k ∈ T, w1 u k := by
    apply Finset.sum_congr rfl
    intro T hT
    apply Finset.prod_congr rfl
    intro k hkT
    have hk := (Finset.mem_filter.mp hT).2.2 k hkT
    simp [hk.1, hk.2.1, hk.2.2]
  -- Wait: hinner already has the right form after replacing inner prod on Fiber u!
  -- Let's prove directly via `Finset.sum_congr` on Fiber u + `sum_subset`!
  rw [show (∑ T ∈ (Finset.univ : Finset (Finset (Fin 46))).filter IsIndepFace,
        ∏ k ∈ T, (if allow k && compatBool u k && decide (u < k) then w1 u k else 0)) =
      ∑ T ∈ Fiber u, ∏ k ∈ T, w1 u k by
    rw [← hcongr_inner]
    symm
    apply Finset.sum_subset
    · intro T hT; simp only [Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢; exact hT.1
    · intro T hT hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      simp only [Fiber, Finset.mem_filter, Finset.mem_univ, true_and, hT, true_and, not_forall] at hnot
      rcases hnot with ⟨k, hkT, hbad⟩
      apply Finset.prod_eq_zero hkT
      have hf : (allow k && compatBool u k && decide (u < k)) = false := by
        cases h1 : allow k <;> cases h2 : compatBool u k <;> by_cases h3 : u < k <;> simp_all
      simp [hf]]
  have hu_not : ∀ T ∈ Fiber u, u ∉ T := by
    intro T hT huT; exact lt_irrefl u ((Finset.mem_filter.mp hT).2.2 u huT).2.2
  rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ hEq => by
    have h := congrArg (fun s => s.erase u) hEq
    rwa [Finset.erase_insert (hu_not T₁ hT₁), Finset.erase_insert (hu_not T₂ hT₂)] at h)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hne : (insert u T).Nonempty := Finset.insert_nonempty u T
  have hmin : (insert u T).min' hne = u := by
    apply le_antisymm
    · exact Finset.min'_le _ u (Finset.mem_insert_self u T)
    · apply Finset.le_min'
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkT
      · exact le_rfl
      · exact le_of_lt ((Finset.mem_filter.mp hT).2.2 k hkT).2.2
  simp only [hne, ↓reduceDIte, hmin, Finset.erase_insert (hu_not T hT)]

end LegoMu
