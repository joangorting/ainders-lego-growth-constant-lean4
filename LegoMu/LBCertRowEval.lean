/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertData

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

def P_LB : ℕ := 431
def Q_LB : ℕ := 5
def P3_LB : ℕ := P_LB ^ 3
def W1_LB : ℕ := P_LB ^ 2 * Q_LB
def W2_LB : ℕ := P_LB * Q_LB ^ 2
def W3_LB : ℕ := Q_LB ^ 3

/-- Exact `bucketCombSum` additivity across `LBTree.node`. -/
lemma bucketCombSum_node (S off sz : ℕ) (l r : LBTree RawEntry) (Bc : List Brick2D) (pc : ℕ) :
    bucketCombSum S off (.node sz l r) Bc pc =
      bucketCombSum S off l Bc pc + bucketCombSum S off r Bc pc := by
  unfold bucketCombSum
  simp only [LBTree.size]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    have hlt : i < l.size := Finset.mem_range.mp hi
    simp only [LBTree.get, hlt, ↓reduceIte]
  · apply Finset.sum_congr rfl; intro i _
    have hge : ¬(l.size + i < l.size) := by omega
    have hsub : l.size + i - l.size = i := by omega
    simp only [LBTree.get, hge, ↓reduceIte, hsub]

/-- Evaluate one tail canonical row against pre-built forced tables `tb1, tb2, tb3c` (NO `t3t`!). -/
def checkTailRow (tb1 tb2 tb3c : BucketTables) (code : ℕ) : Bool :=
  let r := code / 32
  let b := (code / 8) % 4
  let pi := code % 8
  let e := (bktTree b).getFast r
  let s1 := evalBucketSIMD tb1 e.shape pi
  let s2 := evalBucketSIMD tb2 e.shape pi
  let s3c := evalBucketSIMD tb3c e.shape pi
  decide (P3_LB * e.weight pi ≤ W1_LB * s1 + W2_LB * s2 + W3_LB * s3c)

/-- Recursive range check with zero list allocation! -/
def checkRangeAux (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f lo && checkRangeAux f (lo + 1) n

lemma checkRangeAux_spec {f : ℕ → Bool} {lo n : ℕ} (h : checkRangeAux f lo n = true) :
    ∀ i, lo ≤ i → i < lo + n → f i = true := by
  induction n generalizing lo with
  | zero => intro i h1 h2; omega
  | succ m ih =>
    simp only [checkRangeAux, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases hEq : i = lo
    · subst hEq; exact h.1
    · exact ih h.2 i (by omega) (by omega)

/-- Match-based strict CBV forcing for `BucketTables` (avoids record-update projection expansion). -/
def forceBT2 {α : Type} (tb : BucketTables) (k : BucketTables → α) : α :=
  match tb with
  | ⟨kn, L, S, off, dPow, t00, t01, t10, t11, t20, t21, v0, v1, v2, v3, v4,
     m1, m2, m4, m8, m16, m32, m64, m128, m256, m512, lsb⟩ =>
    forceN t00 fun t00 => forceN t01 fun t01 =>
    forceN t10 fun t10 => forceN t11 fun t11 =>
    forceN t20 fun t20 => forceN t21 fun t21 =>
    forceN v0 fun v0 => forceN v1 fun v1 => forceN v2 fun v2 =>
    forceN v3 fun v3 => forceN v4 fun v4 =>
    forceN m1 fun m1 => forceN m2 fun m2 => forceN m4 fun m4 =>
    forceN m8 fun m8 => forceN m16 fun m16 => forceN m32 fun m32 =>
    forceN m64 fun m64 => forceN m128 fun m128 => forceN m256 fun m256 =>
    forceN m512 fun m512 => forceN lsb fun lsb =>
    k ⟨kn, L, S, off, dPow, t00, t01, t10, t11, t20, t21, v0, v1, v2, v3, v4,
       m1, m2, m4, m8, m16, m32, m64, m128, m256, m512, lsb⟩

lemma forceBT2_eq {α : Type} (tb : BucketTables) (k : BucketTables → α) : forceBT2 tb k = k tb := by
  cases tb; simp [forceBT2, forceN_eq]

def checkTailShard (lo n : ℕ) : Bool :=
  forceBT2 (buildBucketTablesFast 1 512 21 9 1 t1) fun tb1 =>
  forceBT2 (buildBucketTablesFast 2 1024 23 11 10 t2) fun tb2 =>
  forceBT2 (buildBucketTablesFast 3 512 21 9 3 t3c) fun tb3c =>
  checkRangeAux (fun i => checkTailRow tb1 tb2 tb3c (tailRowsTree.getFast i)) lo n

lemma checkTailShard_spec {lo n : ℕ} (h : checkTailShard lo n = true) :
    ∀ i, lo ≤ i → i < lo + n →
      checkTailRow
        (buildBucketTablesFast 1 512 21 9 1 t1)
        (buildBucketTablesFast 2 1024 23 11 10 t2)
        (buildBucketTablesFast 3 512 21 9 3 t3c)
        (tailRowsTree.getFast i) = true := by
  unfold checkTailShard at h
  simp only [forceBT2_eq] at h
  exact checkRangeAux_spec h

/-- Force every `(code, acc)` pair in a short shard list (`≤ 129` entries) so prior `BucketTables`
can be completely freed before building the next `t3t_k` sub-table (`dPow = 13`, 4× less RAM!). -/
def forcePairs {α : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | (c, a) :: rest, k => forceN a fun a' => forcePairs rest fun r' => k ((c, a') :: r')

lemma forcePairs_eq {α : Type} (xs : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α) :
    forcePairs xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    simp only [forcePairs, forceN_eq, ih]

def initCorePairs (lo : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => (coreRowsTree.getFast lo, 0) :: initCorePairs (lo + 1) n

def addBucketToPairs (tb : BucketTables) (mult : ℕ) (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  xs.map fun (code, acc) =>
    let r := code / 32
    let b := (code / 8) % 4
    let pi := code % 8
    let e := (bktTree b).getFast r
    (code, acc + mult * evalBucketSIMD tb e.shape pi)

def checkFinalPairs : List (ℕ × ℕ) → Bool
  | [] => true
  | (code, total) :: rest =>
    let r := code / 32
    let b := (code / 8) % 4
    let pi := code % 8
    let e := (bktTree b).getFast r
    decide (P3_LB * e.weight pi ≤ total) && checkFinalPairs rest

/-- Sequential low-RAM core shard evaluator: never holds more than ONE `t3t_k` (`dPow = 13`) table! -/
def checkCoreShard (lo n : ℕ) : Bool :=
  let rows0 := initCorePairs lo n
  forceBT2 (buildBucketTablesFast 1 512 21 9 1 t1) fun tb1 =>
  forcePairs (addBucketToPairs tb1 W1_LB rows0) fun rows1 =>
  forceBT2 (buildBucketTablesFast 2 1024 23 11 10 t2) fun tb2 =>
  forcePairs (addBucketToPairs tb2 W2_LB rows1) fun rows2 =>
  forceBT2 (buildBucketTablesFast 3 512 21 9 3 t3c) fun tb3c =>
  forcePairs (addBucketToPairs tb3c W3_LB rows2) fun rows3 =>
  forceBT2 (buildBucketTablesFast 3 512 21 9 12 t3t_0) fun tb3t0 =>
  forcePairs (addBucketToPairs tb3t0 W3_LB rows3) fun rows4 =>
  forceBT2 (buildBucketTablesFast 3 512 21 9 12 t3t_1) fun tb3t1 =>
  forcePairs (addBucketToPairs tb3t1 W3_LB rows4) fun rows5 =>
  forceBT2 (buildBucketTablesFast 3 512 21 9 12 t3t_2) fun tb3t2 =>
  forcePairs (addBucketToPairs tb3t2 W3_LB rows5) fun rows6 =>
  forceBT2 (buildBucketTablesFast 3 512 21 9 12 t3t_3) fun tb3t3 =>
  checkFinalPairs (addBucketToPairs tb3t3 W3_LB rows6)

private lemma mem_initCorePairs {lo n i : ℕ} (h1 : lo ≤ i) (h2 : i < lo + n) :
    (coreRowsTree.getFast i, 0) ∈ initCorePairs lo n := by
  induction n generalizing lo with
  | zero => omega
  | succ m ih =>
    unfold initCorePairs
    by_cases hEq : i = lo
    · subst hEq; simp
    · exact List.mem_cons_of_mem _ (ih (by omega) (by omega))

private lemma checkFinalPairs_spec {xs : List (ℕ × ℕ)} (h : checkFinalPairs xs = true) :
    ∀ p ∈ xs,
      let r := p.1 / 32; let b := (p.1 / 8) % 4; let pi := p.1 % 8
      P3_LB * ((bktTree b).getFast r).weight pi ≤ p.2 := by
  induction xs with
  | nil => intro p hp; simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨code, total⟩
    simp only [checkFinalPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact h.1
    · exact ih h.2 p htl

lemma checkCoreShard_spec {lo n : ℕ} (h : checkCoreShard lo n = true) :
    ∀ i, lo ≤ i → i < lo + n →
      let code := coreRowsTree.getFast i
      let r := code / 32; let b := (code / 8) % 4; let pi := code % 8
      let e := (bktTree b).getFast r
      let s1 := evalBucketSIMD (buildBucketTablesFast 1 512 21 9 1 t1) e.shape pi
      let s2 := evalBucketSIMD (buildBucketTablesFast 2 1024 23 11 10 t2) e.shape pi
      let s3c := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 3 t3c) e.shape pi
      let s3t0 := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_0) e.shape pi
      let s3t1 := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_1) e.shape pi
      let s3t2 := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_2) e.shape pi
      let s3t3 := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_3) e.shape pi
      P3_LB * e.weight pi ≤ W1_LB * s1 + W2_LB * s2 + W3_LB * (s3c + (s3t0 + s3t1 + (s3t2 + s3t3))) := by
  unfold checkCoreShard at h
  simp only [forceBT2_eq, forcePairs_eq] at h
  intro i h1 h2
  have hmem0 : (coreRowsTree.getFast i, 0) ∈ initCorePairs lo n := mem_initCorePairs h1 h2
  have hmem7 := List.mem_map_of_mem (f := fun (p : ℕ × ℕ) => (p.1, p.2 + W3_LB * evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_3) ((bktTree ((p.1 / 8) % 4)).getFast (p.1 / 32)).shape (p.1 % 8)))
    (List.mem_map_of_mem (f := fun (p : ℕ × ℕ) => (p.1, p.2 + W3_LB * evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_2) ((bktTree ((p.1 / 8) % 4)).getFast (p.1 / 32)).shape (p.1 % 8)))
    (List.mem_map_of_mem (f := fun (p : ℕ × ℕ) => (p.1, p.2 + W3_LB * evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_1) ((bktTree ((p.1 / 8) % 4)).getFast (p.1 / 32)).shape (p.1 % 8)))
    (List.mem_map_of_mem (f := fun (p : ℕ × ℕ) => (p.1, p.2 + W3_LB * evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_0) ((bktTree ((p.1 / 8) % 4)).getFast (p.1 / 32)).shape (p.1 % 8)))
    (List.mem_map_of_mem (f := fun (p : ℕ × ℕ) => (p.1, p.2 + W3_LB * evalBucketSIMD (buildBucketTablesFast 3 512 21 9 3 t3c) ((bktTree ((p.1 / 8) % 4)).getFast (p.1 / 32)).shape (p.1 % 8)))
    (List.mem_map_of_mem (f := fun (p : ℕ × ℕ) => (p.1, p.2 + W2_LB * evalBucketSIMD (buildBucketTablesFast 2 1024 23 11 10 t2) ((bktTree ((p.1 / 8) % 4)).getFast (p.1 / 32)).shape (p.1 % 8)))
    (List.mem_map_of_mem (f := fun (p : ℕ × ℕ) => (p.1, p.2 + W1_LB * evalBucketSIMD (buildBucketTablesFast 1 512 21 9 1 t1) ((bktTree ((p.1 / 8) % 4)).getFast (p.1 / 32)).shape (p.1 % 8)))
      hmem0))))))
  have hres := checkFinalPairs_spec h _ hmem7
  dsimp only at hres ⊢
  linarith

end LegoMu.LB
