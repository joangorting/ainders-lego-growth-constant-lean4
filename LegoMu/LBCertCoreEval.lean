/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertRowEval

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

def checkCoreBucketList (tb : BucketTables) (lo : ℕ) : List ℕ → Bool
  | [] => true
  | v :: rest =>
    let code := coreRowsTree.getFast lo
    let e := (bktTree ((code / 8) % 4)).getFast (code / 32)
    (evalBucketSIMD tb e.shape (code % 8) == v) && checkCoreBucketList tb (lo + 1) rest

private lemma checkCoreBucketList_spec {tb : BucketTables} {lo : ℕ} {vs : List ℕ}
    (h : checkCoreBucketList tb lo vs = true) :
    ∀ k (hk : k < vs.length),
      let code := coreRowsTree.getFast (lo + k)
      let e := (bktTree ((code / 8) % 4)).getFast (code / 32)
      evalBucketSIMD tb e.shape (code % 8) = vs[k] := by
  induction vs generalizing lo with
  | nil => intro k hk; simp at hk
  | cons v rest ih =>
    simp only [checkCoreBucketList, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ m =>
      have hm := ih h.2 m (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hm

def checkCoreT3tSub (idx : ℕ) (lo : ℕ) (vs : List ℕ) : Bool :=
  let t := match idx with | 0 => t3t_0 | 1 => t3t_1 | 2 => t3t_2 | _ => t3t_3
  forceBT2 (buildBucketTablesFast 3 512 21 9 12 t) fun tb =>
  checkCoreBucketList tb lo vs

def checkCoreCombineAux (tb1 tb2 tb3c : BucketTables) (lo : ℕ) :
    List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], [], [], [] => true
  | v0 :: r0, v1 :: r1, v2 :: r2, v3 :: r3 =>
    let code := coreRowsTree.getFast lo
    let r := code / 32; let b := (code / 8) % 4; let pi := code % 8
    let e := (bktTree b).getFast r
    let s1 := evalBucketSIMD tb1 e.shape pi
    let s2 := evalBucketSIMD tb2 e.shape pi
    let s3c := evalBucketSIMD tb3c e.shape pi
    decide (P3_LB * e.weight pi ≤ W1_LB * s1 + W2_LB * s2 + W3_LB * (s3c + (v0 + v1 + (v2 + v3)))) &&
    checkCoreCombineAux tb1 tb2 tb3c (lo + 1) r0 r1 r2 r3
  | _, _, _, _ => false

private lemma checkCoreCombineAux_spec {tb1 tb2 tb3c : BucketTables} {lo : ℕ}
    {v0 v1 v2 v3 : List ℕ}
    (h : checkCoreCombineAux tb1 tb2 tb3c lo v0 v1 v2 v3 = true) :
    v0.length = v1.length ∧ v0.length = v2.length ∧ v0.length = v3.length ∧
    ∀ k (hk0 : k < v0.length) (hk1 : k < v1.length) (hk2 : k < v2.length) (hk3 : k < v3.length),
      let code := coreRowsTree.getFast (lo + k)
      let r := code / 32; let b := (code / 8) % 4; let pi := code % 8
      let e := (bktTree b).getFast r
      let s1 := evalBucketSIMD tb1 e.shape pi
      let s2 := evalBucketSIMD tb2 e.shape pi
      let s3c := evalBucketSIMD tb3c e.shape pi
      P3_LB * e.weight pi ≤ W1_LB * s1 + W2_LB * s2 + W3_LB * (s3c + (v0[k] + v1[k] + (v2[k] + v3[k]))) := by
  induction v0 generalizing lo v1 v2 v3 with
  | nil =>
    cases v1 <;> cases v2 <;> cases v3 <;> simp [checkCoreCombineAux] at h ⊢
  | cons a0 r0 ih =>
    cases v1 with
    | nil => simp [checkCoreCombineAux] at h
    | cons a1 r1 =>
      cases v2 with
      | nil => simp [checkCoreCombineAux] at h
      | cons a2 r2 =>
        cases v3 with
        | nil => simp [checkCoreCombineAux] at h
        | cons a3 r3 =>
          simp only [checkCoreCombineAux, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hl1, hl2, hl3, hrest⟩ := ih h.2
          refine ⟨by simp [hl1], by simp [hl2], by simp [hl3], ?_⟩
          intro k hk0 hk1 hk2 hk3
          cases k with
          | zero => simpa using h.1
          | succ m =>
            have hm := hrest m (by simpa using hk0) (by simpa using hk1) (by simpa using hk2) (by simpa using hk3)
            simpa [Nat.add_assoc, Nat.add_comm 1 m] using hm

def checkCoreBaseList (lo : ℕ) (v0 v1 v2 v3 : List ℕ) : Bool :=
  forceBT2 (buildBucketTablesFast 1 512 21 9 1 t1) fun tb1 =>
  forceBT2 (buildBucketTablesFast 2 1024 23 11 10 t2) fun tb2 =>
  forceBT2 (buildBucketTablesFast 3 512 21 9 3 t3c) fun tb3c =>
  checkCoreCombineAux tb1 tb2 tb3c lo v0 v1 v2 v3

lemma checkCoreBatch_spec {lo n : ℕ} {v0 v1 v2 v3 : List ℕ}
    (hlen : v0.length = n)
    (h0 : checkCoreT3tSub 0 lo v0 = true)
    (h1 : checkCoreT3tSub 1 lo v1 = true)
    (h2 : checkCoreT3tSub 2 lo v2 = true)
    (h3 : checkCoreT3tSub 3 lo v3 = true)
    (hb : checkCoreBaseList lo v0 v1 v2 v3 = true) :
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
  unfold checkCoreT3tSub at h0 h1 h2 h3
  unfold checkCoreBaseList at hb
  simp only [forceBT2_eq] at h0 h1 h2 h3 hb
  obtain ⟨hl1, hl2, hl3, hcomb⟩ := checkCoreCombineAux_spec hb
  have hs0 := checkCoreBucketList_spec h0
  have hs1 := checkCoreBucketList_spec h1
  have hs2 := checkCoreBucketList_spec h2
  have hs3 := checkCoreBucketList_spec h3
  intro i hi1 hi2
  set k := i - lo
  have hi_eq : lo + k = i := by omega
  have hk0 : k < v0.length := by omega
  have hk1 : k < v1.length := by omega
  have hk2 : k < v2.length := by omega
  have hk3 : k < v3.length := by omega
  have hcm := hcomb k hk0 hk1 hk2 hk3
  have e0 := hs0 k hk0
  have e1 := hs1 k hk1
  have e2 := hs2 k hk2
  have e3 := hs3 k hk3
  dsimp only at hcm e0 e1 e2 e3 ⊢
  rw [hi_eq] at hcm e0 e1 e2 e3
  rw [e0, e1, e2, e3]
  exact hcm

end LegoMu.LB
