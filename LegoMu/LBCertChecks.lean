/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertChecksBase
public import LegoMu.LBCertChecksTail_0
public import LegoMu.LBCertChecksTail_1
public import LegoMu.LBCertChecksTail_2
public import LegoMu.LBCertChecksTail_3
public import LegoMu.LBCertRowEval

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

/-! ### Part 1: Tree Well-Sizedness, Validity, Disjointness, Base Shape, and D₄ Closure -/

lemma t1_wellSized : t1.wellSized = true := by decide +kernel
lemma t2_wellSized : t2.wellSized = true := by decide +kernel
lemma t3c_wellSized : t3c.wellSized = true := by decide +kernel
lemma t3t_0_wellSized : t3t_0.wellSized = true := by decide +kernel
lemma t3t_1_wellSized : t3t_1.wellSized = true := by decide +kernel
lemma t3t_2_wellSized : t3t_2.wellSized = true := by decide +kernel
lemma t3t_3_wellSized : t3t_3.wellSized = true := by decide +kernel
lemma t3t_wellSized : t3t.wellSized = true := by decide +kernel

lemma t1_size_eq : t1.size = 2 := by decide +kernel
lemma t2_size_eq : t2.size = 672 := by decide +kernel
lemma t3c_size_eq : t3c.size = 8 := by decide +kernel
lemma t3t_size_eq : t3t.size = 14536 := by decide +kernel
lemma coreRowsTree_size_eq : coreRowsTree.size = 286 := by decide +kernel
lemma tailRowsTree_size_eq : tailRowsTree.size = 9224 := by decide +kernel
lemma coreRowsTree_wellSized : coreRowsTree.wellSized = true := by decide +kernel
lemma tailRowsTree_wellSized : tailRowsTree.wellSized = true := by decide +kernel
lemma partMap_t1_wellSized : partMap_t1.wellSized = true := by decide +kernel
lemma partMap_t2_wellSized : partMap_t2.wellSized = true := by decide +kernel
lemma partMap_t3c_wellSized : partMap_t3c.wellSized = true := by decide +kernel
lemma partMap_t3t_wellSized : partMap_t3t.wellSized = true := by decide +kernel
lemma partMap_t1_size_eq : partMap_t1.size = 1 := by decide +kernel
lemma partMap_t2_size_eq : partMap_t2.size = 140 := by decide +kernel
lemma partMap_t3c_size_eq : partMap_t3c.size = 1 := by decide +kernel
lemma partMap_t3t_size_eq : partMap_t3t.size = 1858 := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma valid_t1_b : t1.allLeaves (checkEntryValid 10 1) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma valid_t2_b : t2.allLeaves (checkEntryValid 12 2) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma valid_t3c_b : t3c.allLeaves (checkEntryValid 10 3) = true := by decide +kernel

private lemma valid_t3t_b : t3t.allLeaves (checkEntryValid 10 3) = true := by
  simp only [t3t, LBTree.allLeaves, valid_t3t_0_b, valid_t3t_1_b, valid_t3t_2_b, valid_t3t_3_b, Bool.and_self]

lemma valid_of_allLeaves {W k : ℕ} {t : LBTree RawEntry}
    (h : t.allLeaves (checkEntryValid W k) = true) :
    ∀ r < t.size,
      validRawShape W (t.get r).shape = true ∧
      (t.get r).shape.length = k ∧
      (∀ pi < numParts k, 0 < (t.get r).weight pi ∧ (t.get r).weight pi < 2 ^ 32) := by
  intro r hr
  have he := LBTree.allLeaves_spec h r hr
  simp only [checkEntryValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at he
  exact ⟨he.1.1, he.1.2, he.2⟩

lemma cert_h_valid (bkt : Fin 4) (r : ℕ)
    (hr : r < (match bkt.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).size) :
    let e := (match bkt.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).get r
    validRawShape (offOfBkt bkt + 1) e.shape = true ∧
    e.shape.length = kOfBkt bkt ∧
    (∀ pi < numParts (kOfBkt bkt), 0 < e.weight pi ∧ e.weight pi < 2 ^ 32) := by
  fin_cases bkt
  · exact valid_of_allLeaves valid_t1_b r hr
  · exact valid_of_allLeaves valid_t2_b r hr
  · exact valid_of_allLeaves valid_t3c_b r hr
  · exact valid_of_allLeaves valid_t3t_b r hr

lemma cert_h_valid_t3t_sub (idx : Fin 4) (r : ℕ)
    (hr : r < (match idx.val with | 0 => t3t_0 | 1 => t3t_1 | 2 => t3t_2 | _ => t3t_3).size) :
    let t := match idx.val with | 0 => t3t_0 | 1 => t3t_1 | 2 => t3t_2 | _ => t3t_3
    validRawShape 10 (t.get r).shape = true ∧
    (t.get r).shape.length = 3 ∧
    (∀ pi < numParts 3, 0 < (t.get r).weight pi ∧ (t.get r).weight pi < 2 ^ 32) := by
  fin_cases idx
  · exact valid_of_allLeaves valid_t3t_0_b r hr
  · exact valid_of_allLeaves valid_t3t_1_b r hr
  · exact valid_of_allLeaves valid_t3t_2_b r hr
  · exact valid_of_allLeaves valid_t3t_3_b r hr

-- Strictly sorted buckets + `t3c ∩ t3t = ∅` ⇒ global pairwise disjointness across all 4 buckets!
set_option maxHeartbeats 4000000 in
private lemma inc_t1 : t1.strictlyIncAux.1 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma inc_t2 : t2.strictlyIncAux.1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma inc_t3c : t3c.strictlyIncAux.1 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private lemma inc_t3t : t3t.strictlyIncAux.1 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private lemma disj_t3c_t3t : t3c.disjointSorted t3t = true := by decide +kernel

lemma nodup_of_strictlyInc {t : LBTree RawEntry} (h : t.strictlyIncAux.1 = true) :
    ∀ r₁ < t.size, ∀ r₂ < t.size, (t.get r₁).shape = (t.get r₂).shape → r₁ = r₂ := by
  have hord := (LBTree.strictlyInc_spec h).2.2.2.2
  intro r₁ hr₁ r₂ hr₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hord r₁ r₂ hlt hr₂
    rw [heq, lexLtShape_irrefl] at h1; contradiction
  · have h1 := hord r₂ r₁ hgt hr₁
    rw [heq, lexLtShape_irrefl] at h1; contradiction

lemma cert_h_disj_shapes (b₁ b₂ : Fin 4) (r₁ r₂ : ℕ)
    (hr₁ : r₁ < (match b₁.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).size)
    (hr₂ : r₂ < (match b₂.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).size)
    (heq : ((match b₁.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).get r₁).shape =
           ((match b₂.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).get r₂).shape) :
    b₁ = b₂ ∧ r₁ = r₂ := by
  have hl₁ := (cert_h_valid b₁ r₁ hr₁).2.1
  have hl₂ := (cert_h_valid b₂ r₂ hr₂).2.1
  have hlen_eq : kOfBkt b₁ = kOfBkt b₂ := by rw [← hl₁, ← hl₂, heq]
  fin_cases b₁ <;> fin_cases b₂
  · exact ⟨rfl, nodup_of_strictlyInc inc_t1 r₁ hr₁ r₂ hr₂ heq⟩
  · exfalso; simp [kOfBkt] at hlen_eq
  · exfalso; simp [kOfBkt] at hlen_eq
  · exfalso; simp [kOfBkt] at hlen_eq
  · exfalso; simp [kOfBkt] at hlen_eq
  · exact ⟨rfl, nodup_of_strictlyInc inc_t2 r₁ hr₁ r₂ hr₂ heq⟩
  · exfalso; simp [kOfBkt] at hlen_eq
  · exfalso; simp [kOfBkt] at hlen_eq
  · exfalso; simp [kOfBkt] at hlen_eq
  · exfalso; simp [kOfBkt] at hlen_eq
  · exact ⟨rfl, nodup_of_strictlyInc inc_t3c r₁ hr₁ r₂ hr₂ heq⟩
  · exfalso; exact LBTree.disjointSorted_spec inc_t3t disj_t3c_t3t r₁ hr₁ r₂ hr₂ heq
  · exfalso; simp [kOfBkt] at hlen_eq
  · exfalso; simp [kOfBkt] at hlen_eq
  · exfalso; exact LBTree.disjointSorted_spec inc_t3t disj_t3c_t3t r₂ hr₂ r₁ hr₁ heq.symm
  · exact ⟨rfl, nodup_of_strictlyInc inc_t3t r₁ hr₁ r₂ hr₂ heq⟩

lemma cert_h_base : 0 < t1.size ∧ (t1.get 0).shape = [⟨0, 0, false⟩] := by decide +kernel

/-! ### Part 2: D₄ Generator Closure (`BucketClosed isomRot90` and `BucketClosed isomReflX`) -/

set_option maxHeartbeats 4000000 in
private lemma rot_t1_b : t1.zipAll (checkGenEntry isomRot90 1 2 t1) wRot_t1 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma refl_t1_b : t1.zipAll (checkGenEntry isomReflX 1 2 t1) wRefl_t1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma rot_t2_b : t2.zipAll (checkGenEntry isomRot90 2 672 t2) wRot_t2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma refl_t2_b : t2.zipAll (checkGenEntry isomReflX 2 672 t2) wRefl_t2 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private lemma rot_t3c_b : t3c.zipAll (checkGenEntry isomRot90 3 8 t3c) wRot_t3c = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private lemma refl_t3c_b : t3c.zipAll (checkGenEntry isomReflX 3 8 t3c) wRefl_t3c = true := by decide +kernel

private lemma rot_t3t_b : t3t.zipAll (checkGenEntry isomRot90 3 14536 t3t) wRot_t3t = true := by
  change (LBTree.node 9518 (.node 4759 t3t_0 t3t_1) (.node 4759 t3t_2 t3t_3)).zipAll
    (checkGenEntry isomRot90 3 14536 t3t)
    (.node 9518 (.node 4759 wRot_t3t_0 wRot_t3t_1) (.node 4759 wRot_t3t_2 wRot_t3t_3)) = true
  simp only [LBTree.zipAll, rot_t3t_0_b, rot_t3t_1_b, rot_t3t_2_b, rot_t3t_3_b, Bool.and_self]

private lemma refl_t3t_b : t3t.zipAll (checkGenEntry isomReflX 3 14536 t3t) wRefl_t3t = true := by
  change (LBTree.node 9518 (.node 4759 t3t_0 t3t_1) (.node 4759 t3t_2 t3t_3)).zipAll
    (checkGenEntry isomReflX 3 14536 t3t)
    (.node 9518 (.node 4759 wRefl_t3t_0 wRefl_t3t_1) (.node 4759 wRefl_t3t_2 wRefl_t3t_3)) = true
  simp only [LBTree.zipAll, refl_t3t_0_b, refl_t3t_1_b, refl_t3t_2_b, refl_t3t_3_b, Bool.and_self]

lemma bucketClosed_d4_all (bkt : Fin 4) (g : ℕ) :
    BucketClosed (isomD4 g) (kOfBkt bkt) (bktTree bkt.val) := by
  fin_cases bkt
  · exact BucketClosed.d4 ⟨by omega, by omega⟩
      (bucketClosed_of_zipAll ⟨by omega, by omega⟩ t1_wellSized t1_size_eq rot_t1_b)
      (bucketClosed_of_zipAll ⟨by omega, by omega⟩ t1_wellSized t1_size_eq refl_t1_b) g
  · exact BucketClosed.d4 ⟨by omega, by omega⟩
      (bucketClosed_of_zipAll ⟨by omega, by omega⟩ t2_wellSized t2_size_eq rot_t2_b)
      (bucketClosed_of_zipAll ⟨by omega, by omega⟩ t2_wellSized t2_size_eq refl_t2_b) g
  · exact BucketClosed.d4 ⟨by omega, by omega⟩
      (bucketClosed_of_zipAll ⟨by omega, by omega⟩ t3c_wellSized t3c_size_eq rot_t3c_b)
      (bucketClosed_of_zipAll ⟨by omega, by omega⟩ t3c_wellSized t3c_size_eq refl_t3c_b) g
  · exact BucketClosed.d4 ⟨by omega, by omega⟩
      (bucketClosed_of_zipAll ⟨by omega, by omega⟩ t3t_wellSized t3t_size_eq rot_t3t_b)
      (bucketClosed_of_zipAll ⟨by omega, by omega⟩ t3t_wellSized t3t_size_eq refl_t3t_b) g

/-! ### Part 3: Canonical Reduction Witnesses (`RawEntry × part → Checked Shard Row`) -/

def pmGetWit (pm : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (p1 : ℕ) : ℕ :=
  match p1 with
  | 0 => pm.2.1
  | 1 => pm.2.2.1
  | 2 => pm.2.2.2.1
  | 3 => pm.2.2.2.2.1
  | _ => pm.2.2.2.2.2

/-- Check that every partition `p1` of canonical shape `pm.1` maps from a checked row in `rowsTree`. -/
def checkPartMapEntry (bktVal k szT szRows : ℕ) (t : LBTree RawEntry) (rowsTree : LBTree ℕ)
    (pm : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let r0 := pm.1
  decide (r0 < szT) &&
  let e0 := t.getFast r0
  (List.range (numParts k)).all fun p1 =>
    let w := pmGetWit pm p1
    let rowIdx := w / 262144
    let g0 := (w / 32768) % 8
    let sx0 : ℤ := (((w / 512) % 64 : ℕ) : ℤ) - 32
    let sy0 : ℤ := (((w / 8) % 64 : ℕ) : ℤ) - 32
    let code0 := w % 8
    decide (rowIdx < szRows ∧ code0 < 6) &&
    let rcode := rowsTree.getFast rowIdx
    let r' := rcode / 32
    let b' := (rcode / 8) % 4
    let pi' := rcode % 8
    decide (b' = bktVal ∧ r' = r0 ∧ pi' < numParts k ∧ p1 = pushPartCode k code0 pi') &&
    (e0.weight p1 == e0.weight pi') &&
    (List.range k).all (fun i => e0.shape[permFn k code0 i]? == (e0.shape[i]?).map (fun b => (Brick2D.d4 g0 b).shift sx0 sy0))

set_option maxHeartbeats 4000000 in
private lemma canonRaw_t1_b : t1.zipAll (checkCanonRawEntry 1 2 1 t1 partMap_t1) wCanon_t1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma canonRaw_t2_b : t2.zipAll (checkCanonRawEntry 2 672 140 t2 partMap_t2) wCanon_t2 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private lemma canonRaw_t3c_b : t3c.zipAll (checkCanonRawEntry 3 8 1 t3c partMap_t3c) wCanon_t3c = true := by decide +kernel

private lemma canonRaw_t3t_b : t3t.zipAll (checkCanonRawEntry 3 14536 1858 t3t partMap_t3t) wCanon_t3t = true := by
  change (LBTree.node 9518 (.node 4759 t3t_0 t3t_1) (.node 4759 t3t_2 t3t_3)).zipAll
    (checkCanonRawEntry 3 14536 1858 t3t partMap_t3t)
    (.node 9518 (.node 4759 wCanon_t3t_0 wCanon_t3t_1) (.node 4759 wCanon_t3t_2 wCanon_t3t_3)) = true
  simp only [LBTree.zipAll, canonRaw_t3t_0_b, canonRaw_t3t_1_b, canonRaw_t3t_2_b, canonRaw_t3t_3_b, Bool.and_self]

set_option maxHeartbeats 4000000 in
private lemma partMap_t1_b : partMap_t1.allLeaves (checkPartMapEntry 0 1 2 286 t1 coreRowsTree) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma partMap_t2_b : partMap_t2.allLeaves (checkPartMapEntry 1 2 672 286 t2 coreRowsTree) = true := by decide +kernel
set_option maxHeartbeats 12000000 in
private lemma partMap_t3c_b : partMap_t3c.allLeaves (checkPartMapEntry 2 3 8 286 t3c coreRowsTree) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private lemma partMap_t3t_b : partMap_t3t.allLeaves (checkPartMapEntry 3 3 14536 9224 t3t tailRowsTree) = true := by decide +kernel

private lemma pushPartCode_inv {k code pi : ℕ} (hk : 1 ≤ k ∧ k ≤ 3) (hcode : code < 6) (hpi : pi < numParts k) :
    pushPartCode k (invPermCode k code) pi < numParts k ∧
    pushPartCode k code (pushPartCode k (invPermCode k code) pi) = pi := by
  rcases hk with ⟨h1, h3⟩
  interval_cases k
  · simp [numParts] at hpi; subst hpi; interval_cases code <;> decide
  · simp [numParts] at hpi; interval_cases code <;> interval_cases pi <;> decide
  · simp [numParts] at hpi; interval_cases code <;> interval_cases pi <;> decide

private lemma raw_reduces_to_row_aux {bktVal k szT szPM szRows : ℕ} (hk : 1 ≤ k ∧ k ≤ 3)
    {t : LBTree RawEntry} {pmTree : LBTree (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} {wCanon rowsTree : LBTree ℕ}
    (hwsT : t.wellSized = true) (hszT : t.size = szT)
    (hwsPM : pmTree.wellSized = true) (hszPM : pmTree.size = szPM)
    (hwsR : rowsTree.wellSized = true) (hszR : rowsTree.size = szRows)
    (hlen : ∀ r < t.size, (t.get r).shape.length = k)
    (hCR : t.zipAll (checkCanonRawEntry k szT szPM t pmTree) wCanon = true)
    (hPM : pmTree.allLeaves (checkPartMapEntry bktVal k szT szRows t rowsTree) = true)
    (r : ℕ) (hr : r < t.size) (pi : ℕ) (hpi : pi < numParts k) :
    ∃ (rowIdx g g0 : ℕ), rowIdx < rowsTree.size ∧
      let rcode := rowsTree.get rowIdx
      let r' := rcode / 32; let b' := (rcode / 8) % 4; let pi' := rcode % 8
      b' = bktVal ∧ r' < t.size ∧ pi' < numParts k ∧
      (t.get r).weight pi = (t.get r').weight pi' ∧
      StateEquiv (isomComp (isomD4 g) (isomD4 g0)) (t.get r').shape pi' (t.get r).shape pi := by
  have h1 := (LBTree.zipAll_spec hCR).2 r hr
  set w := wCanon.get r
  set cid := w / 262144
  set g := (w / 32768) % 8
  set sx : ℤ := (((w / 512) % 64 : ℕ) : ℤ) - 32
  set sy : ℤ := (((w / 8) % 64 : ℕ) : ℤ) - 32
  set code := w % 8
  unfold checkCanonRawEntry at h1; dsimp only at h1
  rw [LBTree.getFast_eq_get hwsPM, LBTree.getFast_eq_get hwsT, ← hszPM, ← hszT] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h1
  obtain ⟨⟨hcid, hcode⟩, hr0, hsh1, hw1⟩ := h1
  set r0 := (pmTree.get cid).1
  set p1 := pushPartCode k (invPermCode k code) pi
  have hp1_inv := pushPartCode_inv hk hcode hpi
  have hp1_lt : p1 < numParts k := hp1_inv.1
  have hp1_push : pushPartCode k code p1 = pi := hp1_inv.2
  have hse1 : StateEquiv (isomD4 g) (t.get r0).shape p1 (t.get r).shape pi := by
    apply stateEquiv_of_check
    unfold checkStateEquiv
    rw [hlen r0 hr0, hlen r hr]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨⟨hk.1, hk.2, trivial, hcode, hp1_lt, hp1_push.symm⟩, hsh1⟩
  have hwt1 : (t.get r).weight pi = (t.get r0).weight p1 := by
    have := hw1 p1 hp1_lt; rwa [hp1_push] at this
  have h2 := LBTree.allLeaves_spec hPM cid hcid
  unfold checkPartMapEntry at h2; dsimp only at h2
  simp only [LBTree.getFast_eq_get hwsT, LBTree.getFast_eq_get hwsR, ← hszT, ← hszR,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h2
  have h2p := h2.2 p1 hp1_lt
  set wp := pmGetWit (pmTree.get cid) p1
  set rowIdx := wp / 262144
  set g0 := (wp / 32768) % 8
  set sx0 : ℤ := (((wp / 512) % 64 : ℕ) : ℤ) - 32
  set sy0 : ℤ := (((wp / 8) % 64 : ℕ) : ℤ) - 32
  set code0 := wp % 8
  obtain ⟨⟨hrowIdx, hcode0⟩, ⟨⟨⟨hb', hr', hpi', hp1_eq⟩, hwt2⟩, hsh2⟩⟩ := h2p
  have hse2 : StateEquiv (isomD4 g0) (t.get r0).shape ((rowsTree.get rowIdx) % 8) (t.get r0).shape p1 := by
    apply stateEquiv_of_check
    unfold checkStateEquiv
    rw [hlen r0 hr0]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact ⟨⟨hk.1, hk.2, trivial, hcode0, hpi', hp1_eq⟩, hsh2⟩
  refine ⟨rowIdx, g, g0, hrowIdx, hb', ?_, hpi', ?_, ?_⟩
  · rw [hr']; exact hr0
  · rw [hr', hwt1, hwt2]
  · rw [hr']; exact StateEquiv.comp hse1 hse2

/-- Master reduction theorem: EVERY raw state `(bkt, r, pi)` reduces via a `D₄`-composition isometry
to a checked canonical row in `coreRowsTree` (for `bkt ∈ {0,1,2}`) or `tailRowsTree` (for `bkt = 3`). -/
lemma raw_reduces_to_checked_row (bkt : Fin 4) (r : ℕ)
    (hr : r < (bktTree bkt.val).size) (pi : ℕ) (hpi : pi < numParts (kOfBkt bkt)) :
    let rowsTree := if bkt.val ≠ 3 then coreRowsTree else tailRowsTree
    ∃ (rowIdx : ℕ) (I : Isom2D),
      rowIdx < rowsTree.size ∧
      (∀ b : Fin 4, BucketClosed I (kOfBkt b) (bktTree b.val)) ∧
      let rcode := rowsTree.get rowIdx
      let r' := rcode / 32; let b' := (rcode / 8) % 4; let pi' := rcode % 8
      b' = bkt.val ∧ r' < (bktTree bkt.val).size ∧ pi' < numParts (kOfBkt bkt) ∧
      ((bktTree bkt.val).get r).weight pi = ((bktTree b').get r').weight pi' ∧
      StateEquiv I ((bktTree b').get r').shape pi' ((bktTree bkt.val).get r).shape pi := by
  fin_cases bkt
  · obtain ⟨rowIdx, g, g0, hri, hb', hr', hpi', hwt, hse⟩ :=
      raw_reduces_to_row_aux (bktVal := 0) (k := 1) ⟨by omega, by omega⟩
        t1_wellSized t1_size_eq partMap_t1_wellSized partMap_t1_size_eq coreRowsTree_wellSized coreRowsTree_size_eq
        (fun i hi => (cert_h_valid 0 i hi).2.1) canonRaw_t1_b partMap_t1_b r hr pi hpi
    refine ⟨rowIdx, isomComp (isomD4 g) (isomD4 g0), hri, ?_, hb', hr', hpi', ?_, ?_⟩
    · intro b; exact BucketClosed.comp (by fin_cases b <;> decide) (bucketClosed_d4_all b g) (bucketClosed_d4_all b g0)
    · simpa [hb', bktTree] using hwt
    · simpa [hb', bktTree] using hse
  · obtain ⟨rowIdx, g, g0, hri, hb', hr', hpi', hwt, hse⟩ :=
      raw_reduces_to_row_aux (bktVal := 1) (k := 2) ⟨by omega, by omega⟩
        t2_wellSized t2_size_eq partMap_t2_wellSized partMap_t2_size_eq coreRowsTree_wellSized coreRowsTree_size_eq
        (fun i hi => (cert_h_valid 1 i hi).2.1) canonRaw_t2_b partMap_t2_b r hr pi hpi
    refine ⟨rowIdx, isomComp (isomD4 g) (isomD4 g0), hri, ?_, hb', hr', hpi', ?_, ?_⟩
    · intro b; exact BucketClosed.comp (by fin_cases b <;> decide) (bucketClosed_d4_all b g) (bucketClosed_d4_all b g0)
    · simpa [hb', bktTree] using hwt
    · simpa [hb', bktTree] using hse
  · obtain ⟨rowIdx, g, g0, hri, hb', hr', hpi', hwt, hse⟩ :=
      raw_reduces_to_row_aux (bktVal := 2) (k := 3) ⟨by omega, by omega⟩
        t3c_wellSized t3c_size_eq partMap_t3c_wellSized partMap_t3c_size_eq coreRowsTree_wellSized coreRowsTree_size_eq
        (fun i hi => (cert_h_valid 2 i hi).2.1) canonRaw_t3c_b partMap_t3c_b r hr pi hpi
    refine ⟨rowIdx, isomComp (isomD4 g) (isomD4 g0), hri, ?_, hb', hr', hpi', ?_, ?_⟩
    · intro b; exact BucketClosed.comp (by fin_cases b <;> decide) (bucketClosed_d4_all b g) (bucketClosed_d4_all b g0)
    · simpa [hb', bktTree] using hwt
    · simpa [hb', bktTree] using hse
  · obtain ⟨rowIdx, g, g0, hri, hb', hr', hpi', hwt, hse⟩ :=
      raw_reduces_to_row_aux (bktVal := 3) (k := 3) ⟨by omega, by omega⟩
        t3t_wellSized t3t_size_eq partMap_t3t_wellSized partMap_t3t_size_eq tailRowsTree_wellSized tailRowsTree_size_eq
        (fun i hi => (cert_h_valid 3 i hi).2.1) canonRaw_t3t_b partMap_t3t_b r hr pi hpi
    refine ⟨rowIdx, isomComp (isomD4 g) (isomD4 g0), hri, ?_, hb', hr', hpi', ?_, ?_⟩
    · intro b; exact BucketClosed.comp (by fin_cases b <;> decide) (bucketClosed_d4_all b g) (bucketClosed_d4_all b g0)
    · simpa [hb', bktTree] using hwt
    · simpa [hb', bktTree] using hse

end LegoMu.LB
