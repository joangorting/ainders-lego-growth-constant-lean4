/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertChecks
public import LegoMu.UpperBound
public import LegoMu.LBCertCore_0
public import LegoMu.LBCertCore_1
public import LegoMu.LBCertCore_2
public import LegoMu.LBCertCore_3
public import LegoMu.LBCertCore_4
public import LegoMu.LBCertCore_5
public import LegoMu.LBCertTail_0
public import LegoMu.LBCertTail_1
public import LegoMu.LBCertTail_2
public import LegoMu.LBCertTail_3
public import LegoMu.LBCertTail_4
public import LegoMu.LBCertTail_5
public import LegoMu.LBCertTail_6
public import LegoMu.LBCertTail_7
public import LegoMu.LBCertTail_8
public import LegoMu.LBCertTail_9
public import LegoMu.LBCertTail_10
public import LegoMu.LBCertTail_11
public import LegoMu.LBCertTail_12
public import LegoMu.LBCertTail_13
public import LegoMu.LBCertTail_14
public import LegoMu.LBCertTail_15

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

/-! ### Part 1: Assemble all 6 Core Shards (`286` rows) & 16 Tail Shards (`9,224` rows) -/

private lemma t3t_sub_size_le :
    t3t_0.size ≤ 2 ^ 12 ∧ t3t_1.size ≤ 2 ^ 12 ∧ t3t_2.size ≤ 2 ^ 12 ∧ t3t_3.size ≤ 2 ^ 12 := by
  decide +kernel

private lemma bktTree_wellSized (b : ℕ) : (bktTree b).wellSized = true := by
  match b with
  | 0 => exact t1_wellSized
  | 1 => exact t2_wellSized
  | 2 => exact t3c_wellSized
  | _ + 3 => exact t3t_wellSized

private lemma validRawShape_bounds {W : ℕ} {sh : List Brick2D} (h : validRawShape W sh = true) :
    ∀ b ∈ sh, 0 ≤ b.x ∧ b.x + b.lx ≤ (W : ℤ) ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ (W : ℤ) := by
  unfold validRawShape at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

private lemma simd_eq_combSum_t1 {Bc : List Brick2D} {pc : ℕ}
    (hkc : 1 ≤ Bc.length ∧ Bc.length ≤ 3) (hpc : pc < numParts Bc.length)
    (hBc : ∀ b ∈ Bc, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12) :
    evalBucketSIMD (buildBucketTablesFast 1 512 21 9 1 t1) Bc pc = bucketCombSum 21 9 t1 Bc pc := by
  have hv : ∀ r < t1.size, ∀ b ∈ (t1.get r).shape,
      0 ≤ b.x ∧ b.x + b.lx ≤ (9 : ℤ) + 1 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ (9 : ℤ) + 1 := fun r hr => by
    simpa [offOfBkt] using validRawShape_bounds (cert_h_valid 0 r hr).1
  rw [buildBucketTablesFast_eq t1_wellSized rfl hv]
  exact evalBucketSIMD_eq_combSum t1_wellSized (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩)
    (by rw [t1_size_eq]; decide) (by rw [t1_size_eq]; decide)
    (fun r hr => ⟨(cert_h_valid 0 r hr).2.1, hv r hr, fun pi hpi => ((cert_h_valid 0 r hr).2.2 pi hpi).2⟩)
    hkc hpc hBc
    (fun r hr pi _ => valid_offsets_lt_512 rfl (by omega) hkc
      (by have hl : (t1.get r).shape.length = 1 := (cert_h_valid 0 r hr).2.1; rw [hl]; decide) hpc pi)

private lemma simd_eq_combSum_t2 {Bc : List Brick2D} {pc : ℕ}
    (hkc : 1 ≤ Bc.length ∧ Bc.length ≤ 3) (hpc : pc < numParts Bc.length)
    (hBc : ∀ b ∈ Bc, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12) :
    evalBucketSIMD (buildBucketTablesFast 2 1024 23 11 10 t2) Bc pc = bucketCombSum 23 11 t2 Bc pc := by
  have hv : ∀ r < t2.size, ∀ b ∈ (t2.get r).shape,
      0 ≤ b.x ∧ b.x + b.lx ≤ (11 : ℤ) + 1 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ (11 : ℤ) + 1 := fun r hr => by
    simpa [offOfBkt] using validRawShape_bounds (cert_h_valid 1 r hr).1
  rw [buildBucketTablesFast_eq t2_wellSized rfl hv]
  exact evalBucketSIMD_eq_combSum t2_wellSized (Or.inr (Or.inl rfl)) (Or.inr ⟨rfl, rfl, rfl⟩)
    (by rw [t2_size_eq]; decide) (by rw [t2_size_eq]; decide)
    (fun r hr => ⟨(cert_h_valid 1 r hr).2.1, hv r hr, fun pi hpi => ((cert_h_valid 1 r hr).2.2 pi hpi).2⟩)
    hkc hpc hBc
    (fun r hr pi _ => valid_offsets_lt_512 rfl (by omega) hkc
      (by have hl : (t2.get r).shape.length = 2 := (cert_h_valid 1 r hr).2.1; rw [hl]; decide) hpc pi)

private lemma simd_eq_combSum_t3c {Bc : List Brick2D} {pc : ℕ}
    (hkc : 1 ≤ Bc.length ∧ Bc.length ≤ 3) (hpc : pc < numParts Bc.length)
    (hBc : ∀ b ∈ Bc, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12) :
    evalBucketSIMD (buildBucketTablesFast 3 512 21 9 3 t3c) Bc pc = bucketCombSum 21 9 t3c Bc pc := by
  have hv : ∀ r < t3c.size, ∀ b ∈ (t3c.get r).shape,
      0 ≤ b.x ∧ b.x + b.lx ≤ (9 : ℤ) + 1 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ (9 : ℤ) + 1 := fun r hr => by
    simpa [offOfBkt] using validRawShape_bounds (cert_h_valid 2 r hr).1
  rw [buildBucketTablesFast_eq t3c_wellSized rfl hv]
  exact evalBucketSIMD_eq_combSum t3c_wellSized (Or.inr (Or.inr rfl)) (Or.inl ⟨rfl, rfl, rfl⟩)
    (by rw [t3c_size_eq]; decide) (by rw [t3c_size_eq]; decide)
    (fun r hr => ⟨(cert_h_valid 2 r hr).2.1, hv r hr, fun pi hpi => ((cert_h_valid 2 r hr).2.2 pi hpi).2⟩)
    hkc hpc hBc
    (fun r hr pi _ => valid_offsets_lt_512 rfl (by omega) hkc
      (by have hl : (t3c.get r).shape.length = 3 := (cert_h_valid 2 r hr).2.1; rw [hl]; decide) hpc pi)

private lemma simd_eq_combSum_t3t_gen {t : LBTree RawEntry} {Bc : List Brick2D} {pc : ℕ}
    (hws : t.wellSized = true) (hsz : t.size ≤ 2 ^ 12)
    (hval : ∀ r < t.size, validRawShape 10 (t.get r).shape = true ∧ (t.get r).shape.length = 3 ∧
      ∀ pi < 5, 0 < (t.get r).weight pi ∧ (t.get r).weight pi < 2 ^ 32)
    (hkc : 1 ≤ Bc.length ∧ Bc.length ≤ 3) (hpc : pc < numParts Bc.length)
    (hBc : ∀ b ∈ Bc, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12) :
    evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t) Bc pc = bucketCombSum 21 9 t Bc pc := by
  have hv : ∀ r < t.size, ∀ b ∈ (t.get r).shape,
      0 ≤ b.x ∧ b.x + b.lx ≤ (9 : ℤ) + 1 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ (9 : ℤ) + 1 := fun r hr => by
    simpa using validRawShape_bounds (hval r hr).1
  rw [buildBucketTablesFast_eq hws rfl hv]
  exact evalBucketSIMD_eq_combSum hws (Or.inr (Or.inr rfl)) (Or.inl ⟨rfl, rfl, rfl⟩)
    hsz (le_trans hsz (by decide))
    (fun r hr => ⟨(hval r hr).2.1, hv r hr, fun pi hpi => ((hval r hr).2.2 pi hpi).2⟩)
    hkc hpc hBc
    (fun r hr pi _ => valid_offsets_lt_512 rfl (by omega) hkc
      (by rw [(hval r hr).2.1]; decide) hpc pi)

private lemma bucketCombSum_t3t_eq (Bc : List Brick2D) (pc : ℕ) :
    bucketCombSum 21 9 t3t Bc pc =
      bucketCombSum 21 9 t3t_0 Bc pc + bucketCombSum 21 9 t3t_1 Bc pc +
      (bucketCombSum 21 9 t3t_2 Bc pc + bucketCombSum 21 9 t3t_3 Bc pc) := by
  unfold t3t
  rw [bucketCombSum_node, bucketCombSum_node, bucketCombSum_node]

private lemma all_core_shards_ok (i : ℕ) (hi : i < 286) :
    let code := coreRowsTree.get i
    let r := code / 32; let b := (code / 8) % 4; let pi := code % 8
    let e := (bktTree b).get r
    let s1 := evalBucketSIMD (buildBucketTablesFast 1 512 21 9 1 t1) e.shape pi
    let s2 := evalBucketSIMD (buildBucketTablesFast 2 1024 23 11 10 t2) e.shape pi
    let s3c := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 3 t3c) e.shape pi
    let s3t0 := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_0) e.shape pi
    let s3t1 := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_1) e.shape pi
    let s3t2 := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_2) e.shape pi
    let s3t3 := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 12 t3t_3) e.shape pi
    P3_LB * e.weight pi ≤ W1_LB * s1 + W2_LB * s2 + W3_LB * (s3c + (s3t0 + s3t1 + (s3t2 + s3t3))) := by
  have hraw :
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
    if h0 : i < 47 then exact core_shard_0_spec i (by omega) h0
    else if h1 : i < 95 then exact core_shard_1_spec i (by omega) h1
    else if h2 : i < 143 then exact core_shard_2_spec i (by omega) h2
    else if h3 : i < 190 then exact core_shard_3_spec i (by omega) h3
    else if h4 : i < 238 then exact core_shard_4_spec i (by omega) h4
    else exact core_shard_5_spec i (by omega) hi
  simpa only [LBTree.getFast_eq_get coreRowsTree_wellSized, LBTree.getFast_eq_get (bktTree_wellSized _)] using hraw

private lemma all_tail_shards_ok (i : ℕ) (hi : i < 9224) :
    let code := tailRowsTree.get i
    let r := code / 32; let b := (code / 8) % 4; let pi := code % 8
    let e := (bktTree b).get r
    let s1 := evalBucketSIMD (buildBucketTablesFast 1 512 21 9 1 t1) e.shape pi
    let s2 := evalBucketSIMD (buildBucketTablesFast 2 1024 23 11 10 t2) e.shape pi
    let s3c := evalBucketSIMD (buildBucketTablesFast 3 512 21 9 3 t3c) e.shape pi
    P3_LB * e.weight pi ≤ W1_LB * s1 + W2_LB * s2 + W3_LB * s3c := by
  have hraw :
      checkTailRow
        (buildBucketTablesFast 1 512 21 9 1 t1)
        (buildBucketTablesFast 2 1024 23 11 10 t2)
        (buildBucketTablesFast 3 512 21 9 3 t3c)
        (tailRowsTree.getFast i) = true := by
    if h0 : i < 576 then exact tail_shard_0_spec i (by omega) h0
    else if h1 : i < 1153 then exact tail_shard_1_spec i (by omega) h1
    else if h2 : i < 1729 then exact tail_shard_2_spec i (by omega) h2
    else if h3 : i < 2306 then exact tail_shard_3_spec i (by omega) h3
    else if h4 : i < 2882 then exact tail_shard_4_spec i (by omega) h4
    else if h5 : i < 3459 then exact tail_shard_5_spec i (by omega) h5
    else if h6 : i < 4035 then exact tail_shard_6_spec i (by omega) h6
    else if h7 : i < 4612 then exact tail_shard_7_spec i (by omega) h7
    else if h8 : i < 5188 then exact tail_shard_8_spec i (by omega) h8
    else if h9 : i < 5765 then exact tail_shard_9_spec i (by omega) h9
    else if h10 : i < 6341 then exact tail_shard_10_spec i (by omega) h10
    else if h11 : i < 6918 then exact tail_shard_11_spec i (by omega) h11
    else if h12 : i < 7494 then exact tail_shard_12_spec i (by omega) h12
    else if h13 : i < 8071 then exact tail_shard_13_spec i (by omega) h13
    else if h14 : i < 8647 then exact tail_shard_14_spec i (by omega) h14
    else exact tail_shard_15_spec i (by omega) hi
  unfold checkTailRow at hraw
  simp only [LBTree.getFast_eq_get tailRowsTree_wellSized, LBTree.getFast_eq_get (bktTree_wellSized _),
    decide_eq_true_eq] at hraw
  exact hraw

/-! ### Part 2: Assemble Certified `LBCert` for `431 / 5` (`86.2`) -/

private lemma cert_h_valid' (bkt : Fin 4) (r : ℕ) (hr : r < (bktTree bkt.val).size) :
    validRawShape (offOfBkt bkt + 1) ((bktTree bkt.val).get r).shape = true ∧
    ((bktTree bkt.val).get r).shape.length = kOfBkt bkt ∧
    ∀ pi < numParts (kOfBkt bkt), 0 < ((bktTree bkt.val).get r).weight pi ∧ ((bktTree bkt.val).get r).weight pi < 2 ^ 32 :=
  cert_h_valid bkt r hr

private lemma cert_h_disj' (b1 b2 : Fin 4) (r1 r2 : ℕ)
    (hr1 : r1 < (bktTree b1.val).size) (hr2 : r2 < (bktTree b2.val).size)
    (heq : ((bktTree b1.val).get r1).shape = ((bktTree b2.val).get r2).shape) :
    b1 = b2 ∧ r1 = r2 :=
  cert_h_disj_shapes b1 b2 r1 r2 hr1 hr2 heq

lemma cert_h_cw (bkt : Fin 4) (r pi : ℕ)
    (hr : r < (match bkt.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).size)
    (hpi : pi < numParts (kOfBkt bkt)) :
    let e := (match bkt.val with | 0 => t1 | 1 => t2 | 2 => t3c | _ => t3t).get r
    431 ^ 3 * e.weight pi ≤
      431 ^ 2 * 5 * bucketCombSum 21 9 t1 e.shape pi +
      431 * 5 ^ 2 * bucketCombSum 23 11 t2 e.shape pi +
      5 ^ 3 * (bucketCombSum 21 9 t3c e.shape pi +
        if bkt.val ≠ 3 then bucketCombSum 21 9 t3t e.shape pi else 0) := by
  change r < (bktTree bkt.val).size at hr
  change 431 ^ 3 * ((bktTree bkt.val).get r).weight pi ≤
      431 ^ 2 * 5 * bucketCombSum 21 9 t1 ((bktTree bkt.val).get r).shape pi +
      431 * 5 ^ 2 * bucketCombSum 23 11 t2 ((bktTree bkt.val).get r).shape pi +
      5 ^ 3 * (bucketCombSum 21 9 t3c ((bktTree bkt.val).get r).shape pi +
        if bkt.val ≠ 3 then bucketCombSum 21 9 t3t ((bktTree bkt.val).get r).shape pi else 0)
  have hred := raw_reduces_to_checked_row bkt r hr pi hpi
  set e := (bktTree bkt.val).get r
  have he_valid := cert_h_valid' bkt r hr
  have he_bounds : ∀ b ∈ e.shape, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12 := by
    intro b hb
    have h1 := validRawShape_bounds he_valid.1 b hb
    have hW : (offOfBkt bkt + 1 : ℤ) ≤ 12 := by fin_cases bkt <;> decide
    omega
  have hke : 1 ≤ e.shape.length ∧ e.shape.length ≤ 3 := by
    have hl : e.shape.length = kOfBkt bkt := he_valid.2.1
    rw [hl]; fin_cases bkt <;> decide
  have hpi_e : pi < numParts e.shape.length := by
    have hl : e.shape.length = kOfBkt bkt := he_valid.2.1
    rwa [hl]
  have hmono : ∀ (b : Fin 4) (I : Isom2D) (Bc₁ : List Brick2D) (pc₁ : ℕ),
      BucketClosed I (kOfBkt b) (bktTree b.val) →
      1 ≤ Bc₁.length ∧ Bc₁.length ≤ 3 → pc₁ < numParts Bc₁.length →
      StateEquiv I Bc₁ pc₁ e.shape pi →
      bucketCombSum (offOfBkt b + 12) (offOfBkt b) (bktTree b.val) Bc₁ pc₁ ≤
        bucketCombSum (offOfBkt b + 12) (offOfBkt b) (bktTree b.val) e.shape pi := by
    intro b I Bc₁ pc₁ hcl hkc₁ hpc₁ hse
    apply bucketCombSum_le_of_isom rfl (by fin_cases b <;> decide)
      (fun j hj => ⟨(cert_h_valid' b j hj).1, (cert_h_valid' b j hj).2.1⟩)
      (fun r₁ hr₁ r₂ hr₂ hq => (cert_h_disj' b b r₁ r₂ hr₁ hr₂ hq).2)
      hcl hkc₁ hpc₁ hpi_e he_bounds hse
  by_cases hcore : bkt.val ≠ 3
  · simp [hcore] at hred ⊢
    obtain ⟨rowIdx, hri, I, hcl, hb', hr', hpi', hwt, hse⟩ := hred
    set rcode := coreRowsTree.get rowIdx
    set r' := rcode / 32
    set b' := (rcode / 8) % 4
    set pi' := rcode % 8
    set e' := (bktTree b').get r'
    have hri' : rowIdx < 286 := by rwa [coreRowsTree_size_eq] at hri
    have hsh := all_core_shards_ok rowIdx hri'
    have he'_valid : validRawShape (offOfBkt bkt + 1) e'.shape = true ∧ e'.shape.length = kOfBkt bkt := by
      have hv := cert_h_valid' bkt r' hr'
      exact ⟨by simpa [e', hb'] using hv.1, by simpa [e', hb'] using hv.2.1⟩
    have hke' : 1 ≤ e'.shape.length ∧ e'.shape.length ≤ 3 := by rw [he'_valid.2]; fin_cases bkt <;> decide
    have hpi'_e' : pi' < numParts e'.shape.length := by rwa [he'_valid.2]
    have he'_bounds : ∀ b ∈ e'.shape, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12 := by
      intro b hb
      have h1 := validRawShape_bounds he'_valid.1 b hb
      have hW : (offOfBkt bkt + 1 : ℤ) ≤ 12 := by fin_cases bkt <;> decide
      omega
    dsimp only at hsh
    rw [simd_eq_combSum_t1 hke' hpi'_e' he'_bounds,
        simd_eq_combSum_t2 hke' hpi'_e' he'_bounds,
        simd_eq_combSum_t3c hke' hpi'_e' he'_bounds,
        simd_eq_combSum_t3t_gen t3t_0_wellSized t3t_sub_size_le.1 (cert_h_valid_t3t_sub 0) hke' hpi'_e' he'_bounds,
        simd_eq_combSum_t3t_gen t3t_1_wellSized t3t_sub_size_le.2.1 (cert_h_valid_t3t_sub 1) hke' hpi'_e' he'_bounds,
        simd_eq_combSum_t3t_gen t3t_2_wellSized t3t_sub_size_le.2.2.1 (cert_h_valid_t3t_sub 2) hke' hpi'_e' he'_bounds,
        simd_eq_combSum_t3t_gen t3t_3_wellSized t3t_sub_size_le.2.2.2 (cert_h_valid_t3t_sub 3) hke' hpi'_e' he'_bounds,
        ← bucketCombSum_t3t_eq] at hsh
    have hm1 := hmono 0 I e'.shape pi' (hcl 0) hke' hpi'_e' hse
    have hm2 := hmono 1 I e'.shape pi' (hcl 1) hke' hpi'_e' hse
    have hm3c := hmono 2 I e'.shape pi' (hcl 2) hke' hpi'_e' hse
    have hm3t := hmono 3 I e'.shape pi' (hcl 3) hke' hpi'_e' hse
    change bucketCombSum 21 9 t1 e'.shape pi' ≤ bucketCombSum 21 9 t1 e.shape pi at hm1
    change bucketCombSum 23 11 t2 e'.shape pi' ≤ bucketCombSum 23 11 t2 e.shape pi at hm2
    change bucketCombSum 21 9 t3c e'.shape pi' ≤ bucketCombSum 21 9 t3c e.shape pi at hm3c
    change bucketCombSum 21 9 t3t e'.shape pi' ≤ bucketCombSum 21 9 t3t e.shape pi at hm3t
    rw [hwt]
    unfold P3_LB W1_LB W2_LB W3_LB P_LB Q_LB at hsh
    nlinarith
  · simp only [hcore, ↓reduceIte, add_zero] at hred ⊢
    obtain ⟨rowIdx, I, hri, hcl, hb', hr', hpi', hwt, hse⟩ := hred
    set rcode := tailRowsTree.get rowIdx
    set r' := rcode / 32
    set b' := (rcode / 8) % 4
    set pi' := rcode % 8
    set e' := (bktTree b').get r'
    have hri' : rowIdx < 9224 := by rwa [tailRowsTree_size_eq] at hri
    have hsh := all_tail_shards_ok rowIdx hri'
    have he'_valid : validRawShape (offOfBkt bkt + 1) e'.shape = true ∧ e'.shape.length = kOfBkt bkt := by
      have hv := cert_h_valid' bkt r' hr'
      exact ⟨by simpa [e', hb'] using hv.1, by simpa [e', hb'] using hv.2.1⟩
    have hke' : 1 ≤ e'.shape.length ∧ e'.shape.length ≤ 3 := by rw [he'_valid.2]; fin_cases bkt <;> decide
    have hpi'_e' : pi' < numParts e'.shape.length := by rwa [he'_valid.2]
    have he'_bounds : ∀ b ∈ e'.shape, 0 ≤ b.x ∧ b.x + b.lx ≤ 12 ∧ 0 ≤ b.y ∧ b.y + b.ly ≤ 12 := by
      intro b hb
      have h1 := validRawShape_bounds he'_valid.1 b hb
      have hW : (offOfBkt bkt + 1 : ℤ) ≤ 12 := by fin_cases bkt <;> decide
      omega
    dsimp only at hsh
    rw [simd_eq_combSum_t1 hke' hpi'_e' he'_bounds,
        simd_eq_combSum_t2 hke' hpi'_e' he'_bounds,
        simd_eq_combSum_t3c hke' hpi'_e' he'_bounds] at hsh
    have hm1 := hmono 0 I e'.shape pi' (hcl 0) hke' hpi'_e' hse
    have hm2 := hmono 1 I e'.shape pi' (hcl 1) hke' hpi'_e' hse
    have hm3c := hmono 2 I e'.shape pi' (hcl 2) hke' hpi'_e' hse
    change bucketCombSum 21 9 t1 e'.shape pi' ≤ bucketCombSum 21 9 t1 e.shape pi at hm1
    change bucketCombSum 23 11 t2 e'.shape pi' ≤ bucketCombSum 23 11 t2 e.shape pi at hm2
    change bucketCombSum 21 9 t3c e'.shape pi' ≤ bucketCombSum 21 9 t3c e.shape pi at hm3c
    rw [hwt]
    unfold P3_LB W1_LB W2_LB W3_LB P_LB Q_LB at hsh
    nlinarith

def cert431_5 : LBCert where
  P := 431
  Q := 5
  hP := by omega
  hQ := by omega
  t1 := t1
  t2 := t2
  t3c := t3c
  t3t := t3t
  h_valid := cert_h_valid
  h_disj_shapes := cert_h_disj_shapes
  h_base := cert_h_base
  h_cw := cert_h_cw

/-- Derive convergence of `(rootedCount n : ℝ)^(1/n) → legoMu` directly from `legoMu_tendsto_and_ub`. -/
private lemma rooted_tendsto_legoMu :
    Filter.Tendsto (fun n : ℕ => (rootedCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu) := by
  have h1 := legoMu_tendsto_and_ub.1
  have hlt : legoMu < legoMu + 1 := by linarith
  have hev := h1.eventually (gt_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hmu_ge1 : (1 : ℝ) ≤ legoMu := by
    have h1r : (rootedCount 1 : ℝ) ^ (1 / (1 : ℝ)) = 1 := by simp [rootedCount_one]
    have hbdd : BddAbove {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (rootedCount n : ℝ) ^ (1 / (n : ℝ))} := by
      -- Since `legoCount n^(1/n) → legoMu`, `rootedCount n ≤ 4 * legoCount n` is bounded!
      refine ⟨max (4 * (legoMu + 1)) (∑ k ∈ Finset.range (N + 1), (rootedCount k : ℝ)), ?_⟩
      rintro r ⟨n, hn, rfl⟩
      by_cases hge : N ≤ n
      · have hle := (hN n hge).le
        have hlc_pos : (0 : ℝ) ≤ (legoCount n : ℝ) := Nat.cast_nonneg _
        have hrc_le : (rootedCount n : ℝ) ≤ 4 * (legoCount n : ℝ) := by
          exact_mod_cast rootedCount_le_four_mul_legoCount n
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow_le : (rootedCount n : ℝ) ^ (1 / (n : ℝ)) ≤
            (4 : ℝ) ^ (1 / (n : ℝ)) * (legoCount n : ℝ) ^ (1 / (n : ℝ)) := by
          rw [← Real.mul_rpow (by positivity) hlc_pos]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrc_le (by positivity)
        have h4_le : (4 : ℝ) ^ (1 / (n : ℝ)) ≤ 4 := by
          calc (4 : ℝ) ^ (1 / (n : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hn_pos]; exact_mod_cast hn)
            _ = 4 := Real.rpow_one 4
        have hmu_nn : 0 ≤ legoMu + 1 := by
          have : (0 : ℝ) ≤ (legoCount n : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_nonneg hlc_pos _
          linarith
        have hlc_rpow_nn : 0 ≤ (legoCount n : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_nonneg hlc_pos _
        have h4_rpow_nn : 0 ≤ (4 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_nonneg (by norm_num) _
        nlinarith [le_max_left (4 * (legoMu + 1)) (∑ k ∈ Finset.range (N + 1), (rootedCount k : ℝ))]
      · have hltN : n < N + 1 := by omega
        have hrc_le : (rootedCount n : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), (rootedCount k : ℝ) :=
          Finset.single_le_sum (fun k _ => Nat.cast_nonneg (rootedCount k)) (Finset.mem_range.mpr hltN)
        have hrc_ge1 : (1 : ℝ) ≤ (rootedCount n : ℝ) := by exact_mod_cast rootedCount_pos hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow_le : (rootedCount n : ℝ) ^ (1 / (n : ℝ)) ≤ (rootedCount n : ℝ) := by
          calc (rootedCount n : ℝ) ^ (1 / (n : ℝ)) ≤ (rootedCount n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hrc_ge1 (by rw [div_le_one hn_pos]; exact_mod_cast hn)
            _ = (rootedCount n : ℝ) := Real.rpow_one _
        linarith [le_max_right (4 * (legoMu + 1)) (∑ k ∈ Finset.range (N + 1), (rootedCount k : ℝ))]
    rw [← h1r]
    exact le_csSup hbdd ⟨1, le_rfl, by simp⟩
  have hlam_pos : (0 : ℝ) < legoMu + 1 := by linarith
  let C : ℝ := 4 + ∑ k ∈ Finset.range (N + 1), (rootedCount k : ℝ)
  have hC_pos : 0 < C := by
    have : (0 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), (rootedCount k : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    dsimp [C]; linarith
  have hub : ∀ n : ℕ, 1 ≤ n → (rootedCount n : ℝ) ≤ C * (legoMu + 1) ^ n := by
    intro n hn
    by_cases hge : N ≤ n
    · have hle := (hN n hge).le
      have hlc_pos : (0 : ℝ) ≤ (legoCount n : ℝ) := Nat.cast_nonneg _
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlc_pow : (legoCount n : ℝ) ≤ (legoMu + 1) ^ n := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg hlc_pos _) hle (Nat.cast_nonneg n)
        rw [← Real.rpow_mul hlc_pos, one_div_mul_cancel hn_ne, Real.rpow_one, Real.rpow_natCast] at h
        exact h
      have hrc_le : (rootedCount n : ℝ) ≤ 4 * (legoCount n : ℝ) := by
        exact_mod_cast rootedCount_le_four_mul_legoCount n
      have hC_ge4 : (4 : ℝ) ≤ C := by
        have : (0 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), (rootedCount k : ℝ) :=
          Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        dsimp [C]; linarith
      have hpow_nn : (0 : ℝ) ≤ (legoMu + 1) ^ n := pow_nonneg hlam_pos.le n
      nlinarith
    · have hltN : n < N + 1 := by omega
      have hrc_le : (rootedCount n : ℝ) ≤ C := by
        have : (rootedCount n : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), (rootedCount k : ℝ) := Finset.single_le_sum (fun k _ => Nat.cast_nonneg (α := ℝ) (rootedCount k)) (Finset.mem_range.mpr hltN)
        dsimp [C]; linarith
      have hpow_ge1 : (1 : ℝ) ≤ (legoMu + 1) ^ n := one_le_pow₀ (M₀ := ℝ) (by linarith)
      nlinarith
  exact (tendsto_legoMu_of_exp_ub hC_pos hlam_pos hub).2.1

/-- Certified lower bound `431 / 5 ≤ legoMu` (`86.2 ≤ μ`), improving on `78.32 < μ` (Durhuus–Eilers 2005/2014) and `81 < μ` (Eilers 2016). -/
theorem legoMu_ge : (431 : ℝ) / 5 ≤ legoMu := by
  have h := legoMu_ge_of_cert cert431_5 rooted_tendsto_legoMu
  change ((431 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) ≤ legoMu at h
  norm_num at h ⊢
  exact h

end LegoMu.LB
