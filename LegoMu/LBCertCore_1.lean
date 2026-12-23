/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertCoreEval

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

private def cv_1_0_0 : List ℕ := [20234376421, 134101230132, 14951711010, 160939302405, 7875149387, 130568688335, 5287816865, 146364219989, 5400483701, 113115895663, 3369393903, 115255607810, 2619374441, 91001777162, 1526911518, 86497552055]
private def cv_1_0_1 : List ℕ := [17228232936, 98953263228, 10965359851, 134575330308, 5361935836, 96876266083, 3225631838, 120216042611, 3398919151, 85797911716, 1968435615, 97851583815, 1692615190, 72660785830, 963794473, 78189379066]
private def cv_1_0_2 : List ℕ := [17827556993, 109144483062, 12313346183, 120630646162, 5541346213, 103517328732, 3988948863, 103950442762, 3334609435, 89011503279, 2353439824, 82816510317, 1275597564, 73571974163, 885171585, 70726532370]
private def cv_1_0_3 : List ℕ := [8490699114, 99054491665, 10586017079, 98676943357, 3951638820, 101882680499, 3702971988, 95272290148, 3112279365, 88823778111, 2568075970, 77137932362, 1771699709, 67926406313, 1256689442, 55738614443]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b0_t0 : checkCoreT3tSub 0 47 cv_1_0_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b0_t1 : checkCoreT3tSub 1 47 cv_1_0_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b0_t2 : checkCoreT3tSub 2 47 cv_1_0_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b0_t3 : checkCoreT3tSub 3 47 cv_1_0_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_1_b0_base : checkCoreBaseList 47 cv_1_0_0 cv_1_0_1 cv_1_0_2 cv_1_0_3 = true := by decide +kernel
private def cv_1_1_0 : List ℕ := [1258591263, 73661194564, 706406075, 62990559685, 322190228, 52855626261, 87427869, 96912287640, 33596911237, 136822433577, 21795966154, 162191714010, 19172083703, 170399643438, 7976016639, 153073771160]
private def cv_1_1_1 : List ℕ := [763743842, 61668474556, 429045809, 63718437256, 230024144, 56711953014, 48676165, 108054295867, 39731429162, 135578652363, 27180775279, 149153151944, 17861243316, 152176355335, 6001941737, 132980994311]
private def cv_1_1_2 : List ℕ := [565773732, 65206739055, 405121852, 62396572736, 137417804, 59212091475, 43958113, 91040849929, 30795068171, 110323069329, 17800938066, 117353028594, 13527219135, 113730471411, 4558135224, 98440031586]
private def cv_1_1_3 : List ℕ := [855371323, 50066373646, 559074397, 37799726647, 257856068, 29196530364, 65639221, 38458931479, 9786003271, 53128986637, 6169920563, 66380007190, 5297973777, 76050191602, 2719090872, 73715632298]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b1_t0 : checkCoreT3tSub 0 63 cv_1_1_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b1_t1 : checkCoreT3tSub 1 63 cv_1_1_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b1_t2 : checkCoreT3tSub 2 63 cv_1_1_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b1_t3 : checkCoreT3tSub 3 63 cv_1_1_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_1_b1_base : checkCoreBaseList 63 cv_1_1_0 cv_1_1_1 cv_1_1_2 cv_1_1_3 = true := by decide +kernel
private def cv_1_2_0 : List ℕ := [5406227883, 119161245798, 2579367949, 88449708007, 1224626975, 63741565156, 318860885, 53058989177, 86583402, 106863880064, 29938107617, 125193590826, 35263165302, 143617010980, 18620552563, 154743614921]
private def cv_1_2_1 : List ℕ := [3760966109, 105169320591, 1824024061, 81744769034, 795761924, 65007607714, 236544913, 57045812956, 51692278, 133294657372, 38361461834, 120552645270, 34136523311, 158380269681, 25301379981, 135654557305]
private def cv_1_2_2 : List ℕ := [2693660865, 79856250666, 1024801511, 69067446126, 451652287, 61818085013, 112450590, 59014177405, 35314156, 97992555387, 24271360642, 93941825981, 23218054358, 109091641220, 12394822544, 102813279647]
private def cv_1_2_3 : List ℕ := [2131105191, 61371622511, 1216149755, 46637978226, 578397368, 34240841111, 176890850, 28261802679, 46011480, 36726808709, 7084286493, 46153515377, 10468432844, 45454492983, 3992758912, 56095969184]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b2_t0 : checkCoreT3tSub 0 79 cv_1_2_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b2_t1 : checkCoreT3tSub 1 79 cv_1_2_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b2_t2 : checkCoreT3tSub 2 79 cv_1_2_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_1_b2_t3 : checkCoreT3tSub 3 79 cv_1_2_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_1_b2_base : checkCoreBaseList 79 cv_1_2_0 cv_1_2_1 cv_1_2_2 cv_1_2_3 = true := by decide +kernel

theorem core_shard_1_spec (i : ℕ) (h1 : 47 ≤ i) (h2 : i < 95) :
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
  if h0 : i < 63 then exact checkCoreBatch_spec (n := 16) rfl core_1_b0_t0 core_1_b0_t1 core_1_b0_t2 core_1_b0_t3 core_1_b0_base i (by omega) (by omega)
  else if h1 : i < 79 then exact checkCoreBatch_spec (n := 16) rfl core_1_b1_t0 core_1_b1_t1 core_1_b1_t2 core_1_b1_t3 core_1_b1_base i (by omega) (by omega)
  else exact checkCoreBatch_spec (n := 16) rfl core_1_b2_t0 core_1_b2_t1 core_1_b2_t2 core_1_b2_t3 core_1_b2_base i (by omega) (by omega)

end LegoMu.LB
