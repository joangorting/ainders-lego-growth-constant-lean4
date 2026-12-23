/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertCoreEval

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

private def cv_3_0_0 : List ℕ := [3179390590, 110743856783, 1864928356, 97453619853, 1395606586, 83220252395, 865931322, 77123075177, 637636977, 61910808009, 237692207, 52548555213, 64776442, 75589301531, 15579824081, 92666426744]
private def cv_3_0_1 : List ℕ := [2506832396, 107986646944, 1503604075, 86199811821, 1106595874, 82194631602, 630618493, 67831758767, 449287518, 64920695241, 187522565, 57075067309, 43524891, 136177640950, 22264147732, 158119259342]
private def cv_3_0_2 : List ℕ := [1089587988, 71834854584, 433224178, 68377563292, 404944633, 64643323881, 187767656, 62038101535, 174942998, 60275050074, 54436511, 58510281965, 16148576, 121801631032, 21256769941, 112635367517]
private def cv_3_0_3 : List ℕ := [688422380, 38624514375, 383874613, 39783787089, 337815410, 33312729227, 174429090, 34834960559, 145884449, 28955363222, 52975499, 26858540086, 15146368, 40904359879, 5627355522, 35870329679]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b0_t0 : checkCoreT3tSub 0 143 cv_3_0_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b0_t1 : checkCoreT3tSub 1 143 cv_3_0_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b0_t2 : checkCoreT3tSub 2 143 cv_3_0_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b0_t3 : checkCoreT3tSub 3 143 cv_3_0_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_3_b0_base : checkCoreBaseList 143 cv_3_0_0 cv_3_0_1 cv_3_0_2 cv_3_0_3 = true := by decide +kernel
private def cv_3_1_0 : List ℕ := [14427668957, 116266060240, 13708729911, 140137726507, 7073239445, 163174017454, 7796095592, 151593484207, 6517882449, 160000484020, 6410267662, 145101739257, 4495913685, 140720536682, 4069232670, 127143959232]
private def cv_3_1_1 : List ℕ := [19633859819, 175301113473, 15519700916, 186371850216, 8733774147, 181770075159, 8490960039, 178359119328, 6577721246, 162796928141, 6055605371, 160368337119, 4357401008, 138202832981, 3778251644, 133311947380]
private def cv_3_1_2 : List ℕ := [12749260231, 107536152810, 8478289722, 103461526166, 3155725277, 102072829181, 3134247039, 98194170433, 2336420662, 94555745789, 2224602526, 88572946757, 1356185341, 84715129827, 1291408446, 78165298333]
private def cv_3_1_3 : List ℕ := [3094429945, 35086513741, 1786768821, 35754491035, 623520171, 42432828292, 836704660, 36170743498, 540478491, 42094055563, 687173549, 36159801213, 429788454, 40700992552, 495058459, 34952059455]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b1_t0 : checkCoreT3tSub 0 159 cv_3_1_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b1_t1 : checkCoreT3tSub 1 159 cv_3_1_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b1_t2 : checkCoreT3tSub 2 159 cv_3_1_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b1_t3 : checkCoreT3tSub 3 159 cv_3_1_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_3_b1_base : checkCoreBaseList 159 cv_3_1_0 cv_3_1_1 cv_3_1_2 cv_3_1_3 = true := by decide +kernel
private def cv_3_2_0 : List ℕ := [2856771563, 117379258167, 2436245435, 100029726938, 1289017516, 92463172969, 1044696074, 76949947229, 585398488, 74227908213, 466758140, 59591900591, 169369516, 51904208051, 46837558]
private def cv_3_2_1 : List ℕ := [2556817520, 111357766562, 2099381446, 102166376549, 1165619432, 84975328078, 898685640, 78804617932, 482271755, 66839043391, 357998459, 63612834648, 145555030, 56776994038, 34913680]
private def cv_3_2_2 : List ℕ := [714389669, 74791892752, 677706737, 68205552926, 259836551, 65665930413, 250032226, 62648075370, 108623785, 60509905381, 103842636, 59501908419, 31083262, 58265424661, 8871439]
private def cv_3_2_3 : List ℕ := [309281366, 38286274720, 326389581, 32449566013, 175310735, 35032858654, 165104734, 29798903499, 81954912, 32329354705, 74003406, 27618591048, 27618690, 26483540662, 7962579]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b2_t0 : checkCoreT3tSub 0 175 cv_3_2_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b2_t1 : checkCoreT3tSub 1 175 cv_3_2_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b2_t2 : checkCoreT3tSub 2 175 cv_3_2_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_3_b2_t3 : checkCoreT3tSub 3 175 cv_3_2_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_3_b2_base : checkCoreBaseList 175 cv_3_2_0 cv_3_2_1 cv_3_2_2 cv_3_2_3 = true := by decide +kernel

theorem core_shard_3_spec (i : ℕ) (h1 : 143 ≤ i) (h2 : i < 190) :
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
  if h0 : i < 159 then exact checkCoreBatch_spec (n := 16) rfl core_3_b0_t0 core_3_b0_t1 core_3_b0_t2 core_3_b0_t3 core_3_b0_base i (by omega) (by omega)
  else if h1 : i < 175 then exact checkCoreBatch_spec (n := 16) rfl core_3_b1_t0 core_3_b1_t1 core_3_b1_t2 core_3_b1_t3 core_3_b1_base i (by omega) (by omega)
  else exact checkCoreBatch_spec (n := 15) rfl core_3_b2_t0 core_3_b2_t1 core_3_b2_t2 core_3_b2_t3 core_3_b2_base i (by omega) (by omega)

end LegoMu.LB
