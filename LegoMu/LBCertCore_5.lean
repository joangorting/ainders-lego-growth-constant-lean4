/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertCoreEval

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

private def cv_5_0_0 : List ℕ := [91431962284, 944029098, 75180901531, 464375564, 76198682069, 424448809, 63249351623, 222223992, 65446307681, 200420496, 54629828293, 76429614, 50530456203, 20376115, 68757784076, 1248934652]
private def cv_5_0_1 : List ℕ := [92469664310, 935073342, 81272710123, 448088978, 73040736765, 400500004, 67691382174, 187158783, 60619988334, 164611368, 59412922735, 59598030, 55767131613, 15436370, 109495532766, 2934708417]
private def cv_5_0_2 : List ℕ := [64736618275, 176217546, 61896372054, 63619159, 60121468431, 63160527, 59524087122, 25050758, 57770406855, 24686572, 58358363993, 7102423, 57916727808, 1822746, 99844241793, 2279916716]
private def cv_5_0_3 : List ℕ := [31201231261, 50033165, 27452585204, 27145423, 30425006968, 28083203, 26879354519, 14199651, 29784056743, 14179771, 26404925779, 5618779, 26130067346, 1558993, 34821636749, 316771378]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b0_t0 : checkCoreT3tSub 0 238 cv_5_0_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b0_t1 : checkCoreT3tSub 1 238 cv_5_0_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b0_t2 : checkCoreT3tSub 2 238 cv_5_0_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b0_t3 : checkCoreT3tSub 3 238 cv_5_0_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_5_b0_base : checkCoreBaseList 238 cv_5_0_0 cv_5_0_1 cv_5_0_2 cv_5_0_3 = true := by decide +kernel
private def cv_5_1_0 : List ℕ := [74923025466, 1535560060, 82388326219, 1799951267, 86905133702, 1643923744, 88074528849, 1347115207, 83002968587, 848041274, 75032731108, 508200369, 79053299031, 507235632, 65713261228, 256976701]
private def cv_5_1_1 : List ℕ := [117482677892, 3125151769, 119496472373, 2843836123, 117129428278, 2292659969, 107964399803, 1546379295, 96492311358, 938936113, 83286079696, 506617795, 78167438584, 507712203, 70890343722, 233010180]
private def cv_5_1_2 : List ℕ := [89624078647, 1602989296, 81751324872, 1083816933, 74839829722, 594258651, 70664538692, 357333723, 66206244375, 170143176, 62580119677, 76885105, 60892080345, 77064261, 59888115609, 26373333]
private def cv_5_1_3 : List ℕ := [30941340433, 195055173, 29208816105, 127272039, 28141143476, 76155294, 27559855875, 46275208, 27217628244, 27876969, 26958031081, 17939367, 29989801512, 19614614, 26672306405, 10847406]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b1_t0 : checkCoreT3tSub 0 254 cv_5_1_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b1_t1 : checkCoreT3tSub 1 254 cv_5_1_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b1_t2 : checkCoreT3tSub 2 254 cv_5_1_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b1_t3 : checkCoreT3tSub 3 254 cv_5_1_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_5_b1_base : checkCoreBaseList 254 cv_5_1_0 cv_5_1_1 cv_5_1_2 cv_5_1_3 = true := by decide +kernel
private def cv_5_2_0 : List ℕ := [68753958097, 245301092, 58133418338, 127262930, 61499561823, 120296510, 52684910798, 45639729, 49977189595, 11649570, 62521356948, 129222980, 58148470484, 63288935, 55749359514, 29658784]
private def cv_5_2_1 : List ℕ := [64946974976, 224913528, 62552945174, 102870931, 56729814978, 97297749, 57575035739, 35910201, 55297243643, 9242976, 58002622655, 106182295, 53509003382, 49265871, 51386594864, 22854252]
private def cv_5_2_2 : List ℕ := [58182985840, 26386323, 58616233650, 9878647, 56902295561, 9812410, 58034904197, 2786385, 57823277016, 690865, 56953917734, 9121313, 56377927527, 3119320, 56144412964, 822301]
private def cv_5_2_3 : List ℕ := [29613254291, 11270854, 26401867872, 5730404, 29309363325, 5730404, 26185748940, 2253911, 26065236305, 586089, 29188559739, 3658346, 29069131839, 1867645, 28960890832, 397697]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b2_t0 : checkCoreT3tSub 0 270 cv_5_2_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b2_t1 : checkCoreT3tSub 1 270 cv_5_2_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b2_t2 : checkCoreT3tSub 2 270 cv_5_2_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_5_b2_t3 : checkCoreT3tSub 3 270 cv_5_2_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_5_b2_base : checkCoreBaseList 270 cv_5_2_0 cv_5_2_1 cv_5_2_2 cv_5_2_3 = true := by decide +kernel

theorem core_shard_5_spec (i : ℕ) (h1 : 238 ≤ i) (h2 : i < 286) :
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
  if h0 : i < 254 then exact checkCoreBatch_spec (n := 16) rfl core_5_b0_t0 core_5_b0_t1 core_5_b0_t2 core_5_b0_t3 core_5_b0_base i (by omega) (by omega)
  else if h1 : i < 270 then exact checkCoreBatch_spec (n := 16) rfl core_5_b1_t0 core_5_b1_t1 core_5_b1_t2 core_5_b1_t3 core_5_b1_base i (by omega) (by omega)
  else exact checkCoreBatch_spec (n := 16) rfl core_5_b2_t0 core_5_b2_t1 core_5_b2_t2 core_5_b2_t3 core_5_b2_base i (by omega) (by omega)

end LegoMu.LB
