/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertCoreEval

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

private def cv_4_0_0 : List ℕ := [76796352047, 9798844872, 90494864710, 9312388137, 108889183478, 8996430518, 125314949783, 5140573899, 132427090353, 4565138158, 145550549534, 4800663461, 125325220131, 3043872250, 127336935090, 2940661433]
private def cv_4_0_1 : List ℕ := [137357592577, 15423831397, 155558060839, 13705330944, 167292690390, 10948671427, 172317113143, 6685758849, 161660535215, 4860833584, 156348614443, 4764333608, 143533119579, 3130239606, 130901271674, 2896084283]
private def cv_4_0_2 : List ℕ := [121976129812, 14006328822, 109962282520, 8433828773, 101609921974, 5375381207, 94338881126, 1995262902, 88351842829, 1356405156, 86494216808, 1354104226, 80072358747, 733471118, 77733427768, 728526970]
private def cv_4_0_3 : List ℕ := [40486219543, 3402352907, 34745087637, 1835534096, 32827206045, 1000393151, 31904528508, 317066048, 31155167993, 230059732, 35381596253, 259753767, 30519997129, 155045142, 34242983462, 170092863]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b0_t0 : checkCoreT3tSub 0 190 cv_4_0_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b0_t1 : checkCoreT3tSub 1 190 cv_4_0_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b0_t2 : checkCoreT3tSub 2 190 cv_4_0_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b0_t3 : checkCoreT3tSub 3 190 cv_4_0_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_4_b0_base : checkCoreBaseList 190 cv_4_0_0 cv_4_0_1 cv_4_0_2 cv_4_0_3 = true := by decide +kernel
private def cv_4_1_0 : List ℕ := [109715244643, 1875718577, 106513651184, 1700455139, 88123681333, 840620696, 85472464366, 728902012, 70230052201, 382377254, 70345976740, 326424550, 57165226205, 121049422, 51226617314, 33009742]
private def cv_4_1_1 : List ℕ := [119009347772, 1777923059, 104637045448, 1554671666, 92629272434, 793913681, 80277326438, 653255919, 73535549506, 321308860, 64207474658, 257042967, 61576034950, 96415212, 56291604401, 24157721]
private def cv_4_1_2 : List ℕ := [71956055429, 371297599, 69666351194, 365059942, 64780637215, 139170953, 62773404417, 136698981, 60889883726, 55913237, 59019670999, 54478667, 58846640225, 15782981, 58063436029, 4275334]
private def cv_4_1_3 : List ℕ := [29738977005, 102774226, 33008603591, 108341151, 28657500612, 57989582, 31637936203, 59165411, 27629873810, 30055695, 30507079517, 29691518, 26756733492, 11954823, 26236916594, 3430299]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b1_t0 : checkCoreT3tSub 0 206 cv_4_1_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b1_t1 : checkCoreT3tSub 1 206 cv_4_1_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b1_t2 : checkCoreT3tSub 2 206 cv_4_1_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b1_t3 : checkCoreT3tSub 3 206 cv_4_1_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_4_b1_base : checkCoreBaseList 206 cv_4_1_0 cv_4_1_1 cv_4_1_2 cv_4_1_3 = true := by decide +kernel
private def cv_4_2_0 : List ℕ := [76468383581, 2004339042, 85451291467, 2543833257, 97044202297, 3158649343, 104828789163, 3009076118, 108119334977, 2565501022, 101573886942, 1646389927, 107644483941, 1682283898, 89898460464, 990436675]
private def cv_4_2_1 : List ℕ := [129901396945, 4850481824, 141911185668, 5214532323, 147201209884, 4929488751, 146346869499, 4099499268, 135532001465, 2873885395, 119995847427, 1797555371, 114545577971, 1779539791, 100727012326, 996964233]
private def cv_4_2_2 : List ℕ := [116258734834, 3757576971, 102679439125, 2681412157, 92871645401, 1915776643, 84117092156, 1133659702, 78762746260, 727832405, 72328365634, 370017107, 70592389436, 370807068, 66570802127, 177378425]
private def cv_4_2_3 : List ℕ := [39164757182, 553872571, 33458735320, 344233993, 31167668974, 245429297, 29787033398, 162926992, 29041112082, 109587110, 28525418209, 70457327, 31955194374, 79328167, 28048777097, 46442581]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b2_t0 : checkCoreT3tSub 0 222 cv_4_2_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b2_t1 : checkCoreT3tSub 1 222 cv_4_2_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b2_t2 : checkCoreT3tSub 2 222 cv_4_2_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_4_b2_t3 : checkCoreT3tSub 3 222 cv_4_2_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_4_b2_base : checkCoreBaseList 222 cv_4_2_0 cv_4_2_1 cv_4_2_2 cv_4_2_3 = true := by decide +kernel

theorem core_shard_4_spec (i : ℕ) (h1 : 190 ≤ i) (h2 : i < 238) :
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
  if h0 : i < 206 then exact checkCoreBatch_spec (n := 16) rfl core_4_b0_t0 core_4_b0_t1 core_4_b0_t2 core_4_b0_t3 core_4_b0_base i (by omega) (by omega)
  else if h1 : i < 222 then exact checkCoreBatch_spec (n := 16) rfl core_4_b1_t0 core_4_b1_t1 core_4_b1_t2 core_4_b1_t3 core_4_b1_base i (by omega) (by omega)
  else exact checkCoreBatch_spec (n := 16) rfl core_4_b2_t0 core_4_b2_t1 core_4_b2_t2 core_4_b2_t3 core_4_b2_base i (by omega) (by omega)

end LegoMu.LB
