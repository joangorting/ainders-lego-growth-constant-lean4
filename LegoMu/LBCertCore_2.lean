/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertCoreEval

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

private def cv_2_0_0 : List ℕ := [19807001248, 165873053292, 16248613694, 159979071647, 15088652633, 169472956657, 7254859085, 149604446039, 5664781140, 150732194704, 4866240472, 126067661458, 3565737607, 116958610659, 2291233720, 98541850419]
private def cv_2_0_1 : List ℕ := [20430312338, 167174781161, 16338709490, 133807405208, 12571187756, 164234926307, 5844676638, 124849490793, 4239384004, 140672785445, 3634960906, 105411650909, 2553460521, 108925298484, 1728149053, 83538988066]
private def cv_2_0_2 : List ℕ := [11201751177, 111544039017, 9135718296, 101364719615, 7787494594, 105292120798, 3273458639, 95052944460, 2735687372, 91492632693, 1880884819, 83157689344, 1571523433, 75871165115, 701500069, 70700749172]
private def cv_2_0_3 : List ℕ := [6588361929, 53068465566, 3188990614, 61093925833, 4868189108, 58338521740, 1671239854, 62348231323, 1720017142, 56454740386, 1295900959, 56504535312, 1200043340, 48494991390, 740486968, 46897023525]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b0_t0 : checkCoreT3tSub 0 95 cv_2_0_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b0_t1 : checkCoreT3tSub 1 95 cv_2_0_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b0_t2 : checkCoreT3tSub 2 95 cv_2_0_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b0_t3 : checkCoreT3tSub 3 95 cv_2_0_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_2_b0_base : checkCoreBaseList 95 cv_2_0_0 cv_2_0_1 cv_2_0_2 cv_2_0_3 = true := by decide +kernel
private def cv_2_1_0 : List ℕ := [1586805583, 86997681053, 1080176111, 77831982631, 739995934, 63270605057, 287869657, 52932002746, 78238569, 64979955663, 25809019008, 85105582995, 24746422865, 113486656112, 23515052646, 138715072513]
private def cv_2_1_1 : List ℕ := [1177898586, 83215930515, 738310402, 66905374743, 495336092, 65416896539, 217946341, 57172420698, 49179006, 109673893030, 42527174023, 134451691353, 38782928755, 158070132093, 31572052529, 153932517875]
private def cv_2_1_2 : List ℕ := [595372522, 66879224418, 310933631, 63442402725, 265946010, 61072822590, 82625759, 58766778713, 25308989, 100613511486, 39354826190, 100587597766, 25680003960, 103731644762, 17452667463, 102162670858]
private def cv_2_1_3 : List ℕ := [591308614, 39076354210, 345040642, 38706504190, 260832213, 31221688038, 105009287, 27461608313, 28314888, 34986455770, 11956495222, 33439480126, 7134671482, 35487484067, 4601053754, 43068056114]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b1_t0 : checkCoreT3tSub 0 111 cv_2_1_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b1_t1 : checkCoreT3tSub 1 111 cv_2_1_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b1_t2 : checkCoreT3tSub 2 111 cv_2_1_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b1_t3 : checkCoreT3tSub 3 111 cv_2_1_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_2_b1_base : checkCoreBaseList 111 cv_2_1_0 cv_2_1_1 cv_2_1_2 cv_2_1_3 = true := by decide +kernel
private def cv_2_2_0 : List ℕ := [28321805834, 145043342218, 13940306251, 163168097537, 15294307621, 162654279299, 12168146490, 164464791431, 11764748548, 161428549084, 6116077754, 149307032195, 5154704156, 142330743057, 4016848696, 124804103174]
private def cv_2_2_1 : List ℕ := [30595386890, 177872655825, 19938226644, 162885679548, 17744751646, 178736046335, 13030728593, 153038177151, 11052515791, 168161635326, 5368745855, 136282468040, 4355832655, 141201803416, 3237932303, 111749842012]
private def cv_2_2_2 : List ℕ := [16703156709, 106926542828, 8044898497, 103458974614, 7553126212, 105085051297, 5625601212, 98750844993, 5093705679, 96820608554, 2190109521, 90478885930, 1990334767, 84537220277, 1196746369, 79332386896]
private def cv_2_2_3 : List ℕ := [6068022439, 39541953231, 2311592288, 47944926113, 3501102979, 42809104040, 1713404907, 49855537357, 2524814268, 44848891946, 898681100, 49580238014, 1016504509, 43269326485, 674316236, 45696850233]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b2_t0 : checkCoreT3tSub 0 127 cv_2_2_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b2_t1 : checkCoreT3tSub 1 127 cv_2_2_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b2_t2 : checkCoreT3tSub 2 127 cv_2_2_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_2_b2_t3 : checkCoreT3tSub 3 127 cv_2_2_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_2_b2_base : checkCoreBaseList 127 cv_2_2_0 cv_2_2_1 cv_2_2_2 cv_2_2_3 = true := by decide +kernel

theorem core_shard_2_spec (i : ℕ) (h1 : 95 ≤ i) (h2 : i < 143) :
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
  if h0 : i < 111 then exact checkCoreBatch_spec (n := 16) rfl core_2_b0_t0 core_2_b0_t1 core_2_b0_t2 core_2_b0_t3 core_2_b0_base i (by omega) (by omega)
  else if h1 : i < 127 then exact checkCoreBatch_spec (n := 16) rfl core_2_b1_t0 core_2_b1_t1 core_2_b1_t2 core_2_b1_t3 core_2_b1_base i (by omega) (by omega)
  else exact checkCoreBatch_spec (n := 16) rfl core_2_b2_t0 core_2_b2_t1 core_2_b2_t2 core_2_b2_t3 core_2_b2_base i (by omega) (by omega)

end LegoMu.LB
