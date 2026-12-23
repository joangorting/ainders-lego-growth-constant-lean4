/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertCoreEval

@[expose] public section

namespace LegoMu.LB

open LegoMu LegoMu.BitSIMD

private def cv_0_0_0 : List ℕ := [24500334719, 70026821425, 33961746646, 89639096532, 31998666588, 184342194584, 86120878573, 89628644219, 81640558203, 37602540216, 108453672802, 23399502771, 112908746952, 17459203939, 133066531401, 20657480516]
private def cv_0_0_1 : List ℕ := [27237234560, 65053397617, 35322265829, 71771501848, 29025803064, 164129707518, 72850652794, 80540074285, 82758072272, 35939318022, 92489750606, 25836800674, 85271943413, 16994910459, 108349922237, 17446013222]
private def cv_0_0_2 : List ℕ := [28872274726, 76706553372, 42293032522, 95516375644, 36996497803, 195894523672, 92113199796, 97220343620, 94254032130, 42180760358, 111267663798, 29833820299, 114740772614, 20242349658, 125729902910, 23084557934]
private def cv_0_0_3 : List ℕ := [13010031686, 43199200050, 17870807941, 81348389005, 24100416275, 148198440065, 64965491665, 56247661933, 58242450697, 21347147584, 73468577962, 13849926588, 109055457383, 17536326315, 101283791329, 12737749200]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b0_t0 : checkCoreT3tSub 0 0 cv_0_0_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b0_t1 : checkCoreT3tSub 1 0 cv_0_0_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b0_t2 : checkCoreT3tSub 2 0 cv_0_0_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b0_t3 : checkCoreT3tSub 3 0 cv_0_0_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_0_b0_base : checkCoreBaseList 0 cv_0_0_0 cv_0_0_1 cv_0_0_2 cv_0_0_3 = true := by decide +kernel
private def cv_0_1_0 : List ℕ := [119330284611, 13046692218, 147502113863, 7354614560, 116990241275, 4597638625, 135486095506, 5070363611, 102872617430, 2921848468, 108273609724, 2479759371, 84743283863, 1325145646, 82697033871, 1195430134]
private def cv_0_1_1 : List ℕ := [86270277466, 10135266678, 118116951468, 4613702986, 84889051358, 2511696893, 106789424260, 2883838166, 76153679287, 1488941349, 89365879275, 1445685289, 66655806107, 735164679, 73555263539, 655406541]
private def cv_0_1_2 : List ℕ := [115329035939, 14096201975, 127438135548, 6309866698, 107682277244, 4236097911, 108557880387, 3801272412, 90782330766, 2461752128, 84852414375, 1449445598, 73827138458, 907185279, 71728210461, 637985810]
private def cv_0_1_3 : List ℕ := [122506090007, 13266688357, 123435459731, 5148720592, 124476126320, 4577406450, 118044419307, 4045045084, 106314816539, 3130890414, 93357085750, 2297445252, 78911638286, 1528343598, 64973085117, 1122411975]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b1_t0 : checkCoreT3tSub 0 16 cv_0_1_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b1_t1 : checkCoreT3tSub 1 16 cv_0_1_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b1_t2 : checkCoreT3tSub 2 16 cv_0_1_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b1_t3 : checkCoreT3tSub 3 16 cv_0_1_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_0_b1_base : checkCoreBaseList 16 cv_0_1_0 cv_0_1_1 cv_0_1_2 cv_0_1_3 = true := by decide +kernel
private def cv_0_2_0 : List ℕ := [70235187185, 601352796, 61627110382, 309672440, 52464028260, 83310173, 83303241763, 34033891582, 98529389097, 34224284568, 123161067889, 22694059064, 126340805716, 19521051853, 149009174574]
private def cv_0_2_1 : List ℕ := [58470167360, 329609879, 61836054983, 191418187, 56221830279, 39081491, 83513765755, 36447346429, 80942265662, 28986697260, 111399433058, 25546534947, 96562446807, 17625088642, 127226196891]
private def cv_0_2_2 : List ℕ := [65279062705, 410789699, 62731407202, 152355322, 59334139977, 49407473, 83012289614, 35910887361, 89814941470, 31733982752, 110218342681, 23000163735, 107596091529, 17294196507, 121458668298]
private def cv_0_2_3 : List ℕ := [55810787652, 682751999, 41410235611, 337428661, 30153956046, 84602761, 40726627962, 13256750742, 65371730387, 19460477795, 62848992800, 9387058898, 87644779537, 13783494246, 83177359777]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b2_t0 : checkCoreT3tSub 0 32 cv_0_2_0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b2_t1 : checkCoreT3tSub 1 32 cv_0_2_1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b2_t2 : checkCoreT3tSub 2 32 cv_0_2_2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem core_0_b2_t3 : checkCoreT3tSub 3 32 cv_0_2_3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem core_0_b2_base : checkCoreBaseList 32 cv_0_2_0 cv_0_2_1 cv_0_2_2 cv_0_2_3 = true := by decide +kernel

theorem core_shard_0_spec (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 47) :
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
  if h0 : i < 16 then exact checkCoreBatch_spec (n := 16) rfl core_0_b0_t0 core_0_b0_t1 core_0_b0_t2 core_0_b0_t3 core_0_b0_base i (by omega) (by omega)
  else if h1 : i < 32 then exact checkCoreBatch_spec (n := 16) rfl core_0_b1_t0 core_0_b1_t1 core_0_b1_t2 core_0_b1_t3 core_0_b1_base i (by omega) (by omega)
  else exact checkCoreBatch_spec (n := 15) rfl core_0_b2_t0 core_0_b2_t1 core_0_b2_t2 core_0_b2_t3 core_0_b2_base i (by omega) (by omega)

end LegoMu.LB
