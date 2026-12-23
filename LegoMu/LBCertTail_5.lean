/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertRowEval

@[expose] public section

namespace LegoMu.LB

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b0 : checkTailShard 2882 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b1 : checkTailShard 2902 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b2 : checkTailShard 2922 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b3 : checkTailShard 2942 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b4 : checkTailShard 2962 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b5 : checkTailShard 2982 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b6 : checkTailShard 3002 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b7 : checkTailShard 3022 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b8 : checkTailShard 3042 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b9 : checkTailShard 3062 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b10 : checkTailShard 3082 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b11 : checkTailShard 3102 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b12 : checkTailShard 3122 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b13 : checkTailShard 3142 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b14 : checkTailShard 3162 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b15 : checkTailShard 3182 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b16 : checkTailShard 3202 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b17 : checkTailShard 3222 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b18 : checkTailShard 3242 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b19 : checkTailShard 3262 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b20 : checkTailShard 3282 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b21 : checkTailShard 3302 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b22 : checkTailShard 3322 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b23 : checkTailShard 3342 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b24 : checkTailShard 3362 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b25 : checkTailShard 3382 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b26 : checkTailShard 3402 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b27 : checkTailShard 3422 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_5_b28 : checkTailShard 3442 17 = true := by
  decide +kernel

theorem tail_shard_5_spec (i : ℕ) (h1 : 2882 ≤ i) (h2 : i < 3459) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 2902 then exact checkTailShard_spec tail_shard_5_b0 i (by omega) (by omega)
  else if h1 : i < 2922 then exact checkTailShard_spec tail_shard_5_b1 i (by omega) (by omega)
  else if h2 : i < 2942 then exact checkTailShard_spec tail_shard_5_b2 i (by omega) (by omega)
  else if h3 : i < 2962 then exact checkTailShard_spec tail_shard_5_b3 i (by omega) (by omega)
  else if h4 : i < 2982 then exact checkTailShard_spec tail_shard_5_b4 i (by omega) (by omega)
  else if h5 : i < 3002 then exact checkTailShard_spec tail_shard_5_b5 i (by omega) (by omega)
  else if h6 : i < 3022 then exact checkTailShard_spec tail_shard_5_b6 i (by omega) (by omega)
  else if h7 : i < 3042 then exact checkTailShard_spec tail_shard_5_b7 i (by omega) (by omega)
  else if h8 : i < 3062 then exact checkTailShard_spec tail_shard_5_b8 i (by omega) (by omega)
  else if h9 : i < 3082 then exact checkTailShard_spec tail_shard_5_b9 i (by omega) (by omega)
  else if h10 : i < 3102 then exact checkTailShard_spec tail_shard_5_b10 i (by omega) (by omega)
  else if h11 : i < 3122 then exact checkTailShard_spec tail_shard_5_b11 i (by omega) (by omega)
  else if h12 : i < 3142 then exact checkTailShard_spec tail_shard_5_b12 i (by omega) (by omega)
  else if h13 : i < 3162 then exact checkTailShard_spec tail_shard_5_b13 i (by omega) (by omega)
  else if h14 : i < 3182 then exact checkTailShard_spec tail_shard_5_b14 i (by omega) (by omega)
  else if h15 : i < 3202 then exact checkTailShard_spec tail_shard_5_b15 i (by omega) (by omega)
  else if h16 : i < 3222 then exact checkTailShard_spec tail_shard_5_b16 i (by omega) (by omega)
  else if h17 : i < 3242 then exact checkTailShard_spec tail_shard_5_b17 i (by omega) (by omega)
  else if h18 : i < 3262 then exact checkTailShard_spec tail_shard_5_b18 i (by omega) (by omega)
  else if h19 : i < 3282 then exact checkTailShard_spec tail_shard_5_b19 i (by omega) (by omega)
  else if h20 : i < 3302 then exact checkTailShard_spec tail_shard_5_b20 i (by omega) (by omega)
  else if h21 : i < 3322 then exact checkTailShard_spec tail_shard_5_b21 i (by omega) (by omega)
  else if h22 : i < 3342 then exact checkTailShard_spec tail_shard_5_b22 i (by omega) (by omega)
  else if h23 : i < 3362 then exact checkTailShard_spec tail_shard_5_b23 i (by omega) (by omega)
  else if h24 : i < 3382 then exact checkTailShard_spec tail_shard_5_b24 i (by omega) (by omega)
  else if h25 : i < 3402 then exact checkTailShard_spec tail_shard_5_b25 i (by omega) (by omega)
  else if h26 : i < 3422 then exact checkTailShard_spec tail_shard_5_b26 i (by omega) (by omega)
  else if h27 : i < 3442 then exact checkTailShard_spec tail_shard_5_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_5_b28 i (by omega) (by omega)

end LegoMu.LB
