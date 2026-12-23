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
private theorem tail_shard_7_b0 : checkTailShard 4035 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b1 : checkTailShard 4055 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b2 : checkTailShard 4075 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b3 : checkTailShard 4095 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b4 : checkTailShard 4115 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b5 : checkTailShard 4135 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b6 : checkTailShard 4155 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b7 : checkTailShard 4175 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b8 : checkTailShard 4195 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b9 : checkTailShard 4215 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b10 : checkTailShard 4235 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b11 : checkTailShard 4255 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b12 : checkTailShard 4275 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b13 : checkTailShard 4295 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b14 : checkTailShard 4315 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b15 : checkTailShard 4335 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b16 : checkTailShard 4355 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b17 : checkTailShard 4375 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b18 : checkTailShard 4395 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b19 : checkTailShard 4415 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b20 : checkTailShard 4435 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b21 : checkTailShard 4455 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b22 : checkTailShard 4475 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b23 : checkTailShard 4495 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b24 : checkTailShard 4515 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b25 : checkTailShard 4535 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b26 : checkTailShard 4555 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b27 : checkTailShard 4575 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_7_b28 : checkTailShard 4595 17 = true := by
  decide +kernel

theorem tail_shard_7_spec (i : ℕ) (h1 : 4035 ≤ i) (h2 : i < 4612) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 4055 then exact checkTailShard_spec tail_shard_7_b0 i (by omega) (by omega)
  else if h1 : i < 4075 then exact checkTailShard_spec tail_shard_7_b1 i (by omega) (by omega)
  else if h2 : i < 4095 then exact checkTailShard_spec tail_shard_7_b2 i (by omega) (by omega)
  else if h3 : i < 4115 then exact checkTailShard_spec tail_shard_7_b3 i (by omega) (by omega)
  else if h4 : i < 4135 then exact checkTailShard_spec tail_shard_7_b4 i (by omega) (by omega)
  else if h5 : i < 4155 then exact checkTailShard_spec tail_shard_7_b5 i (by omega) (by omega)
  else if h6 : i < 4175 then exact checkTailShard_spec tail_shard_7_b6 i (by omega) (by omega)
  else if h7 : i < 4195 then exact checkTailShard_spec tail_shard_7_b7 i (by omega) (by omega)
  else if h8 : i < 4215 then exact checkTailShard_spec tail_shard_7_b8 i (by omega) (by omega)
  else if h9 : i < 4235 then exact checkTailShard_spec tail_shard_7_b9 i (by omega) (by omega)
  else if h10 : i < 4255 then exact checkTailShard_spec tail_shard_7_b10 i (by omega) (by omega)
  else if h11 : i < 4275 then exact checkTailShard_spec tail_shard_7_b11 i (by omega) (by omega)
  else if h12 : i < 4295 then exact checkTailShard_spec tail_shard_7_b12 i (by omega) (by omega)
  else if h13 : i < 4315 then exact checkTailShard_spec tail_shard_7_b13 i (by omega) (by omega)
  else if h14 : i < 4335 then exact checkTailShard_spec tail_shard_7_b14 i (by omega) (by omega)
  else if h15 : i < 4355 then exact checkTailShard_spec tail_shard_7_b15 i (by omega) (by omega)
  else if h16 : i < 4375 then exact checkTailShard_spec tail_shard_7_b16 i (by omega) (by omega)
  else if h17 : i < 4395 then exact checkTailShard_spec tail_shard_7_b17 i (by omega) (by omega)
  else if h18 : i < 4415 then exact checkTailShard_spec tail_shard_7_b18 i (by omega) (by omega)
  else if h19 : i < 4435 then exact checkTailShard_spec tail_shard_7_b19 i (by omega) (by omega)
  else if h20 : i < 4455 then exact checkTailShard_spec tail_shard_7_b20 i (by omega) (by omega)
  else if h21 : i < 4475 then exact checkTailShard_spec tail_shard_7_b21 i (by omega) (by omega)
  else if h22 : i < 4495 then exact checkTailShard_spec tail_shard_7_b22 i (by omega) (by omega)
  else if h23 : i < 4515 then exact checkTailShard_spec tail_shard_7_b23 i (by omega) (by omega)
  else if h24 : i < 4535 then exact checkTailShard_spec tail_shard_7_b24 i (by omega) (by omega)
  else if h25 : i < 4555 then exact checkTailShard_spec tail_shard_7_b25 i (by omega) (by omega)
  else if h26 : i < 4575 then exact checkTailShard_spec tail_shard_7_b26 i (by omega) (by omega)
  else if h27 : i < 4595 then exact checkTailShard_spec tail_shard_7_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_7_b28 i (by omega) (by omega)

end LegoMu.LB
