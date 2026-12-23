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
private theorem tail_shard_0_b0 : checkTailShard 0 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b1 : checkTailShard 20 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b2 : checkTailShard 40 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b3 : checkTailShard 60 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b4 : checkTailShard 80 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b5 : checkTailShard 100 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b6 : checkTailShard 120 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b7 : checkTailShard 140 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b8 : checkTailShard 160 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b9 : checkTailShard 180 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b10 : checkTailShard 200 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b11 : checkTailShard 220 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b12 : checkTailShard 240 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b13 : checkTailShard 260 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b14 : checkTailShard 280 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b15 : checkTailShard 300 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b16 : checkTailShard 320 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b17 : checkTailShard 340 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b18 : checkTailShard 360 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b19 : checkTailShard 380 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b20 : checkTailShard 400 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b21 : checkTailShard 420 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b22 : checkTailShard 440 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b23 : checkTailShard 460 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b24 : checkTailShard 480 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b25 : checkTailShard 500 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b26 : checkTailShard 520 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b27 : checkTailShard 540 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_0_b28 : checkTailShard 560 16 = true := by
  decide +kernel

theorem tail_shard_0_spec (i : ℕ) (h1 : 0 ≤ i) (h2 : i < 576) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 20 then exact checkTailShard_spec tail_shard_0_b0 i (by omega) (by omega)
  else if h1 : i < 40 then exact checkTailShard_spec tail_shard_0_b1 i (by omega) (by omega)
  else if h2 : i < 60 then exact checkTailShard_spec tail_shard_0_b2 i (by omega) (by omega)
  else if h3 : i < 80 then exact checkTailShard_spec tail_shard_0_b3 i (by omega) (by omega)
  else if h4 : i < 100 then exact checkTailShard_spec tail_shard_0_b4 i (by omega) (by omega)
  else if h5 : i < 120 then exact checkTailShard_spec tail_shard_0_b5 i (by omega) (by omega)
  else if h6 : i < 140 then exact checkTailShard_spec tail_shard_0_b6 i (by omega) (by omega)
  else if h7 : i < 160 then exact checkTailShard_spec tail_shard_0_b7 i (by omega) (by omega)
  else if h8 : i < 180 then exact checkTailShard_spec tail_shard_0_b8 i (by omega) (by omega)
  else if h9 : i < 200 then exact checkTailShard_spec tail_shard_0_b9 i (by omega) (by omega)
  else if h10 : i < 220 then exact checkTailShard_spec tail_shard_0_b10 i (by omega) (by omega)
  else if h11 : i < 240 then exact checkTailShard_spec tail_shard_0_b11 i (by omega) (by omega)
  else if h12 : i < 260 then exact checkTailShard_spec tail_shard_0_b12 i (by omega) (by omega)
  else if h13 : i < 280 then exact checkTailShard_spec tail_shard_0_b13 i (by omega) (by omega)
  else if h14 : i < 300 then exact checkTailShard_spec tail_shard_0_b14 i (by omega) (by omega)
  else if h15 : i < 320 then exact checkTailShard_spec tail_shard_0_b15 i (by omega) (by omega)
  else if h16 : i < 340 then exact checkTailShard_spec tail_shard_0_b16 i (by omega) (by omega)
  else if h17 : i < 360 then exact checkTailShard_spec tail_shard_0_b17 i (by omega) (by omega)
  else if h18 : i < 380 then exact checkTailShard_spec tail_shard_0_b18 i (by omega) (by omega)
  else if h19 : i < 400 then exact checkTailShard_spec tail_shard_0_b19 i (by omega) (by omega)
  else if h20 : i < 420 then exact checkTailShard_spec tail_shard_0_b20 i (by omega) (by omega)
  else if h21 : i < 440 then exact checkTailShard_spec tail_shard_0_b21 i (by omega) (by omega)
  else if h22 : i < 460 then exact checkTailShard_spec tail_shard_0_b22 i (by omega) (by omega)
  else if h23 : i < 480 then exact checkTailShard_spec tail_shard_0_b23 i (by omega) (by omega)
  else if h24 : i < 500 then exact checkTailShard_spec tail_shard_0_b24 i (by omega) (by omega)
  else if h25 : i < 520 then exact checkTailShard_spec tail_shard_0_b25 i (by omega) (by omega)
  else if h26 : i < 540 then exact checkTailShard_spec tail_shard_0_b26 i (by omega) (by omega)
  else if h27 : i < 560 then exact checkTailShard_spec tail_shard_0_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_0_b28 i (by omega) (by omega)

end LegoMu.LB
