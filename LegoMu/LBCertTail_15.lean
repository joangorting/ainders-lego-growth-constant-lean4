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
private theorem tail_shard_15_b0 : checkTailShard 8647 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b1 : checkTailShard 8667 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b2 : checkTailShard 8687 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b3 : checkTailShard 8707 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b4 : checkTailShard 8727 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b5 : checkTailShard 8747 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b6 : checkTailShard 8767 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b7 : checkTailShard 8787 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b8 : checkTailShard 8807 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b9 : checkTailShard 8827 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b10 : checkTailShard 8847 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b11 : checkTailShard 8867 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b12 : checkTailShard 8887 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b13 : checkTailShard 8907 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b14 : checkTailShard 8927 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b15 : checkTailShard 8947 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b16 : checkTailShard 8967 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b17 : checkTailShard 8987 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b18 : checkTailShard 9007 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b19 : checkTailShard 9027 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b20 : checkTailShard 9047 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b21 : checkTailShard 9067 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b22 : checkTailShard 9087 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b23 : checkTailShard 9107 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b24 : checkTailShard 9127 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b25 : checkTailShard 9147 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b26 : checkTailShard 9167 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b27 : checkTailShard 9187 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_15_b28 : checkTailShard 9207 17 = true := by
  decide +kernel

theorem tail_shard_15_spec (i : ℕ) (h1 : 8647 ≤ i) (h2 : i < 9224) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 8667 then exact checkTailShard_spec tail_shard_15_b0 i (by omega) (by omega)
  else if h1 : i < 8687 then exact checkTailShard_spec tail_shard_15_b1 i (by omega) (by omega)
  else if h2 : i < 8707 then exact checkTailShard_spec tail_shard_15_b2 i (by omega) (by omega)
  else if h3 : i < 8727 then exact checkTailShard_spec tail_shard_15_b3 i (by omega) (by omega)
  else if h4 : i < 8747 then exact checkTailShard_spec tail_shard_15_b4 i (by omega) (by omega)
  else if h5 : i < 8767 then exact checkTailShard_spec tail_shard_15_b5 i (by omega) (by omega)
  else if h6 : i < 8787 then exact checkTailShard_spec tail_shard_15_b6 i (by omega) (by omega)
  else if h7 : i < 8807 then exact checkTailShard_spec tail_shard_15_b7 i (by omega) (by omega)
  else if h8 : i < 8827 then exact checkTailShard_spec tail_shard_15_b8 i (by omega) (by omega)
  else if h9 : i < 8847 then exact checkTailShard_spec tail_shard_15_b9 i (by omega) (by omega)
  else if h10 : i < 8867 then exact checkTailShard_spec tail_shard_15_b10 i (by omega) (by omega)
  else if h11 : i < 8887 then exact checkTailShard_spec tail_shard_15_b11 i (by omega) (by omega)
  else if h12 : i < 8907 then exact checkTailShard_spec tail_shard_15_b12 i (by omega) (by omega)
  else if h13 : i < 8927 then exact checkTailShard_spec tail_shard_15_b13 i (by omega) (by omega)
  else if h14 : i < 8947 then exact checkTailShard_spec tail_shard_15_b14 i (by omega) (by omega)
  else if h15 : i < 8967 then exact checkTailShard_spec tail_shard_15_b15 i (by omega) (by omega)
  else if h16 : i < 8987 then exact checkTailShard_spec tail_shard_15_b16 i (by omega) (by omega)
  else if h17 : i < 9007 then exact checkTailShard_spec tail_shard_15_b17 i (by omega) (by omega)
  else if h18 : i < 9027 then exact checkTailShard_spec tail_shard_15_b18 i (by omega) (by omega)
  else if h19 : i < 9047 then exact checkTailShard_spec tail_shard_15_b19 i (by omega) (by omega)
  else if h20 : i < 9067 then exact checkTailShard_spec tail_shard_15_b20 i (by omega) (by omega)
  else if h21 : i < 9087 then exact checkTailShard_spec tail_shard_15_b21 i (by omega) (by omega)
  else if h22 : i < 9107 then exact checkTailShard_spec tail_shard_15_b22 i (by omega) (by omega)
  else if h23 : i < 9127 then exact checkTailShard_spec tail_shard_15_b23 i (by omega) (by omega)
  else if h24 : i < 9147 then exact checkTailShard_spec tail_shard_15_b24 i (by omega) (by omega)
  else if h25 : i < 9167 then exact checkTailShard_spec tail_shard_15_b25 i (by omega) (by omega)
  else if h26 : i < 9187 then exact checkTailShard_spec tail_shard_15_b26 i (by omega) (by omega)
  else if h27 : i < 9207 then exact checkTailShard_spec tail_shard_15_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_15_b28 i (by omega) (by omega)

end LegoMu.LB
