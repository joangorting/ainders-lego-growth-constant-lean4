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
private theorem tail_shard_11_b0 : checkTailShard 6341 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b1 : checkTailShard 6361 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b2 : checkTailShard 6381 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b3 : checkTailShard 6401 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b4 : checkTailShard 6421 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b5 : checkTailShard 6441 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b6 : checkTailShard 6461 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b7 : checkTailShard 6481 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b8 : checkTailShard 6501 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b9 : checkTailShard 6521 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b10 : checkTailShard 6541 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b11 : checkTailShard 6561 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b12 : checkTailShard 6581 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b13 : checkTailShard 6601 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b14 : checkTailShard 6621 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b15 : checkTailShard 6641 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b16 : checkTailShard 6661 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b17 : checkTailShard 6681 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b18 : checkTailShard 6701 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b19 : checkTailShard 6721 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b20 : checkTailShard 6741 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b21 : checkTailShard 6761 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b22 : checkTailShard 6781 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b23 : checkTailShard 6801 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b24 : checkTailShard 6821 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b25 : checkTailShard 6841 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b26 : checkTailShard 6861 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b27 : checkTailShard 6881 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_11_b28 : checkTailShard 6901 17 = true := by
  decide +kernel

theorem tail_shard_11_spec (i : ℕ) (h1 : 6341 ≤ i) (h2 : i < 6918) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 6361 then exact checkTailShard_spec tail_shard_11_b0 i (by omega) (by omega)
  else if h1 : i < 6381 then exact checkTailShard_spec tail_shard_11_b1 i (by omega) (by omega)
  else if h2 : i < 6401 then exact checkTailShard_spec tail_shard_11_b2 i (by omega) (by omega)
  else if h3 : i < 6421 then exact checkTailShard_spec tail_shard_11_b3 i (by omega) (by omega)
  else if h4 : i < 6441 then exact checkTailShard_spec tail_shard_11_b4 i (by omega) (by omega)
  else if h5 : i < 6461 then exact checkTailShard_spec tail_shard_11_b5 i (by omega) (by omega)
  else if h6 : i < 6481 then exact checkTailShard_spec tail_shard_11_b6 i (by omega) (by omega)
  else if h7 : i < 6501 then exact checkTailShard_spec tail_shard_11_b7 i (by omega) (by omega)
  else if h8 : i < 6521 then exact checkTailShard_spec tail_shard_11_b8 i (by omega) (by omega)
  else if h9 : i < 6541 then exact checkTailShard_spec tail_shard_11_b9 i (by omega) (by omega)
  else if h10 : i < 6561 then exact checkTailShard_spec tail_shard_11_b10 i (by omega) (by omega)
  else if h11 : i < 6581 then exact checkTailShard_spec tail_shard_11_b11 i (by omega) (by omega)
  else if h12 : i < 6601 then exact checkTailShard_spec tail_shard_11_b12 i (by omega) (by omega)
  else if h13 : i < 6621 then exact checkTailShard_spec tail_shard_11_b13 i (by omega) (by omega)
  else if h14 : i < 6641 then exact checkTailShard_spec tail_shard_11_b14 i (by omega) (by omega)
  else if h15 : i < 6661 then exact checkTailShard_spec tail_shard_11_b15 i (by omega) (by omega)
  else if h16 : i < 6681 then exact checkTailShard_spec tail_shard_11_b16 i (by omega) (by omega)
  else if h17 : i < 6701 then exact checkTailShard_spec tail_shard_11_b17 i (by omega) (by omega)
  else if h18 : i < 6721 then exact checkTailShard_spec tail_shard_11_b18 i (by omega) (by omega)
  else if h19 : i < 6741 then exact checkTailShard_spec tail_shard_11_b19 i (by omega) (by omega)
  else if h20 : i < 6761 then exact checkTailShard_spec tail_shard_11_b20 i (by omega) (by omega)
  else if h21 : i < 6781 then exact checkTailShard_spec tail_shard_11_b21 i (by omega) (by omega)
  else if h22 : i < 6801 then exact checkTailShard_spec tail_shard_11_b22 i (by omega) (by omega)
  else if h23 : i < 6821 then exact checkTailShard_spec tail_shard_11_b23 i (by omega) (by omega)
  else if h24 : i < 6841 then exact checkTailShard_spec tail_shard_11_b24 i (by omega) (by omega)
  else if h25 : i < 6861 then exact checkTailShard_spec tail_shard_11_b25 i (by omega) (by omega)
  else if h26 : i < 6881 then exact checkTailShard_spec tail_shard_11_b26 i (by omega) (by omega)
  else if h27 : i < 6901 then exact checkTailShard_spec tail_shard_11_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_11_b28 i (by omega) (by omega)

end LegoMu.LB
