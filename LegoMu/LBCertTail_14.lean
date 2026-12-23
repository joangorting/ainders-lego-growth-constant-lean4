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
private theorem tail_shard_14_b0 : checkTailShard 8071 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b1 : checkTailShard 8091 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b2 : checkTailShard 8111 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b3 : checkTailShard 8131 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b4 : checkTailShard 8151 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b5 : checkTailShard 8171 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b6 : checkTailShard 8191 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b7 : checkTailShard 8211 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b8 : checkTailShard 8231 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b9 : checkTailShard 8251 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b10 : checkTailShard 8271 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b11 : checkTailShard 8291 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b12 : checkTailShard 8311 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b13 : checkTailShard 8331 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b14 : checkTailShard 8351 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b15 : checkTailShard 8371 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b16 : checkTailShard 8391 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b17 : checkTailShard 8411 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b18 : checkTailShard 8431 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b19 : checkTailShard 8451 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b20 : checkTailShard 8471 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b21 : checkTailShard 8491 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b22 : checkTailShard 8511 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b23 : checkTailShard 8531 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b24 : checkTailShard 8551 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b25 : checkTailShard 8571 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b26 : checkTailShard 8591 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b27 : checkTailShard 8611 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_14_b28 : checkTailShard 8631 16 = true := by
  decide +kernel

theorem tail_shard_14_spec (i : ℕ) (h1 : 8071 ≤ i) (h2 : i < 8647) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 8091 then exact checkTailShard_spec tail_shard_14_b0 i (by omega) (by omega)
  else if h1 : i < 8111 then exact checkTailShard_spec tail_shard_14_b1 i (by omega) (by omega)
  else if h2 : i < 8131 then exact checkTailShard_spec tail_shard_14_b2 i (by omega) (by omega)
  else if h3 : i < 8151 then exact checkTailShard_spec tail_shard_14_b3 i (by omega) (by omega)
  else if h4 : i < 8171 then exact checkTailShard_spec tail_shard_14_b4 i (by omega) (by omega)
  else if h5 : i < 8191 then exact checkTailShard_spec tail_shard_14_b5 i (by omega) (by omega)
  else if h6 : i < 8211 then exact checkTailShard_spec tail_shard_14_b6 i (by omega) (by omega)
  else if h7 : i < 8231 then exact checkTailShard_spec tail_shard_14_b7 i (by omega) (by omega)
  else if h8 : i < 8251 then exact checkTailShard_spec tail_shard_14_b8 i (by omega) (by omega)
  else if h9 : i < 8271 then exact checkTailShard_spec tail_shard_14_b9 i (by omega) (by omega)
  else if h10 : i < 8291 then exact checkTailShard_spec tail_shard_14_b10 i (by omega) (by omega)
  else if h11 : i < 8311 then exact checkTailShard_spec tail_shard_14_b11 i (by omega) (by omega)
  else if h12 : i < 8331 then exact checkTailShard_spec tail_shard_14_b12 i (by omega) (by omega)
  else if h13 : i < 8351 then exact checkTailShard_spec tail_shard_14_b13 i (by omega) (by omega)
  else if h14 : i < 8371 then exact checkTailShard_spec tail_shard_14_b14 i (by omega) (by omega)
  else if h15 : i < 8391 then exact checkTailShard_spec tail_shard_14_b15 i (by omega) (by omega)
  else if h16 : i < 8411 then exact checkTailShard_spec tail_shard_14_b16 i (by omega) (by omega)
  else if h17 : i < 8431 then exact checkTailShard_spec tail_shard_14_b17 i (by omega) (by omega)
  else if h18 : i < 8451 then exact checkTailShard_spec tail_shard_14_b18 i (by omega) (by omega)
  else if h19 : i < 8471 then exact checkTailShard_spec tail_shard_14_b19 i (by omega) (by omega)
  else if h20 : i < 8491 then exact checkTailShard_spec tail_shard_14_b20 i (by omega) (by omega)
  else if h21 : i < 8511 then exact checkTailShard_spec tail_shard_14_b21 i (by omega) (by omega)
  else if h22 : i < 8531 then exact checkTailShard_spec tail_shard_14_b22 i (by omega) (by omega)
  else if h23 : i < 8551 then exact checkTailShard_spec tail_shard_14_b23 i (by omega) (by omega)
  else if h24 : i < 8571 then exact checkTailShard_spec tail_shard_14_b24 i (by omega) (by omega)
  else if h25 : i < 8591 then exact checkTailShard_spec tail_shard_14_b25 i (by omega) (by omega)
  else if h26 : i < 8611 then exact checkTailShard_spec tail_shard_14_b26 i (by omega) (by omega)
  else if h27 : i < 8631 then exact checkTailShard_spec tail_shard_14_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_14_b28 i (by omega) (by omega)

end LegoMu.LB
