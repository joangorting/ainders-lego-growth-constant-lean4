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
private theorem tail_shard_8_b0 : checkTailShard 4612 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b1 : checkTailShard 4632 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b2 : checkTailShard 4652 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b3 : checkTailShard 4672 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b4 : checkTailShard 4692 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b5 : checkTailShard 4712 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b6 : checkTailShard 4732 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b7 : checkTailShard 4752 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b8 : checkTailShard 4772 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b9 : checkTailShard 4792 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b10 : checkTailShard 4812 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b11 : checkTailShard 4832 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b12 : checkTailShard 4852 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b13 : checkTailShard 4872 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b14 : checkTailShard 4892 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b15 : checkTailShard 4912 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b16 : checkTailShard 4932 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b17 : checkTailShard 4952 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b18 : checkTailShard 4972 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b19 : checkTailShard 4992 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b20 : checkTailShard 5012 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b21 : checkTailShard 5032 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b22 : checkTailShard 5052 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b23 : checkTailShard 5072 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b24 : checkTailShard 5092 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b25 : checkTailShard 5112 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b26 : checkTailShard 5132 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b27 : checkTailShard 5152 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_8_b28 : checkTailShard 5172 16 = true := by
  decide +kernel

theorem tail_shard_8_spec (i : ℕ) (h1 : 4612 ≤ i) (h2 : i < 5188) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 4632 then exact checkTailShard_spec tail_shard_8_b0 i (by omega) (by omega)
  else if h1 : i < 4652 then exact checkTailShard_spec tail_shard_8_b1 i (by omega) (by omega)
  else if h2 : i < 4672 then exact checkTailShard_spec tail_shard_8_b2 i (by omega) (by omega)
  else if h3 : i < 4692 then exact checkTailShard_spec tail_shard_8_b3 i (by omega) (by omega)
  else if h4 : i < 4712 then exact checkTailShard_spec tail_shard_8_b4 i (by omega) (by omega)
  else if h5 : i < 4732 then exact checkTailShard_spec tail_shard_8_b5 i (by omega) (by omega)
  else if h6 : i < 4752 then exact checkTailShard_spec tail_shard_8_b6 i (by omega) (by omega)
  else if h7 : i < 4772 then exact checkTailShard_spec tail_shard_8_b7 i (by omega) (by omega)
  else if h8 : i < 4792 then exact checkTailShard_spec tail_shard_8_b8 i (by omega) (by omega)
  else if h9 : i < 4812 then exact checkTailShard_spec tail_shard_8_b9 i (by omega) (by omega)
  else if h10 : i < 4832 then exact checkTailShard_spec tail_shard_8_b10 i (by omega) (by omega)
  else if h11 : i < 4852 then exact checkTailShard_spec tail_shard_8_b11 i (by omega) (by omega)
  else if h12 : i < 4872 then exact checkTailShard_spec tail_shard_8_b12 i (by omega) (by omega)
  else if h13 : i < 4892 then exact checkTailShard_spec tail_shard_8_b13 i (by omega) (by omega)
  else if h14 : i < 4912 then exact checkTailShard_spec tail_shard_8_b14 i (by omega) (by omega)
  else if h15 : i < 4932 then exact checkTailShard_spec tail_shard_8_b15 i (by omega) (by omega)
  else if h16 : i < 4952 then exact checkTailShard_spec tail_shard_8_b16 i (by omega) (by omega)
  else if h17 : i < 4972 then exact checkTailShard_spec tail_shard_8_b17 i (by omega) (by omega)
  else if h18 : i < 4992 then exact checkTailShard_spec tail_shard_8_b18 i (by omega) (by omega)
  else if h19 : i < 5012 then exact checkTailShard_spec tail_shard_8_b19 i (by omega) (by omega)
  else if h20 : i < 5032 then exact checkTailShard_spec tail_shard_8_b20 i (by omega) (by omega)
  else if h21 : i < 5052 then exact checkTailShard_spec tail_shard_8_b21 i (by omega) (by omega)
  else if h22 : i < 5072 then exact checkTailShard_spec tail_shard_8_b22 i (by omega) (by omega)
  else if h23 : i < 5092 then exact checkTailShard_spec tail_shard_8_b23 i (by omega) (by omega)
  else if h24 : i < 5112 then exact checkTailShard_spec tail_shard_8_b24 i (by omega) (by omega)
  else if h25 : i < 5132 then exact checkTailShard_spec tail_shard_8_b25 i (by omega) (by omega)
  else if h26 : i < 5152 then exact checkTailShard_spec tail_shard_8_b26 i (by omega) (by omega)
  else if h27 : i < 5172 then exact checkTailShard_spec tail_shard_8_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_8_b28 i (by omega) (by omega)

end LegoMu.LB
