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
private theorem tail_shard_10_b0 : checkTailShard 5765 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b1 : checkTailShard 5785 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b2 : checkTailShard 5805 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b3 : checkTailShard 5825 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b4 : checkTailShard 5845 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b5 : checkTailShard 5865 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b6 : checkTailShard 5885 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b7 : checkTailShard 5905 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b8 : checkTailShard 5925 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b9 : checkTailShard 5945 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b10 : checkTailShard 5965 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b11 : checkTailShard 5985 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b12 : checkTailShard 6005 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b13 : checkTailShard 6025 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b14 : checkTailShard 6045 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b15 : checkTailShard 6065 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b16 : checkTailShard 6085 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b17 : checkTailShard 6105 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b18 : checkTailShard 6125 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b19 : checkTailShard 6145 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b20 : checkTailShard 6165 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b21 : checkTailShard 6185 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b22 : checkTailShard 6205 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b23 : checkTailShard 6225 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b24 : checkTailShard 6245 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b25 : checkTailShard 6265 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b26 : checkTailShard 6285 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b27 : checkTailShard 6305 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_10_b28 : checkTailShard 6325 16 = true := by
  decide +kernel

theorem tail_shard_10_spec (i : ℕ) (h1 : 5765 ≤ i) (h2 : i < 6341) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 5785 then exact checkTailShard_spec tail_shard_10_b0 i (by omega) (by omega)
  else if h1 : i < 5805 then exact checkTailShard_spec tail_shard_10_b1 i (by omega) (by omega)
  else if h2 : i < 5825 then exact checkTailShard_spec tail_shard_10_b2 i (by omega) (by omega)
  else if h3 : i < 5845 then exact checkTailShard_spec tail_shard_10_b3 i (by omega) (by omega)
  else if h4 : i < 5865 then exact checkTailShard_spec tail_shard_10_b4 i (by omega) (by omega)
  else if h5 : i < 5885 then exact checkTailShard_spec tail_shard_10_b5 i (by omega) (by omega)
  else if h6 : i < 5905 then exact checkTailShard_spec tail_shard_10_b6 i (by omega) (by omega)
  else if h7 : i < 5925 then exact checkTailShard_spec tail_shard_10_b7 i (by omega) (by omega)
  else if h8 : i < 5945 then exact checkTailShard_spec tail_shard_10_b8 i (by omega) (by omega)
  else if h9 : i < 5965 then exact checkTailShard_spec tail_shard_10_b9 i (by omega) (by omega)
  else if h10 : i < 5985 then exact checkTailShard_spec tail_shard_10_b10 i (by omega) (by omega)
  else if h11 : i < 6005 then exact checkTailShard_spec tail_shard_10_b11 i (by omega) (by omega)
  else if h12 : i < 6025 then exact checkTailShard_spec tail_shard_10_b12 i (by omega) (by omega)
  else if h13 : i < 6045 then exact checkTailShard_spec tail_shard_10_b13 i (by omega) (by omega)
  else if h14 : i < 6065 then exact checkTailShard_spec tail_shard_10_b14 i (by omega) (by omega)
  else if h15 : i < 6085 then exact checkTailShard_spec tail_shard_10_b15 i (by omega) (by omega)
  else if h16 : i < 6105 then exact checkTailShard_spec tail_shard_10_b16 i (by omega) (by omega)
  else if h17 : i < 6125 then exact checkTailShard_spec tail_shard_10_b17 i (by omega) (by omega)
  else if h18 : i < 6145 then exact checkTailShard_spec tail_shard_10_b18 i (by omega) (by omega)
  else if h19 : i < 6165 then exact checkTailShard_spec tail_shard_10_b19 i (by omega) (by omega)
  else if h20 : i < 6185 then exact checkTailShard_spec tail_shard_10_b20 i (by omega) (by omega)
  else if h21 : i < 6205 then exact checkTailShard_spec tail_shard_10_b21 i (by omega) (by omega)
  else if h22 : i < 6225 then exact checkTailShard_spec tail_shard_10_b22 i (by omega) (by omega)
  else if h23 : i < 6245 then exact checkTailShard_spec tail_shard_10_b23 i (by omega) (by omega)
  else if h24 : i < 6265 then exact checkTailShard_spec tail_shard_10_b24 i (by omega) (by omega)
  else if h25 : i < 6285 then exact checkTailShard_spec tail_shard_10_b25 i (by omega) (by omega)
  else if h26 : i < 6305 then exact checkTailShard_spec tail_shard_10_b26 i (by omega) (by omega)
  else if h27 : i < 6325 then exact checkTailShard_spec tail_shard_10_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_10_b28 i (by omega) (by omega)

end LegoMu.LB
