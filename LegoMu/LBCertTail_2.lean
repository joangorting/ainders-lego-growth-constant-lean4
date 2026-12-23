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
private theorem tail_shard_2_b0 : checkTailShard 1153 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b1 : checkTailShard 1173 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b2 : checkTailShard 1193 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b3 : checkTailShard 1213 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b4 : checkTailShard 1233 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b5 : checkTailShard 1253 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b6 : checkTailShard 1273 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b7 : checkTailShard 1293 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b8 : checkTailShard 1313 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b9 : checkTailShard 1333 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b10 : checkTailShard 1353 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b11 : checkTailShard 1373 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b12 : checkTailShard 1393 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b13 : checkTailShard 1413 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b14 : checkTailShard 1433 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b15 : checkTailShard 1453 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b16 : checkTailShard 1473 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b17 : checkTailShard 1493 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b18 : checkTailShard 1513 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b19 : checkTailShard 1533 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b20 : checkTailShard 1553 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b21 : checkTailShard 1573 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b22 : checkTailShard 1593 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b23 : checkTailShard 1613 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b24 : checkTailShard 1633 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b25 : checkTailShard 1653 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b26 : checkTailShard 1673 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b27 : checkTailShard 1693 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_2_b28 : checkTailShard 1713 16 = true := by
  decide +kernel

theorem tail_shard_2_spec (i : ℕ) (h1 : 1153 ≤ i) (h2 : i < 1729) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 1173 then exact checkTailShard_spec tail_shard_2_b0 i (by omega) (by omega)
  else if h1 : i < 1193 then exact checkTailShard_spec tail_shard_2_b1 i (by omega) (by omega)
  else if h2 : i < 1213 then exact checkTailShard_spec tail_shard_2_b2 i (by omega) (by omega)
  else if h3 : i < 1233 then exact checkTailShard_spec tail_shard_2_b3 i (by omega) (by omega)
  else if h4 : i < 1253 then exact checkTailShard_spec tail_shard_2_b4 i (by omega) (by omega)
  else if h5 : i < 1273 then exact checkTailShard_spec tail_shard_2_b5 i (by omega) (by omega)
  else if h6 : i < 1293 then exact checkTailShard_spec tail_shard_2_b6 i (by omega) (by omega)
  else if h7 : i < 1313 then exact checkTailShard_spec tail_shard_2_b7 i (by omega) (by omega)
  else if h8 : i < 1333 then exact checkTailShard_spec tail_shard_2_b8 i (by omega) (by omega)
  else if h9 : i < 1353 then exact checkTailShard_spec tail_shard_2_b9 i (by omega) (by omega)
  else if h10 : i < 1373 then exact checkTailShard_spec tail_shard_2_b10 i (by omega) (by omega)
  else if h11 : i < 1393 then exact checkTailShard_spec tail_shard_2_b11 i (by omega) (by omega)
  else if h12 : i < 1413 then exact checkTailShard_spec tail_shard_2_b12 i (by omega) (by omega)
  else if h13 : i < 1433 then exact checkTailShard_spec tail_shard_2_b13 i (by omega) (by omega)
  else if h14 : i < 1453 then exact checkTailShard_spec tail_shard_2_b14 i (by omega) (by omega)
  else if h15 : i < 1473 then exact checkTailShard_spec tail_shard_2_b15 i (by omega) (by omega)
  else if h16 : i < 1493 then exact checkTailShard_spec tail_shard_2_b16 i (by omega) (by omega)
  else if h17 : i < 1513 then exact checkTailShard_spec tail_shard_2_b17 i (by omega) (by omega)
  else if h18 : i < 1533 then exact checkTailShard_spec tail_shard_2_b18 i (by omega) (by omega)
  else if h19 : i < 1553 then exact checkTailShard_spec tail_shard_2_b19 i (by omega) (by omega)
  else if h20 : i < 1573 then exact checkTailShard_spec tail_shard_2_b20 i (by omega) (by omega)
  else if h21 : i < 1593 then exact checkTailShard_spec tail_shard_2_b21 i (by omega) (by omega)
  else if h22 : i < 1613 then exact checkTailShard_spec tail_shard_2_b22 i (by omega) (by omega)
  else if h23 : i < 1633 then exact checkTailShard_spec tail_shard_2_b23 i (by omega) (by omega)
  else if h24 : i < 1653 then exact checkTailShard_spec tail_shard_2_b24 i (by omega) (by omega)
  else if h25 : i < 1673 then exact checkTailShard_spec tail_shard_2_b25 i (by omega) (by omega)
  else if h26 : i < 1693 then exact checkTailShard_spec tail_shard_2_b26 i (by omega) (by omega)
  else if h27 : i < 1713 then exact checkTailShard_spec tail_shard_2_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_2_b28 i (by omega) (by omega)

end LegoMu.LB
