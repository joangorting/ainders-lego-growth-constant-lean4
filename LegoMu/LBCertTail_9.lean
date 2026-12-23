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
private theorem tail_shard_9_b0 : checkTailShard 5188 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b1 : checkTailShard 5208 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b2 : checkTailShard 5228 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b3 : checkTailShard 5248 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b4 : checkTailShard 5268 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b5 : checkTailShard 5288 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b6 : checkTailShard 5308 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b7 : checkTailShard 5328 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b8 : checkTailShard 5348 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b9 : checkTailShard 5368 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b10 : checkTailShard 5388 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b11 : checkTailShard 5408 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b12 : checkTailShard 5428 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b13 : checkTailShard 5448 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b14 : checkTailShard 5468 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b15 : checkTailShard 5488 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b16 : checkTailShard 5508 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b17 : checkTailShard 5528 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b18 : checkTailShard 5548 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b19 : checkTailShard 5568 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b20 : checkTailShard 5588 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b21 : checkTailShard 5608 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b22 : checkTailShard 5628 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b23 : checkTailShard 5648 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b24 : checkTailShard 5668 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b25 : checkTailShard 5688 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b26 : checkTailShard 5708 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b27 : checkTailShard 5728 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_9_b28 : checkTailShard 5748 17 = true := by
  decide +kernel

theorem tail_shard_9_spec (i : ℕ) (h1 : 5188 ≤ i) (h2 : i < 5765) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 5208 then exact checkTailShard_spec tail_shard_9_b0 i (by omega) (by omega)
  else if h1 : i < 5228 then exact checkTailShard_spec tail_shard_9_b1 i (by omega) (by omega)
  else if h2 : i < 5248 then exact checkTailShard_spec tail_shard_9_b2 i (by omega) (by omega)
  else if h3 : i < 5268 then exact checkTailShard_spec tail_shard_9_b3 i (by omega) (by omega)
  else if h4 : i < 5288 then exact checkTailShard_spec tail_shard_9_b4 i (by omega) (by omega)
  else if h5 : i < 5308 then exact checkTailShard_spec tail_shard_9_b5 i (by omega) (by omega)
  else if h6 : i < 5328 then exact checkTailShard_spec tail_shard_9_b6 i (by omega) (by omega)
  else if h7 : i < 5348 then exact checkTailShard_spec tail_shard_9_b7 i (by omega) (by omega)
  else if h8 : i < 5368 then exact checkTailShard_spec tail_shard_9_b8 i (by omega) (by omega)
  else if h9 : i < 5388 then exact checkTailShard_spec tail_shard_9_b9 i (by omega) (by omega)
  else if h10 : i < 5408 then exact checkTailShard_spec tail_shard_9_b10 i (by omega) (by omega)
  else if h11 : i < 5428 then exact checkTailShard_spec tail_shard_9_b11 i (by omega) (by omega)
  else if h12 : i < 5448 then exact checkTailShard_spec tail_shard_9_b12 i (by omega) (by omega)
  else if h13 : i < 5468 then exact checkTailShard_spec tail_shard_9_b13 i (by omega) (by omega)
  else if h14 : i < 5488 then exact checkTailShard_spec tail_shard_9_b14 i (by omega) (by omega)
  else if h15 : i < 5508 then exact checkTailShard_spec tail_shard_9_b15 i (by omega) (by omega)
  else if h16 : i < 5528 then exact checkTailShard_spec tail_shard_9_b16 i (by omega) (by omega)
  else if h17 : i < 5548 then exact checkTailShard_spec tail_shard_9_b17 i (by omega) (by omega)
  else if h18 : i < 5568 then exact checkTailShard_spec tail_shard_9_b18 i (by omega) (by omega)
  else if h19 : i < 5588 then exact checkTailShard_spec tail_shard_9_b19 i (by omega) (by omega)
  else if h20 : i < 5608 then exact checkTailShard_spec tail_shard_9_b20 i (by omega) (by omega)
  else if h21 : i < 5628 then exact checkTailShard_spec tail_shard_9_b21 i (by omega) (by omega)
  else if h22 : i < 5648 then exact checkTailShard_spec tail_shard_9_b22 i (by omega) (by omega)
  else if h23 : i < 5668 then exact checkTailShard_spec tail_shard_9_b23 i (by omega) (by omega)
  else if h24 : i < 5688 then exact checkTailShard_spec tail_shard_9_b24 i (by omega) (by omega)
  else if h25 : i < 5708 then exact checkTailShard_spec tail_shard_9_b25 i (by omega) (by omega)
  else if h26 : i < 5728 then exact checkTailShard_spec tail_shard_9_b26 i (by omega) (by omega)
  else if h27 : i < 5748 then exact checkTailShard_spec tail_shard_9_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_9_b28 i (by omega) (by omega)

end LegoMu.LB
