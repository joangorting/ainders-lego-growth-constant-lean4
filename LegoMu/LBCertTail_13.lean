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
private theorem tail_shard_13_b0 : checkTailShard 7494 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b1 : checkTailShard 7514 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b2 : checkTailShard 7534 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b3 : checkTailShard 7554 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b4 : checkTailShard 7574 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b5 : checkTailShard 7594 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b6 : checkTailShard 7614 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b7 : checkTailShard 7634 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b8 : checkTailShard 7654 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b9 : checkTailShard 7674 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b10 : checkTailShard 7694 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b11 : checkTailShard 7714 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b12 : checkTailShard 7734 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b13 : checkTailShard 7754 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b14 : checkTailShard 7774 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b15 : checkTailShard 7794 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b16 : checkTailShard 7814 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b17 : checkTailShard 7834 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b18 : checkTailShard 7854 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b19 : checkTailShard 7874 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b20 : checkTailShard 7894 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b21 : checkTailShard 7914 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b22 : checkTailShard 7934 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b23 : checkTailShard 7954 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b24 : checkTailShard 7974 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b25 : checkTailShard 7994 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b26 : checkTailShard 8014 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b27 : checkTailShard 8034 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_13_b28 : checkTailShard 8054 17 = true := by
  decide +kernel

theorem tail_shard_13_spec (i : ℕ) (h1 : 7494 ≤ i) (h2 : i < 8071) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 7514 then exact checkTailShard_spec tail_shard_13_b0 i (by omega) (by omega)
  else if h1 : i < 7534 then exact checkTailShard_spec tail_shard_13_b1 i (by omega) (by omega)
  else if h2 : i < 7554 then exact checkTailShard_spec tail_shard_13_b2 i (by omega) (by omega)
  else if h3 : i < 7574 then exact checkTailShard_spec tail_shard_13_b3 i (by omega) (by omega)
  else if h4 : i < 7594 then exact checkTailShard_spec tail_shard_13_b4 i (by omega) (by omega)
  else if h5 : i < 7614 then exact checkTailShard_spec tail_shard_13_b5 i (by omega) (by omega)
  else if h6 : i < 7634 then exact checkTailShard_spec tail_shard_13_b6 i (by omega) (by omega)
  else if h7 : i < 7654 then exact checkTailShard_spec tail_shard_13_b7 i (by omega) (by omega)
  else if h8 : i < 7674 then exact checkTailShard_spec tail_shard_13_b8 i (by omega) (by omega)
  else if h9 : i < 7694 then exact checkTailShard_spec tail_shard_13_b9 i (by omega) (by omega)
  else if h10 : i < 7714 then exact checkTailShard_spec tail_shard_13_b10 i (by omega) (by omega)
  else if h11 : i < 7734 then exact checkTailShard_spec tail_shard_13_b11 i (by omega) (by omega)
  else if h12 : i < 7754 then exact checkTailShard_spec tail_shard_13_b12 i (by omega) (by omega)
  else if h13 : i < 7774 then exact checkTailShard_spec tail_shard_13_b13 i (by omega) (by omega)
  else if h14 : i < 7794 then exact checkTailShard_spec tail_shard_13_b14 i (by omega) (by omega)
  else if h15 : i < 7814 then exact checkTailShard_spec tail_shard_13_b15 i (by omega) (by omega)
  else if h16 : i < 7834 then exact checkTailShard_spec tail_shard_13_b16 i (by omega) (by omega)
  else if h17 : i < 7854 then exact checkTailShard_spec tail_shard_13_b17 i (by omega) (by omega)
  else if h18 : i < 7874 then exact checkTailShard_spec tail_shard_13_b18 i (by omega) (by omega)
  else if h19 : i < 7894 then exact checkTailShard_spec tail_shard_13_b19 i (by omega) (by omega)
  else if h20 : i < 7914 then exact checkTailShard_spec tail_shard_13_b20 i (by omega) (by omega)
  else if h21 : i < 7934 then exact checkTailShard_spec tail_shard_13_b21 i (by omega) (by omega)
  else if h22 : i < 7954 then exact checkTailShard_spec tail_shard_13_b22 i (by omega) (by omega)
  else if h23 : i < 7974 then exact checkTailShard_spec tail_shard_13_b23 i (by omega) (by omega)
  else if h24 : i < 7994 then exact checkTailShard_spec tail_shard_13_b24 i (by omega) (by omega)
  else if h25 : i < 8014 then exact checkTailShard_spec tail_shard_13_b25 i (by omega) (by omega)
  else if h26 : i < 8034 then exact checkTailShard_spec tail_shard_13_b26 i (by omega) (by omega)
  else if h27 : i < 8054 then exact checkTailShard_spec tail_shard_13_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_13_b28 i (by omega) (by omega)

end LegoMu.LB
