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
private theorem tail_shard_1_b0 : checkTailShard 576 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b1 : checkTailShard 596 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b2 : checkTailShard 616 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b3 : checkTailShard 636 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b4 : checkTailShard 656 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b5 : checkTailShard 676 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b6 : checkTailShard 696 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b7 : checkTailShard 716 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b8 : checkTailShard 736 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b9 : checkTailShard 756 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b10 : checkTailShard 776 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b11 : checkTailShard 796 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b12 : checkTailShard 816 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b13 : checkTailShard 836 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b14 : checkTailShard 856 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b15 : checkTailShard 876 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b16 : checkTailShard 896 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b17 : checkTailShard 916 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b18 : checkTailShard 936 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b19 : checkTailShard 956 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b20 : checkTailShard 976 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b21 : checkTailShard 996 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b22 : checkTailShard 1016 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b23 : checkTailShard 1036 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b24 : checkTailShard 1056 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b25 : checkTailShard 1076 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b26 : checkTailShard 1096 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b27 : checkTailShard 1116 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_1_b28 : checkTailShard 1136 17 = true := by
  decide +kernel

theorem tail_shard_1_spec (i : ℕ) (h1 : 576 ≤ i) (h2 : i < 1153) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 596 then exact checkTailShard_spec tail_shard_1_b0 i (by omega) (by omega)
  else if h1 : i < 616 then exact checkTailShard_spec tail_shard_1_b1 i (by omega) (by omega)
  else if h2 : i < 636 then exact checkTailShard_spec tail_shard_1_b2 i (by omega) (by omega)
  else if h3 : i < 656 then exact checkTailShard_spec tail_shard_1_b3 i (by omega) (by omega)
  else if h4 : i < 676 then exact checkTailShard_spec tail_shard_1_b4 i (by omega) (by omega)
  else if h5 : i < 696 then exact checkTailShard_spec tail_shard_1_b5 i (by omega) (by omega)
  else if h6 : i < 716 then exact checkTailShard_spec tail_shard_1_b6 i (by omega) (by omega)
  else if h7 : i < 736 then exact checkTailShard_spec tail_shard_1_b7 i (by omega) (by omega)
  else if h8 : i < 756 then exact checkTailShard_spec tail_shard_1_b8 i (by omega) (by omega)
  else if h9 : i < 776 then exact checkTailShard_spec tail_shard_1_b9 i (by omega) (by omega)
  else if h10 : i < 796 then exact checkTailShard_spec tail_shard_1_b10 i (by omega) (by omega)
  else if h11 : i < 816 then exact checkTailShard_spec tail_shard_1_b11 i (by omega) (by omega)
  else if h12 : i < 836 then exact checkTailShard_spec tail_shard_1_b12 i (by omega) (by omega)
  else if h13 : i < 856 then exact checkTailShard_spec tail_shard_1_b13 i (by omega) (by omega)
  else if h14 : i < 876 then exact checkTailShard_spec tail_shard_1_b14 i (by omega) (by omega)
  else if h15 : i < 896 then exact checkTailShard_spec tail_shard_1_b15 i (by omega) (by omega)
  else if h16 : i < 916 then exact checkTailShard_spec tail_shard_1_b16 i (by omega) (by omega)
  else if h17 : i < 936 then exact checkTailShard_spec tail_shard_1_b17 i (by omega) (by omega)
  else if h18 : i < 956 then exact checkTailShard_spec tail_shard_1_b18 i (by omega) (by omega)
  else if h19 : i < 976 then exact checkTailShard_spec tail_shard_1_b19 i (by omega) (by omega)
  else if h20 : i < 996 then exact checkTailShard_spec tail_shard_1_b20 i (by omega) (by omega)
  else if h21 : i < 1016 then exact checkTailShard_spec tail_shard_1_b21 i (by omega) (by omega)
  else if h22 : i < 1036 then exact checkTailShard_spec tail_shard_1_b22 i (by omega) (by omega)
  else if h23 : i < 1056 then exact checkTailShard_spec tail_shard_1_b23 i (by omega) (by omega)
  else if h24 : i < 1076 then exact checkTailShard_spec tail_shard_1_b24 i (by omega) (by omega)
  else if h25 : i < 1096 then exact checkTailShard_spec tail_shard_1_b25 i (by omega) (by omega)
  else if h26 : i < 1116 then exact checkTailShard_spec tail_shard_1_b26 i (by omega) (by omega)
  else if h27 : i < 1136 then exact checkTailShard_spec tail_shard_1_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_1_b28 i (by omega) (by omega)

end LegoMu.LB
