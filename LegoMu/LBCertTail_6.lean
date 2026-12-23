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
private theorem tail_shard_6_b0 : checkTailShard 3459 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b1 : checkTailShard 3479 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b2 : checkTailShard 3499 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b3 : checkTailShard 3519 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b4 : checkTailShard 3539 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b5 : checkTailShard 3559 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b6 : checkTailShard 3579 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b7 : checkTailShard 3599 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b8 : checkTailShard 3619 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b9 : checkTailShard 3639 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b10 : checkTailShard 3659 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b11 : checkTailShard 3679 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b12 : checkTailShard 3699 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b13 : checkTailShard 3719 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b14 : checkTailShard 3739 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b15 : checkTailShard 3759 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b16 : checkTailShard 3779 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b17 : checkTailShard 3799 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b18 : checkTailShard 3819 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b19 : checkTailShard 3839 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b20 : checkTailShard 3859 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b21 : checkTailShard 3879 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b22 : checkTailShard 3899 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b23 : checkTailShard 3919 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b24 : checkTailShard 3939 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b25 : checkTailShard 3959 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b26 : checkTailShard 3979 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b27 : checkTailShard 3999 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_6_b28 : checkTailShard 4019 16 = true := by
  decide +kernel

theorem tail_shard_6_spec (i : ℕ) (h1 : 3459 ≤ i) (h2 : i < 4035) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 3479 then exact checkTailShard_spec tail_shard_6_b0 i (by omega) (by omega)
  else if h1 : i < 3499 then exact checkTailShard_spec tail_shard_6_b1 i (by omega) (by omega)
  else if h2 : i < 3519 then exact checkTailShard_spec tail_shard_6_b2 i (by omega) (by omega)
  else if h3 : i < 3539 then exact checkTailShard_spec tail_shard_6_b3 i (by omega) (by omega)
  else if h4 : i < 3559 then exact checkTailShard_spec tail_shard_6_b4 i (by omega) (by omega)
  else if h5 : i < 3579 then exact checkTailShard_spec tail_shard_6_b5 i (by omega) (by omega)
  else if h6 : i < 3599 then exact checkTailShard_spec tail_shard_6_b6 i (by omega) (by omega)
  else if h7 : i < 3619 then exact checkTailShard_spec tail_shard_6_b7 i (by omega) (by omega)
  else if h8 : i < 3639 then exact checkTailShard_spec tail_shard_6_b8 i (by omega) (by omega)
  else if h9 : i < 3659 then exact checkTailShard_spec tail_shard_6_b9 i (by omega) (by omega)
  else if h10 : i < 3679 then exact checkTailShard_spec tail_shard_6_b10 i (by omega) (by omega)
  else if h11 : i < 3699 then exact checkTailShard_spec tail_shard_6_b11 i (by omega) (by omega)
  else if h12 : i < 3719 then exact checkTailShard_spec tail_shard_6_b12 i (by omega) (by omega)
  else if h13 : i < 3739 then exact checkTailShard_spec tail_shard_6_b13 i (by omega) (by omega)
  else if h14 : i < 3759 then exact checkTailShard_spec tail_shard_6_b14 i (by omega) (by omega)
  else if h15 : i < 3779 then exact checkTailShard_spec tail_shard_6_b15 i (by omega) (by omega)
  else if h16 : i < 3799 then exact checkTailShard_spec tail_shard_6_b16 i (by omega) (by omega)
  else if h17 : i < 3819 then exact checkTailShard_spec tail_shard_6_b17 i (by omega) (by omega)
  else if h18 : i < 3839 then exact checkTailShard_spec tail_shard_6_b18 i (by omega) (by omega)
  else if h19 : i < 3859 then exact checkTailShard_spec tail_shard_6_b19 i (by omega) (by omega)
  else if h20 : i < 3879 then exact checkTailShard_spec tail_shard_6_b20 i (by omega) (by omega)
  else if h21 : i < 3899 then exact checkTailShard_spec tail_shard_6_b21 i (by omega) (by omega)
  else if h22 : i < 3919 then exact checkTailShard_spec tail_shard_6_b22 i (by omega) (by omega)
  else if h23 : i < 3939 then exact checkTailShard_spec tail_shard_6_b23 i (by omega) (by omega)
  else if h24 : i < 3959 then exact checkTailShard_spec tail_shard_6_b24 i (by omega) (by omega)
  else if h25 : i < 3979 then exact checkTailShard_spec tail_shard_6_b25 i (by omega) (by omega)
  else if h26 : i < 3999 then exact checkTailShard_spec tail_shard_6_b26 i (by omega) (by omega)
  else if h27 : i < 4019 then exact checkTailShard_spec tail_shard_6_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_6_b28 i (by omega) (by omega)

end LegoMu.LB
