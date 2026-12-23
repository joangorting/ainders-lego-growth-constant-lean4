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
private theorem tail_shard_12_b0 : checkTailShard 6918 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b1 : checkTailShard 6938 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b2 : checkTailShard 6958 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b3 : checkTailShard 6978 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b4 : checkTailShard 6998 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b5 : checkTailShard 7018 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b6 : checkTailShard 7038 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b7 : checkTailShard 7058 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b8 : checkTailShard 7078 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b9 : checkTailShard 7098 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b10 : checkTailShard 7118 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b11 : checkTailShard 7138 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b12 : checkTailShard 7158 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b13 : checkTailShard 7178 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b14 : checkTailShard 7198 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b15 : checkTailShard 7218 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b16 : checkTailShard 7238 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b17 : checkTailShard 7258 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b18 : checkTailShard 7278 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b19 : checkTailShard 7298 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b20 : checkTailShard 7318 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b21 : checkTailShard 7338 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b22 : checkTailShard 7358 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b23 : checkTailShard 7378 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b24 : checkTailShard 7398 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b25 : checkTailShard 7418 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b26 : checkTailShard 7438 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b27 : checkTailShard 7458 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_12_b28 : checkTailShard 7478 16 = true := by
  decide +kernel

theorem tail_shard_12_spec (i : ℕ) (h1 : 6918 ≤ i) (h2 : i < 7494) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 6938 then exact checkTailShard_spec tail_shard_12_b0 i (by omega) (by omega)
  else if h1 : i < 6958 then exact checkTailShard_spec tail_shard_12_b1 i (by omega) (by omega)
  else if h2 : i < 6978 then exact checkTailShard_spec tail_shard_12_b2 i (by omega) (by omega)
  else if h3 : i < 6998 then exact checkTailShard_spec tail_shard_12_b3 i (by omega) (by omega)
  else if h4 : i < 7018 then exact checkTailShard_spec tail_shard_12_b4 i (by omega) (by omega)
  else if h5 : i < 7038 then exact checkTailShard_spec tail_shard_12_b5 i (by omega) (by omega)
  else if h6 : i < 7058 then exact checkTailShard_spec tail_shard_12_b6 i (by omega) (by omega)
  else if h7 : i < 7078 then exact checkTailShard_spec tail_shard_12_b7 i (by omega) (by omega)
  else if h8 : i < 7098 then exact checkTailShard_spec tail_shard_12_b8 i (by omega) (by omega)
  else if h9 : i < 7118 then exact checkTailShard_spec tail_shard_12_b9 i (by omega) (by omega)
  else if h10 : i < 7138 then exact checkTailShard_spec tail_shard_12_b10 i (by omega) (by omega)
  else if h11 : i < 7158 then exact checkTailShard_spec tail_shard_12_b11 i (by omega) (by omega)
  else if h12 : i < 7178 then exact checkTailShard_spec tail_shard_12_b12 i (by omega) (by omega)
  else if h13 : i < 7198 then exact checkTailShard_spec tail_shard_12_b13 i (by omega) (by omega)
  else if h14 : i < 7218 then exact checkTailShard_spec tail_shard_12_b14 i (by omega) (by omega)
  else if h15 : i < 7238 then exact checkTailShard_spec tail_shard_12_b15 i (by omega) (by omega)
  else if h16 : i < 7258 then exact checkTailShard_spec tail_shard_12_b16 i (by omega) (by omega)
  else if h17 : i < 7278 then exact checkTailShard_spec tail_shard_12_b17 i (by omega) (by omega)
  else if h18 : i < 7298 then exact checkTailShard_spec tail_shard_12_b18 i (by omega) (by omega)
  else if h19 : i < 7318 then exact checkTailShard_spec tail_shard_12_b19 i (by omega) (by omega)
  else if h20 : i < 7338 then exact checkTailShard_spec tail_shard_12_b20 i (by omega) (by omega)
  else if h21 : i < 7358 then exact checkTailShard_spec tail_shard_12_b21 i (by omega) (by omega)
  else if h22 : i < 7378 then exact checkTailShard_spec tail_shard_12_b22 i (by omega) (by omega)
  else if h23 : i < 7398 then exact checkTailShard_spec tail_shard_12_b23 i (by omega) (by omega)
  else if h24 : i < 7418 then exact checkTailShard_spec tail_shard_12_b24 i (by omega) (by omega)
  else if h25 : i < 7438 then exact checkTailShard_spec tail_shard_12_b25 i (by omega) (by omega)
  else if h26 : i < 7458 then exact checkTailShard_spec tail_shard_12_b26 i (by omega) (by omega)
  else if h27 : i < 7478 then exact checkTailShard_spec tail_shard_12_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_12_b28 i (by omega) (by omega)

end LegoMu.LB
