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
private theorem tail_shard_4_b0 : checkTailShard 2306 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b1 : checkTailShard 2326 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b2 : checkTailShard 2346 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b3 : checkTailShard 2366 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b4 : checkTailShard 2386 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b5 : checkTailShard 2406 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b6 : checkTailShard 2426 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b7 : checkTailShard 2446 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b8 : checkTailShard 2466 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b9 : checkTailShard 2486 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b10 : checkTailShard 2506 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b11 : checkTailShard 2526 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b12 : checkTailShard 2546 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b13 : checkTailShard 2566 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b14 : checkTailShard 2586 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b15 : checkTailShard 2606 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b16 : checkTailShard 2626 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b17 : checkTailShard 2646 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b18 : checkTailShard 2666 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b19 : checkTailShard 2686 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b20 : checkTailShard 2706 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b21 : checkTailShard 2726 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b22 : checkTailShard 2746 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b23 : checkTailShard 2766 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b24 : checkTailShard 2786 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b25 : checkTailShard 2806 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b26 : checkTailShard 2826 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b27 : checkTailShard 2846 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_4_b28 : checkTailShard 2866 16 = true := by
  decide +kernel

theorem tail_shard_4_spec (i : ℕ) (h1 : 2306 ≤ i) (h2 : i < 2882) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 2326 then exact checkTailShard_spec tail_shard_4_b0 i (by omega) (by omega)
  else if h1 : i < 2346 then exact checkTailShard_spec tail_shard_4_b1 i (by omega) (by omega)
  else if h2 : i < 2366 then exact checkTailShard_spec tail_shard_4_b2 i (by omega) (by omega)
  else if h3 : i < 2386 then exact checkTailShard_spec tail_shard_4_b3 i (by omega) (by omega)
  else if h4 : i < 2406 then exact checkTailShard_spec tail_shard_4_b4 i (by omega) (by omega)
  else if h5 : i < 2426 then exact checkTailShard_spec tail_shard_4_b5 i (by omega) (by omega)
  else if h6 : i < 2446 then exact checkTailShard_spec tail_shard_4_b6 i (by omega) (by omega)
  else if h7 : i < 2466 then exact checkTailShard_spec tail_shard_4_b7 i (by omega) (by omega)
  else if h8 : i < 2486 then exact checkTailShard_spec tail_shard_4_b8 i (by omega) (by omega)
  else if h9 : i < 2506 then exact checkTailShard_spec tail_shard_4_b9 i (by omega) (by omega)
  else if h10 : i < 2526 then exact checkTailShard_spec tail_shard_4_b10 i (by omega) (by omega)
  else if h11 : i < 2546 then exact checkTailShard_spec tail_shard_4_b11 i (by omega) (by omega)
  else if h12 : i < 2566 then exact checkTailShard_spec tail_shard_4_b12 i (by omega) (by omega)
  else if h13 : i < 2586 then exact checkTailShard_spec tail_shard_4_b13 i (by omega) (by omega)
  else if h14 : i < 2606 then exact checkTailShard_spec tail_shard_4_b14 i (by omega) (by omega)
  else if h15 : i < 2626 then exact checkTailShard_spec tail_shard_4_b15 i (by omega) (by omega)
  else if h16 : i < 2646 then exact checkTailShard_spec tail_shard_4_b16 i (by omega) (by omega)
  else if h17 : i < 2666 then exact checkTailShard_spec tail_shard_4_b17 i (by omega) (by omega)
  else if h18 : i < 2686 then exact checkTailShard_spec tail_shard_4_b18 i (by omega) (by omega)
  else if h19 : i < 2706 then exact checkTailShard_spec tail_shard_4_b19 i (by omega) (by omega)
  else if h20 : i < 2726 then exact checkTailShard_spec tail_shard_4_b20 i (by omega) (by omega)
  else if h21 : i < 2746 then exact checkTailShard_spec tail_shard_4_b21 i (by omega) (by omega)
  else if h22 : i < 2766 then exact checkTailShard_spec tail_shard_4_b22 i (by omega) (by omega)
  else if h23 : i < 2786 then exact checkTailShard_spec tail_shard_4_b23 i (by omega) (by omega)
  else if h24 : i < 2806 then exact checkTailShard_spec tail_shard_4_b24 i (by omega) (by omega)
  else if h25 : i < 2826 then exact checkTailShard_spec tail_shard_4_b25 i (by omega) (by omega)
  else if h26 : i < 2846 then exact checkTailShard_spec tail_shard_4_b26 i (by omega) (by omega)
  else if h27 : i < 2866 then exact checkTailShard_spec tail_shard_4_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_4_b28 i (by omega) (by omega)

end LegoMu.LB
