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
private theorem tail_shard_3_b0 : checkTailShard 1729 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b1 : checkTailShard 1749 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b2 : checkTailShard 1769 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b3 : checkTailShard 1789 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b4 : checkTailShard 1809 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b5 : checkTailShard 1829 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b6 : checkTailShard 1849 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b7 : checkTailShard 1869 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b8 : checkTailShard 1889 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b9 : checkTailShard 1909 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b10 : checkTailShard 1929 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b11 : checkTailShard 1949 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b12 : checkTailShard 1969 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b13 : checkTailShard 1989 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b14 : checkTailShard 2009 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b15 : checkTailShard 2029 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b16 : checkTailShard 2049 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b17 : checkTailShard 2069 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b18 : checkTailShard 2089 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b19 : checkTailShard 2109 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b20 : checkTailShard 2129 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b21 : checkTailShard 2149 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b22 : checkTailShard 2169 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b23 : checkTailShard 2189 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b24 : checkTailShard 2209 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b25 : checkTailShard 2229 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b26 : checkTailShard 2249 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b27 : checkTailShard 2269 20 = true := by
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem tail_shard_3_b28 : checkTailShard 2289 17 = true := by
  decide +kernel

theorem tail_shard_3_spec (i : ℕ) (h1 : 1729 ≤ i) (h2 : i < 2306) :
    checkTailRow
      (buildBucketTablesFast 1 512 21 9 1 t1)
      (buildBucketTablesFast 2 1024 23 11 10 t2)
      (buildBucketTablesFast 3 512 21 9 3 t3c)
      (tailRowsTree.getFast i) = true := by
  if h0 : i < 1749 then exact checkTailShard_spec tail_shard_3_b0 i (by omega) (by omega)
  else if h1 : i < 1769 then exact checkTailShard_spec tail_shard_3_b1 i (by omega) (by omega)
  else if h2 : i < 1789 then exact checkTailShard_spec tail_shard_3_b2 i (by omega) (by omega)
  else if h3 : i < 1809 then exact checkTailShard_spec tail_shard_3_b3 i (by omega) (by omega)
  else if h4 : i < 1829 then exact checkTailShard_spec tail_shard_3_b4 i (by omega) (by omega)
  else if h5 : i < 1849 then exact checkTailShard_spec tail_shard_3_b5 i (by omega) (by omega)
  else if h6 : i < 1869 then exact checkTailShard_spec tail_shard_3_b6 i (by omega) (by omega)
  else if h7 : i < 1889 then exact checkTailShard_spec tail_shard_3_b7 i (by omega) (by omega)
  else if h8 : i < 1909 then exact checkTailShard_spec tail_shard_3_b8 i (by omega) (by omega)
  else if h9 : i < 1929 then exact checkTailShard_spec tail_shard_3_b9 i (by omega) (by omega)
  else if h10 : i < 1949 then exact checkTailShard_spec tail_shard_3_b10 i (by omega) (by omega)
  else if h11 : i < 1969 then exact checkTailShard_spec tail_shard_3_b11 i (by omega) (by omega)
  else if h12 : i < 1989 then exact checkTailShard_spec tail_shard_3_b12 i (by omega) (by omega)
  else if h13 : i < 2009 then exact checkTailShard_spec tail_shard_3_b13 i (by omega) (by omega)
  else if h14 : i < 2029 then exact checkTailShard_spec tail_shard_3_b14 i (by omega) (by omega)
  else if h15 : i < 2049 then exact checkTailShard_spec tail_shard_3_b15 i (by omega) (by omega)
  else if h16 : i < 2069 then exact checkTailShard_spec tail_shard_3_b16 i (by omega) (by omega)
  else if h17 : i < 2089 then exact checkTailShard_spec tail_shard_3_b17 i (by omega) (by omega)
  else if h18 : i < 2109 then exact checkTailShard_spec tail_shard_3_b18 i (by omega) (by omega)
  else if h19 : i < 2129 then exact checkTailShard_spec tail_shard_3_b19 i (by omega) (by omega)
  else if h20 : i < 2149 then exact checkTailShard_spec tail_shard_3_b20 i (by omega) (by omega)
  else if h21 : i < 2169 then exact checkTailShard_spec tail_shard_3_b21 i (by omega) (by omega)
  else if h22 : i < 2189 then exact checkTailShard_spec tail_shard_3_b22 i (by omega) (by omega)
  else if h23 : i < 2209 then exact checkTailShard_spec tail_shard_3_b23 i (by omega) (by omega)
  else if h24 : i < 2229 then exact checkTailShard_spec tail_shard_3_b24 i (by omega) (by omega)
  else if h25 : i < 2249 then exact checkTailShard_spec tail_shard_3_b25 i (by omega) (by omega)
  else if h26 : i < 2269 then exact checkTailShard_spec tail_shard_3_b26 i (by omega) (by omega)
  else if h27 : i < 2289 then exact checkTailShard_spec tail_shard_3_b27 i (by omega) (by omega)
  else exact checkTailShard_spec tail_shard_3_b28 i (by omega) (by omega)

end LegoMu.LB
