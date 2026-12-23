/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertChecksBase

@[expose] public section

namespace LegoMu.LB

set_option maxHeartbeats 16000000 in
theorem valid_t3t_2_b : t3t_2.allLeaves (checkEntryValid 10 3) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem rot_t3t_2_b : t3t_2.zipAll (checkGenEntry isomRot90 3 14536 t3t) wRot_t3t_2 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem refl_t3t_2_b : t3t_2.zipAll (checkGenEntry isomReflX 3 14536 t3t) wRefl_t3t_2 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem canonRaw_t3t_2_b : t3t_2.zipAll (checkCanonRawEntry 3 14536 1858 t3t partMap_t3t) wCanon_t3t_2 = true := by decide +kernel

end LegoMu.LB
