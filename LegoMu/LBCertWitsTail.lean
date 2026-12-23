/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertWitsTail_0
public import LegoMu.LBCertWitsTail_1
public import LegoMu.LBCertWitsTail_2
public import LegoMu.LBCertWitsTail_3

@[expose] public section

namespace LegoMu.LB

def wRot_t3t : LBTree ℕ := .node 7268 (.node 3634 wRot_t3t_0 wRot_t3t_1) (.node 3634 wRot_t3t_2 wRot_t3t_3)
def wRefl_t3t : LBTree ℕ := .node 7268 (.node 3634 wRefl_t3t_0 wRefl_t3t_1) (.node 3634 wRefl_t3t_2 wRefl_t3t_3)
def wCanon_t3t : LBTree ℕ := .node 7268 (.node 3634 wCanon_t3t_0 wCanon_t3t_1) (.node 3634 wCanon_t3t_2 wCanon_t3t_3)

end LegoMu.LB
