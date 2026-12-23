/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertDataMain
public import LegoMu.LBCertDataTail_0
public import LegoMu.LBCertDataTail_1
public import LegoMu.LBCertDataTail_2
public import LegoMu.LBCertDataTail_3

@[expose] public section

namespace LegoMu.LB

def t3t : LBTree RawEntry :=
  .node 7268 (.node 3634 t3t_0 t3t_1) (.node 3634 t3t_2 t3t_3)

def bktTree (b : ℕ) : LBTree RawEntry :=
  match b with
  | 0 => t1
  | 1 => t2
  | 2 => t3c
  | _ => t3t

end LegoMu.LB
