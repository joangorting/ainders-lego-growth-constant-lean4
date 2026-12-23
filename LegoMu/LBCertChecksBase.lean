/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.LBCertData
public import LegoMu.LBCertWitsMain
public import LegoMu.LBCertWitsTail

@[expose] public section

namespace LegoMu.LB

def checkEntryValid (W k : ℕ) (e : RawEntry) : Bool :=
  validRawShape W e.shape &&
  (e.shape.length == k) &&
  (List.range (numParts k)).all (fun pi => decide (0 < e.weight pi ∧ e.weight pi < 2 ^ 32))

def checkCanonRawEntry (k szT szPM : ℕ) (t : LBTree RawEntry) (pmTree : LBTree (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (e : RawEntry) (w : ℕ) : Bool :=
  let cid := w / 262144
  let g := (w / 32768) % 8
  let sx : ℤ := (((w / 512) % 64 : ℕ) : ℤ) - 32
  let sy : ℤ := (((w / 8) % 64 : ℕ) : ℤ) - 32
  let code := w % 8
  decide (cid < szPM ∧ code < 6) &&
  let r0 := (pmTree.getFast cid).1
  decide (r0 < szT) &&
  let e0 := t.getFast r0
  (List.range k).all (fun i => e.shape[permFn k code i]? == (e0.shape[i]?).map (fun b => (Brick2D.d4 g b).shift sx sy)) &&
  (List.range (numParts k)).all (fun p1 => e.weight (pushPartCode k code p1) == e0.weight p1)

end LegoMu.LB
