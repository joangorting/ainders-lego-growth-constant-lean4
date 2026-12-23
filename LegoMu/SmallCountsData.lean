/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.Defs

@[expose] public section

namespace LegoMu.SmallCounts

/-- The 14 canonical `D₄ × ℤ₂`-orbit representatives of translation-normalized 2-brick buildings. -/
def canon2Shapes : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 0, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -1, 1, true⟩]
]

/-- The 453 canonical `D₄ × ℤ₂`-orbit representatives of translation-normalized 3-brick buildings. -/
def canon3_0_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨-3, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨-2, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨-1, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨-1, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨-1, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨0, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨0, 0, 1, true⟩]
]

def canon3_0_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨0, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨1, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, false⟩, ⟨1, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨-3, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨-2, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨-1, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨-1, 0, 1, true⟩]
]

def canon3_0_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨-1, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨-1, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨0, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨0, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨0, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨0, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨1, -1, 1, true⟩]
]

def canon3_0_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨1, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨1, 1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 2, 0, true⟩, ⟨1, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, false⟩, ⟨-1, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, false⟩, ⟨0, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, false⟩, ⟨1, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, true⟩, ⟨-1, 0, 1, true⟩]
]

def canon3_0 : List (List Brick) := canon3_0_0 ++ canon3_0_1 ++ canon3_0_2 ++ canon3_0_3

def canon3_1_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, true⟩, ⟨-1, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, true⟩, ⟨0, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, true⟩, ⟨0, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, true⟩, ⟨1, 0, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 3, 0, true⟩, ⟨1, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 4, 0, false⟩, ⟨-1, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 4, 0, false⟩, ⟨0, 1, 1, true⟩]
]

def canon3_1_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, 4, 0, false⟩, ⟨1, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 4, 0, true⟩, ⟨-1, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 4, 0, true⟩, ⟨0, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 4, 0, true⟩, ⟨1, 1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -6, 0, true⟩, ⟨0, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -6, 0, true⟩, ⟨1, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -5, 0, true⟩, ⟨0, -3, 1, true⟩]
]

def canon3_1_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨1, -5, 0, true⟩, ⟨0, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -5, 0, true⟩, ⟨1, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -5, 0, true⟩, ⟨1, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, false⟩, ⟨0, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, false⟩, ⟨1, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨-2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨-1, -1, 1, false⟩]
]

def canon3_1_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨0, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨0, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨0, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨0, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨1, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨1, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -4, 0, true⟩, ⟨1, -1, 1, true⟩]
]

def canon3_1 : List (List Brick) := canon3_1_0 ++ canon3_1_1 ++ canon3_1_2 ++ canon3_1_3

def canon3_2_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨1, -3, 0, false⟩, ⟨0, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -3, 0, false⟩, ⟨0, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -3, 0, false⟩, ⟨1, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -3, 0, false⟩, ⟨1, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨-2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨-1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨0, -3, 1, true⟩]
]

def canon3_2_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨0, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨0, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨0, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨1, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨1, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 0, false⟩, ⟨1, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -4, 0, false⟩, ⟨1, -3, 1, true⟩]
]

def canon3_2_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨2, -4, 0, false⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -3, 0, false⟩, ⟨1, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -3, 0, false⟩, ⟨1, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -3, 0, false⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -2, 0, false⟩, ⟨-1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -2, 0, false⟩, ⟨0, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -2, 0, false⟩, ⟨1, -3, 1, true⟩]
]

def canon3_2_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨2, -2, 0, false⟩, ⟨1, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -2, 0, false⟩, ⟨1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -2, 0, false⟩, ⟨1, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -2, 0, false⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨2, -2, 0, false⟩, ⟨2, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -6, 0, true⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -6, 0, true⟩, ⟨3, -3, 1, true⟩]
]

def canon3_2 : List (List Brick) := canon3_2_0 ++ canon3_2_1 ++ canon3_2_2 ++ canon3_2_3

def canon3_3_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨3, -5, 0, true⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -5, 0, true⟩, ⟨2, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -5, 0, true⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -5, 0, true⟩, ⟨3, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, false⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨0, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨1, -1, 1, false⟩]
]

def canon3_3_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨2, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨2, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨3, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨3, -1, 1, false⟩]
]

def canon3_3_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨3, -4, 0, true⟩, ⟨3, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -3, 0, false⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -3, 0, false⟩, ⟨2, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -2, 0, false⟩, ⟨0, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -2, 0, false⟩, ⟨1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -2, 0, false⟩, ⟨2, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨3, -2, 0, false⟩, ⟨2, -2, 1, true⟩]
]

def canon3_3_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨3, -2, 0, false⟩, ⟨2, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -6, 0, true⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -5, 0, true⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -5, 0, true⟩, ⟨3, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -4, 0, false⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -4, 0, true⟩, ⟨1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -4, 0, true⟩, ⟨2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -4, 0, true⟩, ⟨3, -1, 1, false⟩]
]

def canon3_3 : List (List Brick) := canon3_3_0 ++ canon3_3_1 ++ canon3_3_2 ++ canon3_3_3

def canon3_4_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨4, -3, 0, false⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -2, 0, false⟩, ⟨1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -2, 0, false⟩, ⟨2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -2, 0, false⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -2, 0, false⟩, ⟨3, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -1, 0, false⟩, ⟨1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -1, 0, false⟩, ⟨1, 0, 1, false⟩]
]

def canon3_4_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨4, -1, 0, false⟩, ⟨2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -1, 0, false⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, -1, 0, false⟩, ⟨3, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, 0, 0, false⟩, ⟨1, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, 0, 0, false⟩, ⟨1, 0, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, 0, 0, false⟩, ⟨2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨4, 0, 0, false⟩, ⟨2, 0, 1, false⟩]
]

def canon3_4_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨4, 0, 0, false⟩, ⟨3, -3, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, 0, 0, false⟩, ⟨3, -2, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨4, 0, 0, false⟩, ⟨3, -1, 1, true⟩],
  [⟨0, 0, 0, false⟩, ⟨5, -2, 0, false⟩, ⟨2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨5, -1, 0, false⟩, ⟨2, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨5, -1, 0, false⟩, ⟨2, 0, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨5, 0, 0, false⟩, ⟨2, -1, 1, false⟩]
]

def canon3_4_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨5, 0, 0, false⟩, ⟨2, 0, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨6, -2, 0, false⟩, ⟨3, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨6, -1, 0, false⟩, ⟨3, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨6, 0, 0, false⟩, ⟨3, -1, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨6, 0, 0, false⟩, ⟨3, 0, 1, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-6, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-6, -1, 2, false⟩]
]

def canon3_4 : List (List Brick) := canon3_4_0 ++ canon3_4_1 ++ canon3_4_2 ++ canon3_4_3

def canon3_5_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-6, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-5, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-5, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-5, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-4, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-4, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-4, -2, 2, false⟩]
]

def canon3_5_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-4, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-4, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-4, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-4, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-4, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-3, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-3, -3, 2, true⟩]
]

def canon3_5_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-3, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-3, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-3, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-3, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-3, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-3, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-2, -4, 2, true⟩]
]

def canon3_5_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-2, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-2, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-2, 0, 2, true⟩]
]

def canon3_5 : List (List Brick) := canon3_5_0 ++ canon3_5_1 ++ canon3_5_2 ++ canon3_5_3

def canon3_6_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-1, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-1, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-1, 0, 2, false⟩]
]

def canon3_6_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨-1, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨0, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨0, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨0, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨0, -1, 2, true⟩]
]

def canon3_6_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, -1, 1, false⟩, ⟨0, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-6, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-5, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-5, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-4, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-4, -2, 2, true⟩]
]

def canon3_6_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-4, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-4, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-4, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-3, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-3, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-3, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-3, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-3, 0, 2, false⟩]
]

def canon3_6 : List (List Brick) := canon3_6_0 ++ canon3_6_1 ++ canon3_6_2 ++ canon3_6_3

def canon3_7_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-2, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-1, -2, 2, true⟩]
]

def canon3_7_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨-1, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨0, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨0, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-3, 0, 1, false⟩, ⟨0, 0, 2, false⟩]
]

def canon3_7_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-4, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-4, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-4, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-3, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-3, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-3, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-3, -2, 2, true⟩]
]

def canon3_7_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-3, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-3, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-3, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-3, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-2, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-2, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-2, -2, 2, false⟩]
]

def canon3_7 : List (List Brick) := canon3_7_0 ++ canon3_7_1 ++ canon3_7_2 ++ canon3_7_3

def canon3_8_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-2, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-1, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-1, -3, 2, true⟩]
]

def canon3_8_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-1, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-1, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨-1, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨0, -4, 2, true⟩]
]

def canon3_8_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨0, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨0, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨0, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨0, 0, 2, true⟩]
]

def canon3_8_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨1, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, -1, 1, false⟩, ⟨1, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-4, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-3, -3, 2, true⟩]
]

def canon3_8 : List (List Brick) := canon3_8_0 ++ canon3_8_1 ++ canon3_8_2 ++ canon3_8_3

def canon3_9_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-3, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-3, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-3, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-3, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-2, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-2, -1, 2, false⟩]
]

def canon3_9_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨-1, 0, 2, false⟩]
]

def canon3_9_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨0, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨0, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-2, 0, 1, false⟩, ⟨1, -1, 2, true⟩]
]

def canon3_9_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-4, -4, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-4, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-4, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-4, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-4, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-3, -4, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-3, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-3, -2, 2, false⟩]
]

def canon3_9 : List (List Brick) := canon3_9_0 ++ canon3_9_1 ++ canon3_9_2 ++ canon3_9_3

def canon3_10_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-3, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-3, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-2, -4, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-2, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-2, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-2, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-2, -2, 2, false⟩]
]

def canon3_10_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-1, -4, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-1, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-1, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-1, -3, 2, true⟩]
]

def canon3_10_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-1, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨-1, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨0, -4, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨0, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨0, -3, 2, false⟩]
]

def canon3_10_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨0, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨0, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -3, 1, true⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-4, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-4, -1, 2, false⟩]
]

def canon3_10 : List (List Brick) := canon3_10_0 ++ canon3_10_1 ++ canon3_10_2 ++ canon3_10_3

def canon3_11_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-4, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-3, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-3, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-3, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-3, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-3, 1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-2, -3, 2, false⟩]
]

def canon3_11_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-2, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-2, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-2, 1, 2, false⟩]
]

def canon3_11_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-1, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-1, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-1, 0, 2, false⟩]
]

def canon3_11_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨-1, 1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨0, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨0, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨0, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -2, 1, true⟩, ⟨0, 0, 2, false⟩]
]

def canon3_11 : List (List Brick) := canon3_11_0 ++ canon3_11_1 ++ canon3_11_2 ++ canon3_11_3

def canon3_12_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-2, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-2, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-1, -3, 2, true⟩]
]

def canon3_12_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-1, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨-1, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨0, -4, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨0, -3, 2, true⟩]
]

def canon3_12_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨0, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨0, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨0, 0, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨1, -3, 2, true⟩]
]

def canon3_12_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨2, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, false⟩, ⟨2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-4, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-3, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-3, -1, 2, false⟩]
]

def canon3_12 : List (List Brick) := canon3_12_0 ++ canon3_12_1 ++ canon3_12_2 ++ canon3_12_3

def canon3_13_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-3, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-2, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-1, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-1, -2, 2, true⟩]
]

def canon3_13_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨-1, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨0, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, -1, 1, true⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨-2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨-2, -1, 2, true⟩]
]

def canon3_13_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨-1, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨0, -1, 2, true⟩]
]

def canon3_13_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨2, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨-1, 0, 1, false⟩, ⟨2, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-2, -4, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-2, -3, 2, false⟩]
]

def canon3_13 : List (List Brick) := canon3_13_0 ++ canon3_13_1 ++ canon3_13_2 ++ canon3_13_3

def canon3_14_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-2, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-1, -4, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-1, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-1, -2, 2, false⟩]
]

def canon3_14_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨-1, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨0, -4, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨0, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨0, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨0, -1, 2, false⟩]
]

def canon3_14_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -3, 1, true⟩, ⟨1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-2, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-2, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-1, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-1, -2, 2, false⟩]
]

def canon3_14_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-1, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨-1, 1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨0, -1, 2, false⟩]
]

def canon3_14 : List (List Brick) := canon3_14_0 ++ canon3_14_1 ++ canon3_14_2 ++ canon3_14_3

def canon3_15_0 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -2, 1, true⟩, ⟨1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩, ⟨-1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩, ⟨0, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩, ⟨0, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩, ⟨0, 0, 2, false⟩]
]

def canon3_15_1 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩, ⟨1, -3, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩, ⟨1, -2, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, false⟩, ⟨1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, true⟩, ⟨-2, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, true⟩, ⟨-1, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, true⟩, ⟨-1, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, true⟩, ⟨-1, 0, 2, false⟩]
]

def canon3_15_2 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, true⟩, ⟨0, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, -1, 1, true⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 0, 1, false⟩, ⟨-1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 0, 1, false⟩, ⟨0, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 0, 1, false⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨0, 0, 1, false⟩, ⟨1, -1, 2, true⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -3, 1, true⟩, ⟨0, -4, 2, false⟩]
]

def canon3_15_3 : List (List Brick) := [
  [⟨0, 0, 0, false⟩, ⟨1, -3, 1, true⟩, ⟨0, -3, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -3, 1, true⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -3, 1, true⟩, ⟨0, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -3, 1, true⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 1, true⟩, ⟨0, -2, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 1, true⟩, ⟨0, -1, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -2, 1, true⟩, ⟨0, 0, 2, false⟩],
  [⟨0, 0, 0, false⟩, ⟨1, -1, 1, true⟩, ⟨0, 0, 2, false⟩]
]

def canon3_15 : List (List Brick) := canon3_15_0 ++ canon3_15_1 ++ canon3_15_2 ++ canon3_15_3

def canon3Shapes : List (List Brick) :=
  canon3_0 ++ canon3_1 ++ canon3_2 ++ canon3_3 ++ canon3_4 ++ canon3_5 ++ canon3_6 ++ canon3_7 ++ canon3_8 ++ canon3_9 ++ canon3_10 ++ canon3_11 ++ canon3_12 ++ canon3_13 ++ canon3_14 ++ canon3_15

end LegoMu.SmallCounts
