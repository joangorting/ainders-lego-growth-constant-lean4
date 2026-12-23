/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Logic.Relation

@[expose] public section

namespace LegoMu

/-- A standard 2×4 LEGO brick in `ℤ³`, aligned with the coordinate axes.
`orient = false` (`H`) represents `[x, x+4) × [y, y+2) × [z, z+1)`.
`orient = true` (`V`) represents `[x, x+2) × [y, y+4) × [z, z+1)`. -/
@[ext]
structure Brick where
  x : ℤ
  y : ℤ
  z : ℤ
  orient : Bool
  deriving DecidableEq, Repr

namespace Brick

/-- X-extent of a 2×4 brick (`4` if `H`, `2` if `V`). -/
def lx (b : Brick) : ℤ := if b.orient then 2 else 4

/-- Y-extent of a 2×4 brick (`2` if `H`, `4` if `V`). -/
def ly (b : Brick) : ℤ := if b.orient then 4 else 2

/-- Two bricks overlap in positive XY-area (equivalently share a stud/hole column). -/
def overlapXY (a b : Brick) : Prop :=
  a.x < b.x + b.lx ∧ b.x < a.x + a.lx ∧ a.y < b.y + b.ly ∧ b.y < a.y + a.ly

instance (a b : Brick) : Decidable (overlapXY a b) := by
  unfold overlapXY; infer_instance

/-- Two bricks are geometrically non-overlapping in `ℝ³`. -/
def disjoint3D (a b : Brick) : Prop :=
  a.z ≠ b.z ∨ ¬ overlapXY a b

instance (a b : Brick) : Decidable (disjoint3D a b) := by
  unfold disjoint3D; infer_instance

/-- Two bricks are attached (connected in the LEGO contact graph):
adjacent vertical layers (`|z₁ - z₂| = 1`) with positive XY footprint overlap. -/
def adjacent (a b : Brick) : Prop :=
  (a.z + 1 = b.z ∨ b.z + 1 = a.z) ∧ overlapXY a b

instance (a b : Brick) : Decidable (adjacent a b) := by
  unfold adjacent; infer_instance

/-- Translate a brick by `(dx, dy, dz) ∈ ℤ³`. -/
def translate (dx dy dz : ℤ) (b : Brick) : Brick :=
  ⟨b.x + dx, b.y + dy, b.z + dz, b.orient⟩

/-- Rotate a brick 90° counterclockwise in the XY-plane:
`[x, x+lx) × [y, y+ly) ↦ [-(y+ly), -y) × [x, x+lx)`. -/
def rot90 (b : Brick) : Brick :=
  ⟨-(b.y + b.ly), b.x, b.z, !b.orient⟩

/-- Canonical base brick `[0, 4) × [0, 2) × [0, 1)`. -/
def base : Brick := ⟨0, 0, 0, false⟩

end Brick

/-- A finite set of bricks is a valid contiguous (connected) LEGO building:
nonempty, pairwise non-overlapping in 3D, and connected under the contact relation. -/
def ValidBuilding (B : Finset Brick) : Prop :=
  B.Nonempty ∧
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Brick.disjoint3D a b) ∧
  (∀ a ∈ B, ∀ b ∈ B, Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ Brick.adjacent u v) a b)

/-- Rigid equivalence of LEGO buildings up to translations in `ℤ³` and
horizontal rotations (`C₄`) in the XY-plane (no reflections, no upside-down flips). -/
def EquivBuilding (A B : Finset Brick) : Prop :=
  ∃ (r : Fin 4) (dx dy dz : ℤ),
    B = A.image (fun b => Brick.translate dx dy dz (Brick.rot90^[r.val] b))

/-- Durhuus–Eilers rooted building (`𝒜ₙ`): a valid connected building sitting on
the unique base brick `Brick.base` at layer `z = 0`, with no brick below `z = 0`. -/
def IsRootedBuilding (B : Finset Brick) : Prop :=
  ValidBuilding B ∧
  Brick.base ∈ B ∧
  (∀ b ∈ B, 0 ≤ b.z) ∧
  (∀ b ∈ B, b.z = 0 → b = Brick.base)

/-- Number `aₙ` of Durhuus–Eilers rooted connected `n`-brick buildings (`#𝒜ₙ`). -/
noncomputable def rootedCount (n : ℕ) : ℕ :=
  Set.ncard {B : Finset Brick | IsRootedBuilding B ∧ B.card = n}

/-- Equivalence classes of valid `n`-brick LEGO buildings under `EquivBuilding`.
Each class is represented as the set of buildings equivalent to some valid `n`-brick building. -/
def buildingClasses (n : ℕ) : Set (Set (Finset Brick)) :=
  {C | ∃ B : Finset Brick, ValidBuilding B ∧ B.card = n ∧ C = {B' | EquivBuilding B B'}}

/-- Canonical OEIS `A112389` count `a(n)`: number of contiguous `n`-brick 2×4 LEGO buildings
counted up to translation in `ℤ³` and horizontal rotation in the XY-plane. -/
noncomputable def legoCount (n : ℕ) : ℕ :=
  Set.ncard (buildingClasses n)

/-- The 2×4 LEGO brick growth constant `μ = h_{2×4} = sup_{n ≥ 1} aₙ^{1/n}`.
In `Solution.lean` we prove that both `a(n)^{1/n}` and `aₙ^{1/n}` converge to `legoMu`. -/
noncomputable def legoMu : ℝ :=
  sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (rootedCount n : ℝ) ^ (1 / (n : ℝ))}


/-- Fekete convergence of the OEIS `A112389` `n`-th root sequence `a(n)^{1/n} → μ`. -/
theorem legoMu_tendsto :
    Filter.Tendsto (fun n : ℕ => (legoCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu) := by
  sorry

/-- Certified rational lower bound `431 / 5 ≤ μ` (`86.2 ≤ μ`), improving Durhuus–Eilers'
`78.32 < μ` (Durhuus–Eilers 2005/2014) and `81 < μ` (Eilers 2016). -/
theorem legoMu_ge : (431 : ℝ) / 5 ≤ legoMu := by
  sorry

/-- Certified rational upper bound `μ ≤ 418 / 3` (`μ ≤ 139.3333...`), improving
Durhuus–Eilers' `μ ≤ 176.58` (2014). -/
theorem legoMu_le : legoMu ≤ (418 : ℝ) / 3 := by
  sorry

/-- Exact OEIS `A112389` count `a(1) = 1`. -/
theorem legoCount_one : legoCount 1 = 1 := by
  sorry

/-- Exact OEIS `A112389` count `a(2) = 24`. -/
theorem legoCount_two : legoCount 2 = 24 := by
  sorry

/-- Exact OEIS `A112389` count `a(3) = 1560`. -/
theorem legoCount_three : legoCount 3 = 1560 := by
  sorry

/-- Exact OEIS `A112389` count `a(4) = 119580`. -/
theorem legoCount_four : legoCount 4 = 119580 := by
  sorry

end LegoMu
