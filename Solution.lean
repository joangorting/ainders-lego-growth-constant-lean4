/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.Defs
import LegoMu.UpperBound
import LegoMu.LowerBound
import LegoMu.SmallCounts

@[expose] public section

namespace LegoMu

/-- Fekete convergence of the OEIS `A112389` `n`-th root sequence `a(n)^{1/n} → μ`. -/
theorem legoMu_tendsto :
    Filter.Tendsto (fun n : ℕ => (legoCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu) :=
  legoMu_tendsto_and_ub.1

/-- Certified rational lower bound `431 / 5 ≤ μ` (`86.2 ≤ μ`), improving Durhuus–Eilers'
`78.32 < μ` (Durhuus–Eilers 2005/2014) and `81 < μ` (Eilers 2016). -/
theorem legoMu_ge : (431 : ℝ) / 5 ≤ legoMu :=
  LegoMu.LB.legoMu_ge

/-- Certified rational upper bound `μ ≤ 418 / 3` (`μ ≤ 139.3333...`), improving
Durhuus–Eilers' `μ ≤ 176.58` (2014). -/
theorem legoMu_le : legoMu ≤ (418 : ℝ) / 3 :=
  legoMu_tendsto_and_ub.2

/-- Exact OEIS `A112389` count `a(1) = 1`. -/
theorem legoCount_one : legoCount 1 = 1 :=
  LegoMu.SmallCounts.legoCount_one

/-- Exact OEIS `A112389` count `a(2) = 24`. -/
theorem legoCount_two : legoCount 2 = 24 :=
  LegoMu.SmallCounts.legoCount_two

/-- Exact OEIS `A112389` count `a(3) = 1560`. -/
theorem legoCount_three : legoCount 3 = 1560 :=
  LegoMu.SmallCounts.legoCount_three

/-- Exact OEIS `A112389` count `a(4) = 119580`. -/
theorem legoCount_four : legoCount 4 = 119580 :=
  LegoMu.SmallCounts.legoCount_four

end LegoMu
