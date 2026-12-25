# DK1-LEGO: Machine-Checked Two-Sided Bounds `86.2 <= μ <= 139.333...` on the 2×4 LEGO Brick Growth Constant (Lean 4)

Machine-checked Lean `v4.36.0` + Mathlib `v4.36.0` formalization establishing new rigorous two-sided bounds on the exponential growth constant $\mu = h_{2\times 4} = \lim_{n\to\infty} a(n)^{1/n}$ of contiguous $2\times 4$ LEGO brick buildings (OEIS [`A112389`](https://oeis.org/A112389)), together with asymptotic convergence and kernel-certified exact initial counts $a(1), a(2), a(3), a(4)$.

## Certified Main Results (`Challenge.lean` / `Solution.lean`)

| Theorem | Statement | Significance |
|---|---|---|
| `LegoMu.legoMu_tendsto` | `Filter.Tendsto (fun n => (legoCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu)` | Existence & equality of unrooted/rooted growth constant $\mu$ via rooted supermultiplicativity and Mathlib's `Subadditive.tendsto_lim` |
| `LegoMu.legoMu_ge` | `(431 : ℝ) / 5 ≤ legoMu` ($86.2 \le \mu$) | Improves on $78.32 < \mu$ (Durhuus–Eilers 2005/2014) by $+7.88$ and $81 < \mu$ (Eilers 2016) by $+5.20$ |
| `LegoMu.legoMu_le` | `legoMu ≤ (418 : ℝ) / 3` ($\mu \le 139.3333\ldots$) | Improves on $\mu \le 191.35$ (2005) by $-52.02$ and $\mu \le 176.58$ (2014) by $-37.25$ |
| `LegoMu.legoCount_one` | `legoCount 1 = 1` | Exact OEIS `A112389` count $a(1)$ |
| `LegoMu.legoCount_two` | `legoCount 2 = 24` | Exact OEIS `A112389` count $a(2)$ |
| `LegoMu.legoCount_three` | `legoCount 3 = 1560` | Exact OEIS `A112389` count $a(3)$ |
| `LegoMu.legoCount_four` | `legoCount 4 = 119580` | Exact OEIS `A112389` count $a(4)$ |

Together, $86.2 \le \mu \le 139.333\ldots$ (width $53.133\ldots$) eliminates **44.4%** of the prior best combined interval $[81, 176.58]$ (width $95.58$), **45.9%** of Durhuus–Eilers' 2014 journal interval $[78.32, 176.58]$ (width $98.26$), and **53.0%** of their 2005 preprint interval $[78.32, 191.35]$ (width $113.03$). Every theorem is kernel-checked in Lean `v4.36.0` module mode under standard axioms `[propext, Classical.choice, Quot.sound]` only (zero `sorry` in `Solution`, zero `native_decide`, zero `ofReduceBool`, zero `Float`).

## Architecture

- **`LegoMu/Defs.lean`** (duplicated verbatim in `Challenge.lean` with Mathlib-only imports): Canonical 3D brick geometry, attachment graph, rigid equivalence `EquivBuilding` (translations in $\mathbb{Z}^3$ and horizontal $C_4$ rotations, no reflections or upside-down flips), Durhuus–Eilers rooted buildings, `legoCount`, and `legoMu`.
- **Convergence (`a(n)^{1/n} → μ`):** `Symmetry.lean`, `Fekete.lean`, `Limits.lean` (proves supermultiplicativity of `rootedCount`, applies Mathlib's `Subadditive.tendsto_lim` to `n ↦ -Real.log (rootedCount n)`, identifies `exp(-lim)` with `legoMu = sSup { |A_n|^{1/n} | n ≥ 1 }`, and transfers convergence via `(1/4)|A_n| ≤ a(n) ≤ |A_{n+1}|`).
- **Upper Bound (`μ ≤ 418/3`):** `LocalFrame.lean`, `HellyDP.lean`, `UpperBoundCore.lean`, `UBCertData.lean`, `UBCertFast.lean`, `UBCertChecks.lean`, `UBCert_0..15.lean`, `UpperBound.lean` (canonical FIFO BFS cluster-partition induction with `2×4` stud-grid overlap-trace characterization `helly_trace_iff`, exact 4-column integer DP `dpFaceInt`, and a 4,889-state `L2.5` first-sibling-fixed certificate at scale `Q = 2^20 = 1,048,576`).
- **Lower Bound (`431/5 ≤ μ`):** `BitSIMD.lean`, `LowerBoundGeom.lean`, `LowerBoundCore.lean`, `LowerBoundChain.lean`, `LBHelpers.lean`, `LBCertData*.lean`, `LBCertWits*.lean`, `LBCertRowEval.lean`, `LBCertCoreEval.lean`, `LBCertChecks*.lean`, `LBCertCore_0..5.lean`, `LBCertTail_0..15.lean`, `LowerBound.lean` (two-tier 3-brick-per-layer transfer matrix over 2,000 canonical / 15,218 raw shapes and 9,510 $D_4$-canonical states: 286 core + 9,224 tail, capped by an explicit 46-brick two-layer wall, verifying a 32-bit exact-integer subeigenvector inequality `T V ≥ (431/5) V` with entries in `[371, 10^7]` via bit-parallel `Nat` bitwise-SIMD popcount evaluation and explicit $D_4$ reduction).
- **Exact Small Counts (`a(1)..a(4)`):** `SmallCountsData.lean`, `SmallCountsCore.lean`, `SmallCountsCheck_0..15.lean`, `SmallCounts.lean` (Burnside $C_4$ quotient proving `Fix_1 = Fix_3 = ∅` for `1 ≤ n ≤ 4`, paired with weighted non-articulation leaf extensions collapsed over $D_4 \times \mathbb{Z}_2$ orbits).

## Verification

From the repository root:
```bash
LEAN_ABORT_ON_PANIC=1 lake --wfail build LegoMu Solution
lake env leanchecker --fresh -v Solution
```

All seven exported theorems have been independently verified across **three independent type-checking kernels** — Lean `v4.36.0` (`lake --wfail build`, `leanchecker --fresh`, and `lake comparator`), `nanoda` (`26,855` declarations, `0` errors), and `con-ron --verified` (`25,498` declarations accepted) — together with `Fidelity.lean` (`6/6`, `-DwarningAsError=true`) and `5/5` tampered-certificate/statement negative controls. The companion manuscript (`dk1_lego_mu.pdf`), verification harness (`tools/verify_all.sh`, `tools/negative_controls.sh`, `tools/Fidelity.lean`), and verification logs are bundled in the `v1.0.0` release archive (`dk1_lego_mu_v1_0_0_verification.zip`) on GitHub Releases and Zenodo.

See [AUTHORS.md](AUTHORS.md), [CITATION.cff](CITATION.cff), [formalization.yaml](formalization.yaml), and [LICENSE](LICENSE) for attribution, metadata, and MIT licensing.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
