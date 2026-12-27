import LeanMipstar.ParRep.SkewReal
import LeanMipstar.ParRep.GammaReal

/-!
# BVY Section 3: hand-off to Section 4

Importing this module brings every Section 3 result into scope. Lean has no re-export, so the
table below names the declarations Section 4 should use, each with its paper label. All live in
`namespace MIPStar`.

## Real experiment (`n` copies of an `α`-anchored game, `C ⊆ [n]`, `corr` for `Gⁿ`)

Indexing: the coordinates outside `C` are the subtype `SkewReal.COut C` (`m = n - |C|`,
`SkewReal.card_COut`), those in `C` the subtype `SkewReal.CIn C`; `SkewReal.glue`,
`glue_of_mem`, `glue_of_not_mem` convert to `Fin n`. The setup is
`SkewReal.realSetup C hG hα0 hα1 hcorr : Skew.SkewSetup (COut C) (X ⊕ Y) (X × Y)
(CIn C → X × Y) ((CIn C → A) × (CIn C → B))`.

| Paper | Lean |
|---|---|
| `P(W_C)` | `SkewReal.probWC`, `SkewReal.pW_eq_probWC` (`S.pW = P(W_C)`) |
| `eq:delta` | `SkewReal.deltaC`, `SkewReal.delta_eq` (`S.δ = δ`, exact: `card_V`) |
| link to `P_{Ω X Y A B}` | `SkewReal.Fz_eq_lawFull` (via `Game.lawFull`, `SkewReal.oOf`) |
| `lem:classical_skew` item 1 | `SkewReal.real_skew_1` |
| `lem:classical_skew` item 2 | `SkewReal.real_skew_2` |
| `lem:classical_skew` item 3 | `SkewReal.real_skew_3` |
| `lem:classical_skew` item 4 | `SkewReal.real_skew_4` |
| `P_{Q_i} = μ` | `SkewReal.realSetup_νQ` |

## Abstract form (`Skew.SkewSetup`)

| Paper | Lean |
|---|---|
| `lem:classical_skew` items 1–4 | `Skew.SkewSetup.classical_skew_1` … `classical_skew_4` |
| items 3–4 for `P̂` | `Skew.classical_skew_3_anchored`, `classical_skew_4_anchored` |
| instance from a game | `Skew.ofGame`, `Skew.pHatν` |

## Section 3.3 operators and `prop:gamma`

| Paper | Lean |
|---|---|
| `eq:states-operators-1` | `BVYStates.margOp` |
| `eq:states-operators-2` | `BVYStates.avgOp`; weights `GammaReal.pX`, `GammaReal.qY` |
| `eq:states-operators-3` | `BVYStates.mixOp`, `BVYStatesG.mixOp_eq_avgOp_noisy` |
| `eq:states-operators-3a` | `BVYStatesG.states_operators_3a` |
| `eq:states-operators-3b` | `BVYStatesG.states_operators_3b` |
| `eq:def-state-y`, `eq:def-gamma`, `eq:def-psitt` | `BVYStates.phiState`, `gammaN`, `phiTilde` |
| `prop:gamma` (γ² = ⟨ψ|S⊗T|ψ⟩) | `BVYStates.gammaN_sq`, `gammaN_avg` |
| `eq:gamma-def-1` (real experiment) | `GammaReal.gamma_def_1` |
| `eq:gamma-def-2` | `BVYStates.gammaN_mix_sq` |
| `eq:gamma-def-3` (real experiment) | `GammaReal.gamma_def_3` |
| conditional law `P(A_C B_C | Ω_{-i}, ·)` | `GammaReal.condH`, events `hXY`, `hMY` |
-/
