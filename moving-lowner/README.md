# Löwner determinants with moving poles

The Lean 4 formalization of S. Litsey, *Löwner determinants with moving poles and irrationality measures* (2026).
The paper is in [`../paper-moving-lowner/`](../paper-moving-lowner/). This folder is a self-contained Lake project on
Lean `v4.37.0-rc1`. The rest of the repository uses another toolchain and is independent of it.

[`ChallengeMovingLowner.lean`](ChallengeMovingLowner.lean) contains the twenty statements over Mathlib, with every
constant written as a series and with intentional `sorry` placeholders. This is the whole trusted statement surface.
[`SolutionMovingLowner.lean`](SolutionMovingLowner.lean) proves them, with the axioms `propext`, `Quot.sound` and
`Classical.choice` only.

Each statement says that `|x − p/q| > q^(−μ)` for every integer `p` and every sufficiently large integer `q`.
Here `L₋₃ = L(2, χ₋₃)`, `G` is Catalan's constant, `ψ′` is the trigamma function and `v` is any rational number.

| Number | μ | Theorem (namespace `MovingLowner`) |
|---|---|---|
| `ψ′(a/5) + v π²`, 1 ≤ a ≤ 4 | 669.271 | `fifths_plane` |
| `ψ′(a/5) − π²/6` | 15.607 | `fifths_sub_zeta2` |
| `ψ′(a/5) − π²/2` | 414.642 | `fifths_sub_pi2_half` |
| `4ψ′(a/5) − π²` | 87.443 | `four_fifths_sub_pi2` |
| `3ψ′(a/5) − 7π²/6` | 89.342 | `three_fifths_sub_pi2` |
| `L₋₃ + v π²` | 16.720 | `chi3_plane` |
| `L₋₃` | 12.839 | `chi3` |
| `L₋₃ ± π²/9` | 8.649 | `chi3_pi2_over_9` |
| `L₋₃ ± 2π²/27` | 12.047 | `chi3_two_pi2_over_27` |
| `L₋₃ ± π²/27` | 12.831 | `chi3_pi2_over_27` |
| `L₋₃ ± π²/18` | 15.507 | `chi3_pi2_over_18` |
| `ψ′(1/6)`, `ψ′(5/6)` | 16.614 | `sixth_one`, `sixth_five` |
| `24G ± 13π²/6` | 247.841 | `catalan_13_pi2` |
| `G ± 5π²/48` | 18.856 | `catalan_5_pi2` |
| `ψ′(a/7) − π²/6`, 1 ≤ a ≤ 6 | 43.937 | `sevenths_sub_zeta2` |
| `π²/6` | 5.895 | `zeta_two` |
| `ζ(3)` | 5.654 | `zeta_three` |
| `u ζ(3) + v π²`, u, v rational, not both zero | 149.965 | `zeta_three_pi2_plane` |
| `u ζ(3) + v π⁴`, u, v rational, not both zero | 53.661 | `zeta_three_pi4_plane` |

To build:

```
lake exe cache get
lake build
```

[`comparator.json`](comparator.json) configures `lake comparator`; it has not been run.
[`formalization.yaml`](formalization.yaml) gives provenance, authorship and scope, and [`NOTICE`](NOTICE) the
third-party material.

| Directory | Content |
|---|---|
| `CatalanCore/Uniform/Content/` | the denominators: the local bounds at each prime and their sum |
| `CatalanCore/Uniform/Decay/` | the size of the determinants: the energy problem and the algebraic curves that solve it |
| `CatalanCore/Uniform/NV/`, `CatalanCore/Measure/` | nonvanishing and the measure criterion |
| `CatalanCore/Uniform/Root/` | the denominator constants of each theorem |
| `CatalanCore/Uniform/Decay/Machine/Lowner/Direct/Row/`, `.../SimpleRoots.lean` | the curves and the final theorems |
