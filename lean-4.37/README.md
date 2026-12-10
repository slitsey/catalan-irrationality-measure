# Irrationality measures on Lean v4.37.0-rc1

This folder is a self-contained Lake project on Lean `v4.37.0-rc1`, the toolchain of the pinned Tau Ceti revision.
It holds the Lean proofs of two papers. The rest of the repository uses Lean `v4.35.0-rc2` and is independent of
this folder.

| Paper | Statements | Proofs | Comparator | Metadata |
|---|---|---|---|---|
| S. Litsey, *An irrationality measure for Catalan's constant below 239* (2026), in [`../paper-g239/`](../paper-g239/) | [`ChallengeCatalan.lean`](ChallengeCatalan.lean) | [`SolutionCatalan.lean`](SolutionCatalan.lean) | [`comparator-catalan.json`](comparator-catalan.json) | [`formalization-catalan.yaml`](formalization-catalan.yaml) |
| S. Litsey, *Löwner determinants with moving poles and irrationality measures* (2026), in [`../paper-moving-lowner/`](../paper-moving-lowner/), Hexagon preprint [`hexagon:2612.00901`](https://hexagonmath.org/2612.00901) | [`ChallengeMovingLowner.lean`](ChallengeMovingLowner.lean) | [`SolutionMovingLowner.lean`](SolutionMovingLowner.lean) | [`comparator-moving-lowner.json`](comparator-moving-lowner.json) | [`formalization-moving-lowner.yaml`](formalization-moving-lowner.yaml) |

Each challenge file states its theorems over Mathlib only, with every constant written as a series and with
intentional `sorry` placeholders. The challenge files are the whole trusted statement surface. The solution files
prove them with the axioms `propext`, `Quot.sound` and `Classical.choice` only, and end with `#print axioms`.
Each statement says that `|x − p/q| > q^(−μ)` for every integer `p` and every sufficiently large integer `q`.

## Catalan's constant

Let `G = ∑_{j ≥ 0} (−1)^j / (2j+1)^2` be Catalan's constant.

| Number | μ | Theorem (namespace `CatalanBelow239`) |
|---|---|---|
| `G` | 238.9791 | `catalan_irrationalityMeasure` |

The proof is `CatalanCore.Uniform.Root.G239.catalan_measure` in
[`CatalanCore/Uniform/Root/G239/Decay.lean`](CatalanCore/Uniform/Root/G239/Decay.lean). It combines three parts.

| Part | Lean | Directory |
|---|---|---|
| Denominators: a lower bound for the corank modulo each prime, summed over the primes in closed form | `g239_value`, `g239_hv` | `CatalanCore/Uniform/Content/`, `CatalanCore/Uniform/Root/G239/` |
| Nonvanishing at every rational near `G`: reduction modulo 1429 and the Chebotarev density theorem | `g239_nvWindow_final` | `CatalanCore/GNV/`, `CatalanCore/Uniform/NV/Mech/` |
| Decay: a Riemann–Hilbert problem solved by a four-sheeted algebraic curve | `g239_decay`, `g239_curve`, `RH.root` | `CatalanCore/Uniform/Decay/Machine/RH/`, `CatalanCore/Uniform/Root/G239/Curve/` |

## Löwner determinants with moving poles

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

| Directory | Content |
|---|---|
| `CatalanCore/Uniform/Content/` | the denominators: the local bounds at each prime and their sum |
| `CatalanCore/Uniform/Decay/` | the size of the determinants: the energy problem and the algebraic curves that solve it |
| `CatalanCore/Uniform/NV/`, `CatalanCore/Measure/` | nonvanishing and the measure criterion |
| `CatalanCore/Uniform/Root/` | the denominator constants of each theorem |
| `CatalanCore/Uniform/Decay/Machine/Lowner/Direct/Row/`, `.../SimpleRoots.lean` | the curves and the final theorems |

## Building

```
lake exe cache get
lake build
```

`lake build` builds the four challenge and solution files. The comparator configurations have not been run.
[`NOTICE`](NOTICE) lists the third-party material, and [`TAU-CETI.md`](TAU-CETI.md) lists every file that carries or
adapts Tau Ceti code.
