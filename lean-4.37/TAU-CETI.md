# Tau Ceti code in this project

Tau Ceti (https://github.com/TauCetiProject/TauCeti) is a Lean 4 library by the Tau Ceti contributors, released under the Apache License 2.0. Every Tau Ceti source used here is from the single pinned revision `c30e47e9292789d0adcc1e8e491a42a13bafa15a`. Tau Ceti code enters in the ways listed below. Code copied verbatim (sections 1 and 2) is unchanged apart from module paths and imports. Code that was changed (section 3, and the single files marked "generalized" or "adapted") says how in its own header.

This file is generated from the file headers by `scripts/tau_ceti_inventory.py`. Regenerate it after any change to a carried or adapted file.

## 1. Dependency (unmodified)

This project does not depend on Tau Ceti as a Lake package. Every Tau Ceti declaration it uses is in sections 2–4.

## 2. Carried declarations (copied verbatim)

These directories hold selected declarations copied from the pinned revision. Statements and proof bodies are unchanged and keep their names and copyright notices. Only the module paths, the import lines and the set of retained declarations differ from upstream. Each directory has a PROVENANCE.md or NOTICE.md naming its targets and a copy of the licence.

| Directory under CatalanCore/Carried/ | Lean files | Used for | Provenance |
|---|---|---|---|
| Chebotarev/ | 240 | the Chebotarev density theorem and its number-field prerequisites (nonvanishing: primes with prescribed Frobenius) | file headers |
| PlanarSeparation/ | 81 | inside/outside of planar Jordan curves and closed-disc crosscuts (curve sign arguments) | PROVENANCE.md |
| Stirling/ | 16 | Stirling's formula for the Gamma function in a sector (content evaluator, decay classes) | NOTICE.md |
| Sturm/ | 28 | Sturm's theorem on real root counts (curve root counts). Its files carry the Lean FRO copyright, as in Tau Ceti | PROVENANCE.md |
| WeakLaplacian/ | 73 | the planar Laplacian, Newtonian kernel and Weyl's lemma (the logarithmic-gas decay theorem) | PROVENANCE.md |

Single carried files in CatalanCore/Carried/:

- `CatalanCore/Carried/BranchLog.lean`: TauCeti/Analysis/Complex/BranchLogRoot.lean
- `CatalanCore/Carried/PiRefresh.lean`: TauCeti/MeasureTheory/Constructions/Pi.lean (generalized: see header)
- `CatalanCore/Carried/PiWithDensity.lean`: TauCeti/MeasureTheory/Integral/Pi.lean, TauCeti/MeasureTheory/Measure/PiWithDensity.lean
- `CatalanCore/Carried/TauCetiGaussSeries.lean`: TauCeti/Analysis/SpecialFunctions/Gamma/Basic.lean, TauCeti/Analysis/SpecialFunctions/Gamma/Order.lean, TauCeti/Analysis/SpecialFunctions/Gamma/Real.lean, TauCeti/Analysis/SpecialFunctions/Gamma/Digamma.lean, TauCeti/Analysis/SpecialFunctions/Gamma/GaussSeries.lean

The Airy function files in `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/` (9 files) are carried the same way, with namespaces and imports changed for the Riemann–Hilbert proof:

- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/Analysis/Calculus/Deriv/Second.lean`
- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/Analysis/Calculus/IteratedDeriv/Basic.lean`
- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/Analysis/ODE/Wronskian.lean`
- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/Analysis/SpecialFunctions/Airy/Basic.lean`
- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/Analysis/SpecialFunctions/Airy/Equation.lean`
- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/Analysis/SpecialFunctions/Airy/Scorer.lean`
- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/Basic.lean`
- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/MeasureTheory/Integral/Exp/Decay.lean`
- `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/MeasureTheory/Integral/Exp/PowerDecay.lean`

## 3. Adapted proofs (Tau Ceti copyright, changed)

These files are in this project's own tree. Their proofs are adapted from the named Tau Ceti files, so they keep the Tau Ceti copyright line. Statements were specialised or renamed as the header of each file says.

- `CatalanCore/Uniform/Decay/Machine/Lowner/Cover/Wedge.lean`: from TauCeti/Analysis/Complex/HasPrimitives/Basic.lean
- `CatalanCore/Uniform/Decay/Machine/RH/Beta/Problem/Holomorphy.lean`: from TauCeti/Analysis/Complex/ParametricIntegralHolomorphy.lean
- `CatalanCore/Uniform/Decay/Machine/RH/Limit/Montel.lean`: from TauCeti/Topology/ContinuousMap/Ascoli.lean, TauCeti/Analysis/Complex/HolomorphicFunctions/NormalFamilies.lean, TauCeti/Analysis/Complex/HolomorphicFunctions/Montel/Basic.lean
- `CatalanCore/Uniform/Decay/Machine/RH/LimitZero/Subharmonic.lean`: from TauCeti/Analysis/InnerProductSpace/Harmonic/Subharmonic.lean
- `CatalanCore/Uniform/Decay/Machine/RH/Signs/Extremum.lean`: from TauCeti/Analysis/Calculus/DerivativeTest.lean, TauCeti/Analysis/Calculus/Taylor/Integral.lean, TauCeti/Analysis/InnerProductSpace/Laplacian/LocalExtr.lean
- `CatalanCore/Uniform/Decay/Machine/RH/Solves/HardEdge/RootOrientation.lean`: from TauCeti/Analysis/Complex/Sqrt.lean
- `CatalanCore/Uniform/Decay/Machine/RH/Solves/Steps/Primitive.lean`: from TauCeti/Analysis/Complex/HasPrimitives/Basic.lean
- `CatalanCore/Uniform/Root/G239/Curve/Fields/Sheets/Implicit.lean`: from TauCeti/Analysis/Analytic/Inverse.lean
- `CatalanCore/Uniform/Root/G239/Curve/Fields/Sheets/Local.lean`: from Tau Ceti (file names not recorded in the header)
- `CatalanCore/Uniform/Root/G239/Curve/Fields/Sheets/RootCovering.lean`: from TauCeti/Analysis/Polynomial/SimpleRoots/Covering.lean
- `CatalanCore/Uniform/Root/G239/Curve/Mass.lean`: from TauCeti/Analysis/Normed/Ring/ProdSubProd.lean
- `CatalanCore/Uniform/Root/G239/Curve/RealRootRank.lean`: from TauCeti/Analysis/Analytic/Inverse.lean

## 4. Own proofs that follow a Tau Ceti proof

These files are this project's work. Their comments name a Tau Ceti file whose argument they follow or whose lemma they cite.

- `CatalanCore/Uniform/Root/G239/Curve/InfinitySigns.lean`: TauCeti/Algebra/Polynomial/Eval/Infinity.lean
- `CatalanCore/Uniform/Root/G239/Curve/SturmInfinity.lean`: TauCeti/Algebra/Polynomial/Sturm/Infinity.lean

The 9 files in `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/R7/` are this project's Airy asymptotics with explicit error bounds. They are built on the carried Airy files above. The pinned Tau Ceti revision has no Airy asymptotic estimates (its Airy directory holds the definitions, the equation, Maclaurin and product formulas), so these files are not copies. Their headers say so.

## Everything else

Other files that use a `TauCeti.` declaration import it from section 1 or 2 and contain no Tau Ceti source. No other file contains Tau Ceti code.

