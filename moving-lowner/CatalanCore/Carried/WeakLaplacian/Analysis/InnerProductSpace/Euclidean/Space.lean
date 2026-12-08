/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.AlgebraTower

/-!
# Dimensions of Euclidean spaces

The first lemma derives positive ambient dimension from two distinct points, in particular from
a nonzero vector. Distinct points thus supply the dimension hypothesis needed for Newtonian-kernel
monotonicity and Poisson-kernel positivity.

The lemma `TauCeti.finrank_real_euclideanSpace_complex` and the instance
`TauCeti.factFinrankEuclideanSpaceComplex` record the real dimension of `ℂᵏ⁺¹` as `(2k + 1) + 1`.
This is the form of the hypothesis `Fact (finrank ℝ E = n + 1)` under which
Mathlib puts a manifold structure on the unit sphere of `E`
(`EuclideanSpace.instChartedSpaceSphere`), so instance search finds the sphere of `ℂᵏ⁺¹`, and its
quotients, to be manifolds of dimension `2k + 1`. Likewise,
`TauCeti.instFactCardEqFinrankEuclideanSpace` records `Fintype.card ι = Module.finrank 𝕜
(EuclideanSpace 𝕜 ι)` as a `Fact` for rank-indexed APIs such as
`TauCeti.OrthonormalFrameBundle.orientedFrames`.

The real coordinates of `ℂⁱ` (`TauCeti.complexEuclideanRealCoords`) identify it `ℝ`-linearly with
`ℝ²ⁱ`, the real parts of the coordinates first and then their imaginary parts. They carry the
closed disks in which characteristic maps of CW complexes are defined onto complex Euclidean
disks. The real inner product of `ℂⁱ`, the one for which its unit sphere is a manifold, is the real
part of its complex inner product (`EuclideanSpace.real_inner_eq_re_inner`).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- Two distinct points of `EuclideanSpace 𝕜 (Fin n)` force the dimension to be positive. -/
theorem pos_of_ne_euclideanSpace {𝕜 : Type*} {n : ℕ} {x y : EuclideanSpace 𝕜 (Fin n)}
    (hxy : x ≠ y) : 0 < n :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hxy (Subsingleton.elim x y))

end TauCeti

end
