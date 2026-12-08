/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Sphere.Equator
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Sphere.Puncture
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Sphere.Zero
public import CatalanCore.Carried.PlanarSeparation.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import CatalanCore.Carried.PlanarSeparation.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.Bornology.BoundedOperation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import CatalanCore.Carried.PlanarSeparation.Analysis.Normed.Module.Normalize
public import CatalanCore.Carried.PlanarSeparation.Topology.JordanCurve.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.Matrix
public import CatalanCore.Carried.PlanarSeparation.Analysis.Complex.Circle.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Algebra.GroupWithZero.Commute
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Denumerable
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Algebra.Group.Pi.Torsion
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Order.SupIndep
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import CatalanCore.Carried.PlanarSeparation.Analysis.InnerProductSpace.LinearIsometry
public import CatalanCore.Carried.PlanarSeparation.Analysis.InnerProductSpace.OrthogonalLast
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import CatalanCore.Carried.PlanarSeparation.Algebra.Homology.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import CatalanCore.Carried.PlanarSeparation.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.SSetPair
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Data.Finset.Sort
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.SimplicialSet.TopAdj
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Singular.Basic
public import CatalanCore.Carried.PlanarSeparation.Topology.Category.TopCat.Subspace
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Abel
public import CatalanCore.Carried.PlanarSeparation.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import CatalanCore.Carried.PlanarSeparation.Topology.ConnectedComponents
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.Topology.ContinuousMap.Sigma
public import Mathlib.Topology.Sets.Opens
public import CatalanCore.Carried.PlanarSeparation.Algebra.Homology.ShortComplex.Colimit
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import CatalanCore.Carried.PlanarSeparation.Topology.Connected.Basic
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Singular.Contractible

/-!
# The homology of spheres

For a point `p` of the unit sphere `S` of a real normed space, the complements of `p` and of `-p`
form an open cover of `S` by two contractible sets whose intersection is `S ∖ {p, -p}`. The
reduced Mayer–Vietoris connecting morphism of this cover is therefore an isomorphism
`Hₖ₊₁(S) ≅ H_redₖ(S ∖ {p, -p})` in every degree. In a real inner product space, `S ∖ {p, -p}` is
homotopy equivalent to the unit sphere of the orthogonal complement `(ℝ ∙ p)ᗮ`, and composing
gives the isomorphism `H_redₖ₊₁(S) ≅ H_redₖ(S ∩ (ℝ ∙ p)ᗮ)`, lowering both the sphere's dimension
and the degree.

Iterating this suspension isomorphism down to the zero-sphere, whose reduced homology is one copy
of the coefficient object in degree zero and vanishes above, computes the reduced homology of the
unit sphere of an `(n + 1)`-dimensional real inner product space: it is one copy of the
coefficient object in degree `n` and vanishes in every other degree.

The identification with the coefficient object, that is, the generator of `H_redₙ(Sⁿ)`, is
determined by an orthonormal basis `b` indexed by `Fin (n + 1)`: the suspension isomorphisms are
taken at the last basis vector, then at the last remaining one on the equator, and so on, down to
the zero-sphere `{b 0, -b 0}` with generator `[-b 0] - [b 0]`.  The suspension isomorphism is
natural under linear isometries carrying one pole to the other, so a linear isometry carrying the
basis `b` to a basis `c` carries the generator determined by `b` to the generator determined by
`c`.

The generator depends on `b` only through its orientation.  A linear isometry negating `b 0` and
fixing the other basis vectors fixes the last one, so it commutes with the suspension isomorphisms
and acts by `-1`, as it swaps the two points of the zero-sphere `{b 0, -b 0}`.  Every reflection
has this form for a suitable basis, so it acts by `-1` on `H_redₙ(S)`; by the Cartan–Dieudonné
theorem every linear isometry is a product of reflections, so it acts by the sign of its
determinant.  Applied to the isometry carrying one orthonormal basis to another, this shows that
bases of the same orientation determine the same generator and bases of opposite orientations
determine opposite generators.  In particular the antipodal map acts by `(-1) ^ (n + 1)`.

Mathlib's `TopCat.sphere n` is the universe lift of the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`; through `TauCeti.diskBoundaryHomeomorph` it is homeomorphic to
the unit sphere of a Euclidean space of the same dimension in the lifted universe, so the same
computation applies to it, and the standard basis of that space gives its standard generator.

For the unit circle `S` of a two-dimensional real inner product space, the explicit form of the
Mayer–Vietoris sequence is recorded directly: the cover is by the two open arcs `S ∖ {p}` and
`S ∖ {-p}`, whose intersection `S ∖ {p, -p}` consists of two open arcs, the path components of any
of its points `x` and of `-x`.  The connecting morphism `H₁(S) ⟶ H₀(S ∖ {p, -p})` identifies
`H₁(S)` with one copy of the coefficient object and sends the resulting generator to `[-x] - [x]`.

Coefficients are an object `R` of an abelian category with coproducts.

## Main definitions and results

* `TauCeti.isZero_reducedSingularHomologyFunctor_sphere_compl_singleton`: the unit sphere minus a
  point is acyclic.
* `TauCeti.isIso_reducedMayerVietorisδ_sphere`: the reduced Mayer–Vietoris connecting morphism
  `Hₖ₊₁(S) ⟶ H_redₖ(S ∖ {p, -p})` of the cover of `S` by the complements of `p` and `-p` is an
  isomorphism.
* `TauCeti.reducedSingularHomologySphereSuccIso`: the isomorphism
  `H_redₖ₊₁(S) ≅ H_redₖ(S ∩ (ℝ ∙ p)ᗮ)`, given by that connecting morphism followed by the homotopy
  equivalence of `S ∖ {p, -p}` with the equator, and
  `TauCeti.reducedSingularHomologySphereSuccIso_hom_naturality`: its naturality under linear
  isometries.
* `TauCeti.reducedSingularHomologySphereIsoOfFinrankEq`: the unit spheres of two
  finite-dimensional real normed spaces of the same dimension have isomorphic reduced homology,
  which transports the computations below from inner product spaces to normed spaces.
* `TauCeti.reducedSingularHomologySphereZeroIso`: `H_red₀(S) ≅ R` for the zero-sphere, with
  generator `[-p] - [p]`.
* `TauCeti.singularHomologySphereOneIso` and
  `TauCeti.singularHomologySphereOneIso_inv_mayerVietorisδ`: `H₁(S) ≅ R` for the circle, whose
  generator the Mayer–Vietoris connecting morphism of the cover by `S ∖ {p}` and `S ∖ {-p}` sends
  to `[-x] - [x]` in the zeroth homology of `S ∖ {p, -p}`.
* `TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne`: for `finrank ℝ E = n + 1`, the
  reduced homology of the unit sphere of `E` vanishes in degrees `k ≠ n`.
  For the unit sphere `S³` of `ℝ⁴` in degrees `1` and `2` these are
  `TauCeti.isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four` and
  `TauCeti.isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four`.
  For the unit circle `Circle` of `ℂ` the unreduced homology vanishes in degrees `k ≥ 2`
  (`TauCeti.isZero_singularHomology_circle_of_two_le`).
* `TauCeti.reducedSingularHomologySphereIso`: the isomorphism `H_redₙ(S) ≅ R` determined by an
  orthonormal basis of `E` indexed by `Fin (n + 1)`, with the recursion
  `TauCeti.reducedSingularHomologySphereIso_succ` and the degree-zero generator
  `TauCeti.reducedSingularHomologySphereIso_inv_ι`.
* `TauCeti.reducedSingularHomologySphereIso_hom_naturality`: a linear isometry matching two
  orthonormal bases carries the generator determined by one to the generator determined by the
  other.
* `TauCeti.reducedSingularHomologyFunctor_map_reflection_unitSphereMap` and
  `TauCeti.reducedSingularHomologyFunctor_map_unitSphereMap`: a reflection acts on `H_redₙ(S)` by
  `-1`, and a linear isometry by the sign of its determinant.
* `TauCeti.reducedSingularHomologySphereIso_hom_eq_sign_det_smul`,
  `TauCeti.reducedSingularHomologySphereIso_eq_of_orientation_eq` and
  `TauCeti.reducedSingularHomologySphereIso_hom_eq_neg_of_orientation_ne`: the generator determined
  by an orthonormal basis depends only on its orientation, and reversing the orientation negates
  it.
* `TauCeti.reducedSingularHomologyFunctor_map_sphere_neg`: the antipodal map acts on `H_redₙ(S)`
  by `(-1) ^ (n + 1)`.
* `TauCeti.singularHomologyFunctor_map_sphere_neg` and
  `TauCeti.singularHomologyMap_sphere_neg_apply`: the antipodal map acts on the ordinary homology
  `Hₙ₊₁(S)` of the unit sphere of an `(n + 2)`-dimensional space by `(-1) ^ (n + 2)`.
* `TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne`,
  `TauCeti.reducedSingularHomologyTopCatSphereIso` and
  `TauCeti.reducedSingularHomologyFunctor_map_diskBoundaryNeg`: the same for Mathlib's
  `TopCat.sphere n`, with the standard generator determined by the standard basis, and the action
  of its antipodal map `TauCeti.diskBoundaryNeg`, and
  `TauCeti.reducedSingularHomologyFunctor_map_diskBoundaryMap`: an orthogonal map acts on the
  homology of `TopCat.sphere n` by the sign of its determinant.
* `TauCeti.singularHomology_topCatSphere_eq_smul_generator`: with coefficients in a ring, the top
  homology of `TopCat.sphere (m + 1)` is spanned by the standard generator.
* `TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne`: the ordinary homology of
  `TopCat.sphere n` vanishes in positive degrees other than `n`.
* `TauCeti.singularHomologyTopCatSphereGenerator` and
  `TauCeti.exists_eq_smul_singularHomologyTopCatSphereGenerator`: with coefficients in a ring `k`,
  the standard generator of `Hₙ₊₁(TopCat.sphere (n + 1); k)`, of which every class is a multiple.
* `ModuleCat.finrank_singularHomology_sphere`: with coefficients in a free module `M` of finite
  rank, `H_q(Sᵈ; M)` is free of rank `rank M` for `q = 0` and for `q = d` (of rank `2 rank M`
  when `d = q = 0`), and vanishes otherwise.
  `ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ` gives the same ranks for the unit
  sphere of a real normed space of dimension `d + 1`.
* `ContinuousMap.HomotopyEquiv.reducedSingularHomologySphereIso`,
  `ContinuousMap.HomotopyEquiv.isZero_reducedSingularHomology_of_sphere_of_ne`,
  `ContinuousMap.HomotopyEquiv.singularHomologySphereIso`, and
  `ContinuousMap.HomotopyEquiv.isZero_singularHomology_of_sphere_of_ne`: reduced and ordinary
  singular homology of a space homotopy equivalent to the unit sphere of a real normed space of
  dimension `n + 1` (in any universe).
* `TauCeti.bettiNumber_sphere` and `TauCeti.bettiNumber_compl_singleton`: over a ring with the
  strong rank condition, the unit sphere of a real normed space `E` of dimension `n + 1`, and the
  complement `E ∖ {y}` of a point in `E`, have Betti number `1` in degrees `0` and `n` (`2` in
  degree `0` when `n = 0`) and `0` in every other degree.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2, Example 2.46: the reduced Mayer–Vietoris sequence
  of a cover of `Sⁿ` by two contractible open sets meeting in a space homotopy equivalent to
  `Sⁿ⁻¹`, there neighbourhoods of the two hemispheres and here the complements of two antipodal
  points, and the resulting induction on dimension.  The computed groups are those of Section 2.1,
  Corollary 2.14.
* A. Hatcher, *Algebraic Topology*, Section 2.2, properties (e) and (f) of degree: a reflection of
  `Sⁿ` has degree `-1`, and the antipodal map has degree `(-1) ^ (n + 1)`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module

universe w v u

namespace TauCeti

-- Fix the scalar field when synthesizing torsion-freeness for the antipodal cover.
local instance {E : Type*} [AddCommGroup E] [Module ℝ E] : HasUniqueDiv E :=
  .of_isTorsionFree ℝ E

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

section Normed

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : sphere (0 : E) 1)

/-- **The Mayer–Vietoris isomorphism of a sphere.** The reduced Mayer–Vietoris connecting
morphism `Hₖ₊₁(S) ⟶ H_redₖ(S ∖ {p, -p})` of the cover of the unit sphere `S` by the complements of
`p` and `-p` is an isomorphism in every degree, since both complements are contractible. -/
theorem isIso_reducedMayerVietorisδ_sphere (k : ℕ) :
    IsIso (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) k) :=
  have := contractibleSpace_sphere_compl_singleton p
  have := contractibleSpace_sphere_compl_singleton (-p)
  inferInstance

/-- **The unit sphere minus a point is acyclic.** For a point `p` of the unit sphere of a real
normed space, the reduced homology of the complement of `p` vanishes in every degree, since that
complement is contractible. -/
theorem isZero_reducedSingularHomologyFunctor_sphere_compl_singleton (k : ℕ) :
    IsZero ((reducedSingularHomologyFunctor R k).obj
      (TopCat.of ↥({p}ᶜ : Set (sphere (0 : E) 1)))) :=
  have := contractibleSpace_sphere_compl_singleton p
  isZero_reducedSingularHomologyFunctor_of_contractibleSpace R _ k

/-- **Reduced homology of the zero-sphere.**  For a point `p` of the unit sphere of a
one-dimensional real normed space, the reduced homology of the sphere in degree zero is one copy
of the coefficient object, generated by the class `[-p] - [p]`
(`TauCeti.reducedSingularHomologySphereZeroIso_inv_ι`). -/
def reducedSingularHomologySphereZeroIso (h : finrank ℝ E = 1) (p : sphere (0 : E) 1) :
    (reducedSingularHomologyFunctor R 0).obj (TopCat.of (sphere (0 : E) 1)) ≅ R :=
  haveI := zerothHomotopySphereUnique h p
  reducedSingularHomology₀Iso R (X := TopCat.of (sphere (0 : E) 1)) p ≪≫ coproductUniqueIso _

/-- The unit spheres of two finite-dimensional real normed spaces of the same dimension have
isomorphic reduced homology, through the homeomorphism `TauCeti.sphereHomeomorphOfFinrankEq`.
This transports the computations of this file from inner product spaces to normed spaces. -/
def reducedSingularHomologySphereIsoOfFinrankEq [FiniteDimensional ℝ E] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : finrank ℝ E = finrank ℝ F) (k : ℕ) :
    (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : F) 1)) :=
  (reducedSingularHomologyFunctor R k).mapIso (TopCat.isoOfHomeo (sphereHomeomorphOfFinrankEq hEF))

end Normed

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)

-- `reducedSingularHomologySuccIso` targets `singularHomologyFunctor`, while the
-- Mayer–Vietoris connecting morphism starts at `TopCat.toSSet` homology. Ordinary
-- singular homology is defined using `TopCat.toSSet`
-- (`singularHomologyFunctor_obj_obj_eq_toSSet_homology`), so its `eqToIso` is the identity
-- after reduction.
/-- **The suspension isomorphism for the homology of spheres.** For a point `p` of the unit
sphere `S` of a real inner product space `E`, the reduced homology of `S` in degree `k + 1` is
isomorphic to the reduced homology in degree `k` of the equator, the unit sphere of
`(ℝ ∙ p)ᗮ`. It is the Mayer–Vietoris connecting morphism of the cover of `S` by the complements of
`p` and `-p`, followed by the homotopy equivalence `TauCeti.equatorHomotopyEquiv` of
`S ∖ {p, -p}` with the equator. -/
def reducedSingularHomologySphereSuccIso (k : ℕ) :
    (reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) :=
  -- `TauCeti.isIso_reducedMayerVietorisδ_sphere` is a theorem rather than an instance, so it is
  -- supplied to `asIso` explicitly.
  (reducedSingularHomologySuccIso R k).app _ ≪≫
    eqToIso (singularHomologyFunctor_obj_obj_eq_toSSet_homology R (k + 1) _) ≪≫
    @asIso _ _ _ _ (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) k)
      (isIso_reducedMayerVietorisδ_sphere R p k) ≪≫
    (equatorHomotopyEquiv p).reducedSingularHomologyIso R k

section Circle

variable {p} (hE : finrank ℝ E = 2) {x : sphere (0 : E) 1}
  (hx : x ∈ ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)))

end Circle

section Dimension

/-- The recursion behind `TauCeti.reducedSingularHomologySphereIso`, with the space as an explicit
argument so that it can vary along the induction on the dimension. -/
private def reducedSingularHomologySphereIsoAux :
    (n : ℕ) → (E : Type w) → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] →
      OrthonormalBasis (Fin (n + 1)) ℝ E →
      ((reducedSingularHomologyFunctor R n).obj (TopCat.of (sphere (0 : E) 1)) ≅ R)
  | 0, _, _, _, b =>
    reducedSingularHomologySphereZeroIso R (by simp [finrank_eq_card_basis b.toBasis])
      ⟨b 0, by simp⟩
  | n + 1, _, _, _, b =>
    reducedSingularHomologySphereSuccIso R ⟨b (Fin.last _), by simp⟩ n ≪≫
      reducedSingularHomologySphereIsoAux n _ b.orthogonalLast

/-- **The reduced homology of a sphere in its dimension.**  An orthonormal basis `b` of a real
inner product space `E`, indexed by `Fin (n + 1)`, determines an isomorphism between the reduced
singular homology of the unit sphere of `E` in degree `n` and one copy of the coefficient object,
that is, a generator of `H_redₙ(Sⁿ)`.

In degree zero the sphere is `{b 0, -b 0}` and the generator is the class `[-b 0] - [b 0]`
(`TauCeti.reducedSingularHomologySphereIso_inv_ι`).  In positive degree the isomorphism is the
suspension isomorphism `TauCeti.reducedSingularHomologySphereSuccIso` at the last basis vector,
followed by the isomorphism for the equator determined by the remaining basis vectors
`b.orthogonalLast` (`TauCeti.reducedSingularHomologySphereIso_succ`).  Linear isometries matching
two bases carry one generator to the other
(`TauCeti.reducedSingularHomologySphereIso_hom_naturality`). -/
def reducedSingularHomologySphereIso {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E) :
    (reducedSingularHomologyFunctor R n).obj (TopCat.of (sphere (0 : E) 1)) ≅ R :=
  reducedSingularHomologySphereIsoAux R n E b

end Dimension

section Orientation

end Orientation

section TopCatSphere

end TopCatSphere

section TopCatSphereGenerator

variable (k : Type w) [Ring k]

end TopCatSphereGenerator

end TauCeti

namespace TauCeti

section ThreeSphere

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

end ThreeSphere

section UnitCircle

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

end UnitCircle

end TauCeti

namespace ModuleCat

open TauCeti AlgebraicTopology

section Free

variable {k : Type w} [Ring k] (M : ModuleCat.{w} k)

end Free

end ModuleCat

namespace ContinuousMap.HomotopyEquiv

open scoped ContinuousMap

variable {X : Type w} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

end ContinuousMap.HomotopyEquiv

namespace TauCeti

section BettiNumber

variable (k : Type w) [Ring k] [StrongRankCondition k] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {n : ℕ}

end BettiNumber

end TauCeti
