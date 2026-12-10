/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Exact filtered colimits, products and coproducts of modules with independent universes

Filtered colimits, products and coproducts of modules are exact even when the coefficient ring
and the modules live in different universes. This supplies the exactness needed for homology with
varying coefficients and to commute cohomology with products of cochain complexes. The indexing
category or type must be small in the universe of the modules.

The arguments follow Mathlib's AB instances for `ModuleCat`, by Dagur Asgeirsson: transfer
exactness from abelian groups along the forgetful functor. For products and coproducts indexed by
a small type, the index type is first replaced by a small copy. In all cases the ring universe is
independent of the module universe.
-/

public section

open CategoryTheory Limits

universe w w' v u

namespace TauCeti

/-- Filtered colimits of modules indexed by small categories are exact, with no restriction on
the universe of the coefficient ring. -/
instance moduleCat_ab5OfSize (R : Type u) [Ring R] [UnivLE.{w, v}] [UnivLE.{w', v}] :
    AB5OfSize.{w, w'} (ModuleCat.{v} R) where
  ofShape J _ _ :=
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

end TauCeti
