module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

import CatalanCore.Uniform.Root.G239.Decay

public section

/-!
Proof of the statement in `ChallengeCatalan.lean`: the bound of
`CatalanCore.Uniform.Root.G239.catalan_measure`, where `OAI.InternalCatalan.catalan` is defined
as the same series.
-/

namespace CatalanBelow239

theorem catalan_irrationalityMeasure :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ a : ℤ,
      (b : ℝ) ^ (-(238.9791 : ℝ)) <
        |(∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) - a / b| :=
  CatalanCore.Uniform.Root.G239.catalan_measure

#print axioms catalan_irrationalityMeasure

end CatalanBelow239
