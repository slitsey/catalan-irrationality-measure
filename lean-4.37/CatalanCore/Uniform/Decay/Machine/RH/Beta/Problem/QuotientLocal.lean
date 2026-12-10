module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.MassQuotient
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BranchDensity
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PiecewiseLocal

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set

noncomputable def quotientTuple (p : Tuple) : Tuple := {p with C := p.C + 1, h := p.h - 1}

theorem quotientTuple_C {p : Tuple} (hp : p.Adm) :
    (quotientTuple p).C.toNat = p.C.toNat + 1 := by
  rcases hp with ⟨_, _, _, _, _, _, _⟩
  unfold quotientTuple
  dsimp only
  omega

theorem quotientTuple_h {p : Tuple} (hp : p.Adm) :
    (quotientTuple p).h.toNat = p.h.toNat - 1 := by
  rcases hp with ⟨_, _, _, _, _, _, _⟩
  unfold quotientTuple
  dsimp only
  omega

theorem quotientMass_eq_analytic {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    {s : ℝ} (hs : 0 ≤ s) :
    quotientMass p t k e s =
      analyticMass (quotientTuple p) (e - 1) (weight t k s / 2) (s : ℂ) := by
  rw [analyticMass_ofReal_positive _ _ _ hs, quotientTuple_C hp, quotientTuple_h hp]
  unfold quotientMass
  push_cast
  ring

theorem tendsto_mul_cauchy_quotientMass {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Tendsto (fun z : ℂ => (z - 1) * cauchy (quotientMass p t k e) z)
      (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  let f₁ : ℂ → ℂ := analyticMass (quotientTuple p) (e - 1) (-(t * k) / 8)
  let f₂ : ℂ → ℂ := analyticMass (quotientTuple p) (e - 1) (-t / 8)
  have hf₁ : AnalyticAt ℂ f₁ 1 :=
    analyticAt_analyticMass_ofReal _ _ _ (by norm_num : (1 : ℝ) ≠ 0)
  have hf₂ : AnalyticAt ℂ f₂ 1 :=
    analyticAt_analyticMass_ofReal _ _ _ (by norm_num : (1 : ℝ) ≠ 0)
  apply tendsto_mul_cauchy_piecewise_of_germs (integrable_quotientMass hp t k e he (by omega)) hf₁ hf₂
  filter_upwards [isOpen_Ioi.eventually_mem (show (0 : ℝ) < 1 by norm_num)] with s hs
  have hs' : 0 < s := hs
  constructor
  · intro hs1
    rw [quotientMass_eq_analytic hp t k e hs'.le]
    unfold f₁ weight
    rw [if_neg (not_lt_of_ge hs'.le), if_pos hs1]
    congr 1
    ring
  · intro hs1
    rw [quotientMass_eq_analytic hp t k e hs'.le]
    unfold f₂ weight
    rw [if_neg (not_lt_of_ge hs'.le), if_neg (not_lt_of_ge hs1.le)]
    congr 1
    ring

#print axioms tendsto_mul_cauchy_quotientMass

end CatalanCore.Uniform.Decay.Machine.RH.Beta
