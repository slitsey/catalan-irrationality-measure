module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BranchDensity
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ExteriorDensity
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.GlobalJumpLocal

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter Topology

theorem rowMass_outerReal (p : Tuple) (t k : ℂ) (e : ℤ) {u : ℝ} (hu : 1 < u) :
    rowMass p t k e (outerReal u) = analyticMass p e (-t / 4) (outerReal u : ℂ) := by
  have ho := outerReal_gt_one hu
  rw [analyticMass_ofReal_positive p e (-t / 4) (le_trans zero_le_one ho.le)]
  unfold rowMass weight
  rw [if_neg (not_lt_of_ge (le_trans zero_le_one ho.le)), if_neg (not_lt_of_ge ho.le)]

theorem rowMass_innerReal (p : Tuple) (t k : ℂ) (e : ℤ) {u : ℝ} (hu : 1 < u) :
    rowMass p t k e (innerReal u) = analyticMass p e (-(t * k) / 4) (innerReal u : ℂ) := by
  have hi := innerReal_mem hu
  rw [analyticMass_ofReal_positive p e (-(t * k) / 4) hi.1.le]
  unfold rowMass weight
  rw [if_neg (not_lt_of_ge hi.1.le), if_pos hi.2]

theorem branchDensity_eq_pushforward (p : Tuple) (t k : ℂ) (e : ℤ)
    {u : ℝ} (hu : 1 < u) :
    branchDensity p e (-t / 4) (-(t * k) / 4) (u : ℂ) =
      positivePushforward (rowMass p t k e) u := by
  have ho : (u : ℂ) + complexRoot (u : ℂ) = (outerReal u : ℂ) := by
    simp [complexRoot_ofReal hu, outerReal]
  have hi : (u : ℂ) - complexRoot (u : ℂ) = (innerReal u : ℂ) := by
    simp [complexRoot_ofReal hu, innerReal]
  unfold branchDensity positivePushforward
  rw [ho, hi, complexRoot_ofReal hu, rowMass_outerReal p t k e hu,
    rowMass_innerReal p t k e hu]
  simp only [Complex.real_smul, Complex.ofReal_div]

theorem rowCauchy_positive_jump {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {x : ℝ} (hx : 1 < x) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → rowCauchy p t k e z = F z) ∧
      (z.im < 0 → rowCauchy p t k e z +
        2 * Real.pi * Complex.I * branchDensity p e (-t / 4) (-(t * k) / 4) z = F z) := by
  have hm := integrable_rowMass hp t k e he he'
  have hmatch : ∀ᶠ s : ℝ in 𝓝 x, exteriorDensity (rowMass p t k e) s =
      branchDensity p e (-t / 4) (-(t * k) / 4) (s : ℂ) := by
    filter_upwards [isOpen_Ioi.eventually_mem hx] with s hs
    have hn : s ∉ Iio (-1 : ℝ) := by
      have hs' : 1 < s := hs
      change ¬s < -1
      linarith
    simp only [exteriorDensity, indicator_of_mem hs, indicator_of_notMem hn, add_zero]
    exact (branchDensity_eq_pushforward p t k e hs).symm
  obtain ⟨F, hF, hj⟩ := cauchy_jump (integrable_exteriorDensity hm)
    (analyticAt_branchDensity p e (-t / 4) (-(t * k) / 4) hx) hmatch
  refine ⟨F, hF, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have hh := (hj z).1 hz
    rw [cauchy_exteriorDensity hm (ne_of_gt hz)] at hh
    exact hh
  · have hh := (hj z).2 hz
    rw [cauchy_exteriorDensity hm (ne_of_lt hz)] at hh
    exact hh

#print axioms rowCauchy_positive_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
