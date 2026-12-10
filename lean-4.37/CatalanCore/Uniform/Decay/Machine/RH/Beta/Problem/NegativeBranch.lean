module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BranchMatch

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter Topology

noncomputable def negativeBranchDensity (p : Tuple) (e : ℤ) (u : ℂ) : ℂ :=
  branchIntegralDensity (fun z => analyticMass p e (-1 / 2) (-z))
    (fun z => analyticMass p e (-1 / 2) (-z)) (-u)

theorem analyticAt_negativeBranchDensity (p : Tuple) (e : ℤ) {u : ℝ} (hu : u < -1) :
    AnalyticAt ℂ (negativeBranchDensity p e) (u : ℂ) := by
  have hu' : 1 < -u := by linarith
  have ho := outerReal_gt_one hu'
  have hi := innerReal_mem hu'
  have hmo : AnalyticAt ℂ (fun z : ℂ => analyticMass p e (-1 / 2) (-z)) (outerReal (-u) : ℂ) := by
    have hm := analyticAt_analyticMass_ofReal p e (-1 / 2)
      (neg_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ho)))
    rw [Complex.ofReal_neg] at hm
    exact hm.comp (f := fun z : ℂ => -z) analyticAt_id.neg
  have hmi : AnalyticAt ℂ (fun z : ℂ => analyticMass p e (-1 / 2) (-z)) (innerReal (-u) : ℂ) := by
    have hm := analyticAt_analyticMass_ofReal p e (-1 / 2) (neg_ne_zero.mpr hi.1.ne')
    rw [Complex.ofReal_neg] at hm
    exact hm.comp (f := fun z : ℂ => -z) analyticAt_id.neg
  have hh := analyticAt_branchIntegralDensity hu' hmo hmi
  rw [Complex.ofReal_neg] at hh
  exact hh.comp (f := fun z : ℂ => -z) analyticAt_id.neg

theorem rowMass_negative (p : Tuple) (t k : ℂ) (e : ℤ) {z : ℝ} (hz : z < 0) :
    rowMass p t k e z = analyticMass p e (-1 / 2) (z : ℂ) := by
  rw [analyticMass_ofReal_negative p e (-1 / 2) hz.le]
  unfold rowMass weight
  rw [if_pos hz]
  congr 1
  norm_num

theorem negativeBranchDensity_eq_pushforward (p : Tuple) (t k : ℂ) (e : ℤ)
    {u : ℝ} (hu : u < -1) :
    negativeBranchDensity p e (u : ℂ) =
      positivePushforward (fun z => rowMass p t k e (-z)) (-u) := by
  have hu' : 1 < -u := by linarith
  have ho : ((-u : ℝ) : ℂ) + complexRoot ((-u : ℝ) : ℂ) = (outerReal (-u) : ℂ) := by
    rw [complexRoot_ofReal hu']
    simp only [outerReal, Complex.ofReal_add]
  have hi : ((-u : ℝ) : ℂ) - complexRoot ((-u : ℝ) : ℂ) = (innerReal (-u) : ℂ) := by
    rw [complexRoot_ofReal hu']
    simp only [innerReal, Complex.ofReal_sub]
  unfold negativeBranchDensity branchIntegralDensity positivePushforward
  rw [← Complex.ofReal_neg, ho, hi, complexRoot_ofReal hu']
  dsimp only
  rw [
    rowMass_negative p t k e (neg_neg_of_pos (lt_trans zero_lt_one (outerReal_gt_one hu'))),
    rowMass_negative p t k e (neg_neg_of_pos (innerReal_mem hu').1)]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg]

theorem rowCauchy_negative_jump {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {x : ℝ} (hx : x < -1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → rowCauchy p t k e z = F z) ∧
      (z.im < 0 → rowCauchy p t k e z +
        2 * Real.pi * Complex.I * negativeBranchDensity p e z = F z) := by
  have hm := integrable_rowMass hp t k e he he'
  have hmatch : ∀ᶠ s : ℝ in 𝓝 x, exteriorDensity (rowMass p t k e) s =
      negativeBranchDensity p e (s : ℂ) := by
    filter_upwards [isOpen_Iio.eventually_mem hx] with s hs
    have hn : s ∉ Ioi (1 : ℝ) := by
      have hs' : s < -1 := hs
      change ¬1 < s
      linarith
    simp only [exteriorDensity, indicator_of_notMem hn, indicator_of_mem hs, zero_add]
    exact (negativeBranchDensity_eq_pushforward p t k e hs).symm
  obtain ⟨F, hF, hj⟩ := cauchy_jump (integrable_exteriorDensity hm)
    (analyticAt_negativeBranchDensity p e hx) hmatch
  refine ⟨F, hF, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have hh := (hj z).1 hz
    rw [cauchy_exteriorDensity hm (ne_of_gt hz)] at hh
    exact hh
  · have hh := (hj z).2 hz
    rw [cauchy_exteriorDensity hm (ne_of_lt hz)] at hh
    exact hh

#print axioms rowCauchy_negative_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
