module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGauge
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneRoot
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Phase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Germ

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix Filter Topology Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def onePrincipal {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) : Mat :=
  oneModel (gapPhase C j) z * outer C j z

theorem onePrincipal_analytic {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    AnalyticAt ℂ (onePrincipal C j) z := by
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  exact ((oneModel_holo (gapPhase C j)).analyticAt (hopen.mem_nhds hz)).mul (ContourProof.outer_analyticAt C j hz)

theorem onePrincipal_germ {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9)
    (hI : I = 5 ∨ I = 6) {x : ℝ} (hx : x ∈ C.interval I)
    (hm : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ A : ℂ → Mat, AnalyticAt ℂ A (x : ℂ) ∧ IsUnit (A x) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → onePrincipal C j z = A z) ∧
      (z.im < 0 → onePrincipal C j z * oneRawCore I = A z) := by
  choose G hG hval htrace using (fun a : Fin 4 => ContourProof.primitive_germ C hx hm h0 h1 a)
  obtain ⟨q, hq, hq0, hqu, hqd⟩ := one_root_germ C I hI hx hm h1
  have hk : gapPhase C j ≠ 0 := by simp [gapPhase, Complex.exp_ne_zero]
  refine ⟨fun z => oneUpper (gapPhase C j) (q z) * zeroGauge C G j z,
    (oneUpper_analytic _ hq).mul (zeroGauge_analytic C G j hG),
    (oneUpper_unit hk hq0).mul (zeroGauge_unit C G j x), ?_⟩
  have hU : ∀ᶠ z in 𝓝 (x : ℂ), ∀ a, 0 ≤ z.im → G a z = C.g a z := by
    rw [Filter.eventually_all]; exact htrace
  have hstar : Tendsto (star : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa using continuous_star.tendsto (x : ℂ)
  filter_upwards [hU, hstar.eventually hU, one_gauge_germ C j I hI hx G hG htrace]
    with z hzU hzD hzCore
  constructor
  · intro him
    have hqz : Beta.sq z = q z := hqu z him
    have hO := zeroGauge_eq_outer_upper C G j him.le (fun a => (hzU a him.le).symm)
    simp only [onePrincipal, oneModel, if_pos him.le, hqz, ← hO]
  · intro him
    have hO : outer C j z = zeroGauge C (fun a w => star (G a (star w))) j z := by
      unfold outer zeroGauge
      congr 1
      funext a
      simp only [phase, if_neg (not_le_of_gt him)]
      rw [hzD a (by simpa using neg_nonneg.mpr him.le)]
    have hchar : oneLower (gapPhase C j) (Beta.sq z) * oneModelCore (gapPhase C j) I =
        oneUpper (gapPhase C j) (q z) := by
      rw [hqd z him]
      rcases hI with rfl | rfl
      · simpa [oneModelCore] using one_left_character hk (q z)
      · simpa [oneModelCore] using one_right_character hk (q z)
    simp only [onePrincipal, oneModel, if_neg (not_le_of_gt him)]
    rw [hO, Matrix.mul_assoc, hzCore, ← Matrix.mul_assoc, hchar]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
