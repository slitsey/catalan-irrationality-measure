module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScaledFormula

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology
open scoped Matrix.Norms.Operator

/-- At fixed size the edge block has bounded first column and second inverse row; the other two orders are inverse roots. -/
theorem scaledEdge_orders {w : ℂ → ℂ} {e m : ℂ} (hw : ContinuousAt w e) (hwe : w e = 0) (hm : m ≠ 0) :
    ∀ᶠ z in 𝓝 e, w z ≠ 0 →
      (∀ r : Fin 2, ‖scaledEdge m (w z) r 0‖ ≤ 2 ∧
        ‖scaledEdge m (w z) r 1‖ ≤ 2 * ‖w z‖⁻¹) ∧
      (∀ a : Fin 2, ‖(scaledEdge m (w z))⁻¹ 0 a‖ ≤ 2 * ‖w z‖⁻¹ ∧
        ‖(scaledEdge m (w z))⁻¹ 1 a‖ ≤ 2) := by
  have hce : ContinuousAt (fun z => Complex.cosh (2 * (m * w z))) e := by fun_prop
  have hee : ContinuousAt (fun z => Complex.exp (-(2 * (m * w z)))) e := by fun_prop
  have hse : ContinuousAt (fun z => Complex.sinh (2 * (m * w z))) e := by fun_prop
  have hcw : ∀ᶠ z in 𝓝 e, ‖w z‖ < 1 := hw.norm.tendsto.eventually (gt_mem_nhds (by simp [hwe]))
  have hcc : ∀ᶠ z in 𝓝 e, ‖Complex.cosh (2 * (m * w z))‖ < 2 :=
    hce.norm.tendsto.eventually (gt_mem_nhds (by simp [hwe]))
  have hcexp : ∀ᶠ z in 𝓝 e, ‖Complex.exp (-(2 * (m * w z)))‖ < 2 :=
    hee.norm.tendsto.eventually (gt_mem_nhds (by simp [hwe]))
  have hcs : ∀ᶠ z in 𝓝 e, ‖Complex.sinh (2 * (m * w z))‖ < 1 :=
    hse.norm.tendsto.eventually (gt_mem_nhds (by simp [hwe]))
  filter_upwards [hcw, hcc, hcexp, hcs] with z hzw hzc hze hzs
  intro hz0
  have hp : 0 < ‖w z‖ := norm_pos_iff.mpr hz0
  have hi : 1 ≤ ‖w z‖⁻¹ := by
    simpa using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) hp).mpr hzw.le
  have heinv : ‖Complex.exp (-(2 * (m * w z))) / w z‖ ≤ 2 * ‖w z‖⁻¹ := by
    simpa only [norm_div, div_eq_mul_inv, norm_mul, norm_inv] using mul_le_mul_of_nonneg_right hze.le (inv_nonneg.mpr hp.le)
  have hexp : ‖Complex.exp (-(2 * (m * w z)))‖ ≤ 2 * ‖w z‖⁻¹ :=
    hze.le.trans (by nlinarith)
  have hws : ‖w z * Complex.sinh (2 * (m * w z))‖ ≤ 2 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (w z), norm_nonneg (Complex.sinh (2 * (m * w z)))]
  constructor
  · intro r
    fin_cases r <;> simp only [scaledEdge_formula hm hz0, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact ⟨hzc.le, heinv⟩
    · change ‖w z * Complex.sinh (2 * (m * w z))‖ ≤ 2 ∧
        ‖-Complex.exp (-(2 * (m * w z)))‖ ≤ 2 * ‖w z‖⁻¹
      simpa only [norm_neg] using And.intro hws hexp
  · intro a
    fin_cases a <;> simp only [scaledEdge_inverse hm hz0, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact ⟨hexp, hws⟩
    · change ‖Complex.exp (-(2 * (m * w z))) / w z‖ ≤ 2 * ‖w z‖⁻¹ ∧
        ‖-Complex.cosh (2 * (m * w z))‖ ≤ 2
      simpa only [norm_neg] using And.intro heinv hzc.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

