module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OnePrincipal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OffRealFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneModelType
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OuterBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.MatrixQuotient

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem oneModel_one (z : ℂ) : oneModel 1 z = oneBase (Beta.sq z) := by
  have hd : diagonal (![1, 1, 1, 1] : Fin 4 → ℂ) = (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  simp only [oneModel, oneUpper, oneLower, inv_one, one_pow, hd, Matrix.mul_one, ite_self]

noncomputable def oneRawGauge {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) : Mat :=
  onePrincipal C j z * (oneBase (Beta.sq z))⁻¹

theorem oneRawGauge_analytic {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    AnalyticAt ℂ (oneRawGauge C j) z :=
  (onePrincipal_analytic C j hz).mul (analyticAt_matrix_inv
    (oneBase_analytic (ContourProof.sq_analyticAt_nonreal hz)) (oneBase_unit (Beta.sq_ne_zero_offReal hz)))

theorem oneRawGauge_real_germ {P : Parameters} (C : Curve P) (j : ℕ) {ρ : ℝ}
    (hL : ρ < 1 - C.s₂) (hR : ρ < C.m₁ - 1) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (1 : ℂ) ρ) (hx1 : x ≠ 1) :
    ∃ H : ℂ → Mat, AnalyticAt ℂ H (x : ℂ) ∧
      ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → oneRawGauge C j z = H z := by
  have ha : |x - 1| < ρ := by
    have hh : ‖(x : ℂ) - 1‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hx
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ha
  have hxL : C.s₂ < x := by linarith
  have hxR : x < C.m₁ := by linarith
  have ho := C.order
  have hx0 : 0 < x := by linarith [ho.2.2.2.1, ho.2.2.2.2.1]
  have hm : x ≠ -1 := by linarith
  have h0 : x ≠ 0 := ne_of_gt hx0
  have hIx : ∃ I : Fin 9, (I = 5 ∨ I = 6) ∧ x ∈ C.interval I := by
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · exact ⟨5, Or.inl rfl, hxL, hlt⟩
    · exact ⟨6, Or.inr rfl, hgt, hxR⟩
  obtain ⟨I, hI, hIx⟩ := hIx
  obtain ⟨Q, hQ, hQu, heQ⟩ := onePrincipal_germ C j I hI hIx hm h0 hx1
  obtain ⟨B, hB, hBu, heB⟩ := oneBase_germ C I hI hIx hm hx1
  apply matrix_quotient_boundary_germ hB hBu hQ
    (J := fun _ => oneRawCore I)
  · exact Eventually.of_forall (fun z hz => oneBase_unit (Beta.sq_ne_zero_offReal hz))
  · exact Eventually.of_forall (fun z => by simpa only [oneRawCore] using heB z)
  · exact heQ

theorem oneRawGauge_subpole {P : Parameters} (C : Curve P) (j : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 → ‖(z - 1) • oneRawGauge C j z‖ ≤ ε := by
  obtain ⟨c, hc, hO⟩ := outer_exponential_bound_near_real C 1
  let B : ℝ := 4 * Real.exp (c * j)
  have hB : 0 < B := by dsimp [B]; positivity
  intro ε hε
  filter_upwards [hO, oneModel_bounded_near_one,
    oneModel_inverse_subpole (ε / B) (div_pos hε hB)] with z hzO hzM hzB him
  have hbase : ‖(z - 1) • (oneBase (Beta.sq z))⁻¹‖ ≤ ε / B := by
    simpa only [oneModel_one] using hzB him 1 (by norm_num : ‖(1 : ℂ)‖ = 1)
  have hQ : ‖onePrincipal C j z‖ ≤ B := by
    exact (norm_mul_le _ _).trans (mul_le_mul (hzM _ (gapPhase_norm C j)) (hzO j).1
      (norm_nonneg _) (by norm_num))
  unfold oneRawGauge
  rw [← Matrix.mul_smul]
  calc
    _ ≤ ‖onePrincipal C j z‖ * ‖(z - 1) • (oneBase (Beta.sq z))⁻¹‖ := norm_mul_le _ _
    _ ≤ B * (ε / B) := mul_le_mul hQ hbase (norm_nonneg _) hB.le
    _ = ε := mul_div_cancel₀ ε hB.ne'

/-- The principal gauge extends holomorphically through the marked point. -/
theorem one_principal_gauge_extension {P : Parameters} (C : Curve P) (j : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hL : ρ < 1 - C.s₂) (hR : ρ < C.m₁ - 1) :
    ∃ H : ℂ → Mat, DifferentiableOn ℂ H (ball (1 : ℂ) ρ) ∧
      ∀ z ∈ ball (1 : ℂ) ρ, z.im ≠ 0 → H z = oneRawGauge C j z := by
  apply subpole_matrix_germ_extension isOpen_ball (mem_ball_self hρ) (by norm_num)
    (hb := oneRawGauge_subpole C j)
  intro z hz
  by_cases him : z.im ≠ 0
  · exact ⟨oneRawGauge C j, oneRawGauge_analytic C j him, Eventually.of_forall (fun _ _ => rfl)⟩
  · have hzR : z = (z.re : ℂ) := by apply Complex.ext <;> simp [not_ne_iff.mp him]
    have hz' : (z.re : ℂ) ∈ ball (1 : ℂ) ρ := by rw [← hzR]; exact hz.1
    have hne : z.re ≠ 1 := by
      intro hh
      apply hz.2
      rw [hzR, hh]
      simp
    obtain ⟨H, hH, he⟩ := oneRawGauge_real_germ C j hL hR hz' hne
    exact ⟨H, by simpa only [← hzR] using hH, by simpa only [← hzR] using he⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
