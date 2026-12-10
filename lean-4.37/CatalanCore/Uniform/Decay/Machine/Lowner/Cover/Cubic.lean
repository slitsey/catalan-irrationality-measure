module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Tip

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

theorem zPrime_differentiable (η : ℝ) {w : ℂ} (hw : w ∈ upper) :
    DifferentiableAt ℂ (zPrime η) w := by
  change DifferentiableAt ℂ (fun v : ℂ => ((η/2 : ℝ) : ℂ) * (1 + (v⁻¹)^2)) w
  have hw0 := upper_ne_zero hw
  fun_prop (disch := assumption)

theorem hasDerivAt_zPrime_I (η : ℝ) : HasDerivAt (zPrime η) (-(η : ℂ)*I) I := by
  change HasDerivAt (fun v : ℂ => ((η/2 : ℝ) : ℂ) * (1 + (v⁻¹)^2)) _ I
  convert ((((hasDerivAt_id I).inv Complex.I_ne_zero).pow 2).const_add 1).const_mul
    ((η/2 : ℝ) : ℂ) using 1 <;> simp [Pi.inv_apply] <;> push_cast <;> ring

theorem zPrime_order_I {η : ℝ} (hη : 0 < η) : analyticOrderAt (zPrime η) I = 1 := by
  have hd : DifferentiableOn ℂ (zPrime η) upper :=
    fun w hw => (zPrime_differentiable η hw).differentiableWithinAt
  apply (hd.analyticAt (upper_open.mem_nhds I_mem_upper)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (zPrime_I η)
  rw [(hasDerivAt_zPrime_I η).deriv]
  exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ne_of_gt hη)) Complex.I_ne_zero

namespace Data

/-- The concrete differential of the marked phase on the cover. -/
noncomputable def differential (d : Data) (Θ : ℂ → ℂ) (w : ℂ) : ℂ := Θ w * zPrime d.η w

noncomputable def potential (d : Data) (Θ : ℂ → ℂ) : ℂ → ℂ := primitive (d.differential Θ)

theorem differential_differentiable (d : Data) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) : DifferentiableOn ℂ (d.differential Θ) upper := by
  intro w hw
  exact ((hΘ.differentiableAt (upper_open.mem_nhds hw)).mul
    (zPrime_differentiable d.η hw)).differentiableWithinAt

theorem potential_hasDerivAt (d : Data) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    {w : ℂ} (hw : w ∈ upper) : HasDerivAt (d.potential Θ) (Θ w * zPrime d.η w) w :=
  hasDerivAt_primitive (d.differential_differentiable hΘ) hw

theorem potential_analyticAt (d : Data) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    {w : ℂ} (hw : w ∈ upper) : AnalyticAt ℂ (d.potential Θ) w :=
  primitive_analyticAt (d.differential_differentiable hΘ) hw

@[simp] theorem potential_I (d : Data) (Θ : ℂ → ℂ) : d.potential Θ I = 0 := primitive_I _

theorem potential_odd (d : Data) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hodd : ∀ w ∈ upper, Θ (deck w) = -Θ w) :
    ∀ w ∈ upper, d.potential Θ (deck w) = -d.potential Θ w := by
  apply primitive_odd (d.differential_differentiable hΘ)
  intro w hw
  simp only [differential, hodd w hw]
  rw [mul_assoc, zPrime_deck_chain d.η hw]
  ring

/-- The marked primitive has exact cubic order at the simple nonreal tip. -/
theorem potential_order_I (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hzero : Θ I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) :
    analyticOrderAt (d.potential Θ) I = 3 := by
  have ha := d.potential_analyticAt hΘ I_mem_upper
  apply (analyticOrderAt_deriv_eq_iff ha (d.potential_I Θ) (n := 2)).mpr
  have he : deriv (d.potential Θ) =ᶠ[𝓝 I] d.differential Θ := by
    filter_upwards [upper_open.mem_nhds I_mem_upper] with w hw
    exact (d.potential_hasDerivAt hΘ hw).deriv
  rw [analyticOrderAt_congr he]
  change analyticOrderAt (fun w => Θ w * zPrime d.η w) I = 2
  have hm := analyticOrderAt_mul (hΘ.analyticAt (upper_open.mem_nhds I_mem_upper))
    (DifferentiableOn.analyticAt (fun w hw => (zPrime_differentiable d.η hw).differentiableWithinAt) (upper_open.mem_nhds I_mem_upper))
  simp only [Pi.mul_def] at hm
  rw [hm, d.phase_order_I h hΘ hzero hexp, zPrime_order_I h.η_pos]
  norm_num

#print axioms potential_odd
#print axioms potential_order_I

end Data

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux


