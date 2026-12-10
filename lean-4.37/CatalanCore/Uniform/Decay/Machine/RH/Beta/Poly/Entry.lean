module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Det

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter

/-- The piecewise constant weight preserves integrability. -/
theorem integrable_poly_weight_mul {f : ℝ → ℂ} (hf : Integrable f) (t k : ℂ) :
    Integrable (fun z => weight t k z * f z) := by
  have hm : AEStronglyMeasurable (weight t k) := by
    have hh : Measurable (weight t k) := by
      unfold weight
      exact measurable_const.ite measurableSet_Iio (measurable_const.ite measurableSet_Iio measurable_const)
    exact hh.aestronglyMeasurable
  apply hf.bdd_mul hm (c := max ‖(1 / 2 : ℂ)‖ (max ‖-(t * k) / 4‖ ‖-t / 4‖))
  apply Eventually.of_forall
  intro z
  unfold weight
  split_ifs
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Linearity in the two multipliers, with integrability checked explicitly. -/
theorem weighted_integral_affine {f : ℝ → ℂ} (hf : Integrable f) (t k : ℂ) :
    (∫ z, weight t k z * f z) =
      (∫ z, weight 0 0 z * f z) +
        t * ((∫ z, weight 1 0 z * f z) - (∫ z, weight 0 0 z * f z)) +
        (t * k) * ((∫ z, weight 1 1 z * f z) - (∫ z, weight 1 0 z * f z)) := by
  let g : ℂ → ℂ → ℝ → ℂ := fun t k z => weight t k z * f z
  have h00 : Integrable (g 0 0) := integrable_poly_weight_mul hf 0 0
  have h10 : Integrable (g 1 0) := integrable_poly_weight_mul hf 1 0
  have h11 : Integrable (g 1 1) := integrable_poly_weight_mul hf 1 1
  have he : g t k = fun z => g 0 0 z + t * (g 1 0 z - g 0 0 z) +
      (t * k) * (g 1 1 z - g 1 0 z) := by
    funext z
    by_cases hz : z < 0 <;> by_cases hz1 : z < 1 <;>
      simp [g, weight, hz, hz1] <;> ring
  change (∫ z, g t k z) = _
  have hsum := integral_add (h00.add ((h10.sub h00).const_mul t)) ((h11.sub h10).const_mul (t * k))
  have hsum0 := integral_add h00 ((h10.sub h00).const_mul t)
  simp only [Pi.add_apply, Pi.sub_apply] at hsum hsum0
  rw [he, hsum, hsum0]
  rw [integral_const_mul, integral_const_mul, integral_sub h10 h00, integral_sub h11 h10]
/-- The scalar moment entry has the same affine dependence. -/
theorem entry_affine_of_integrable (p : Tuple) (r c : ℕ)
    (hf : Integrable (fun z : ℝ => (integrand p r c z : ℂ))) (t k : ℂ) :
    entry p t k r c = entry p 0 0 r c +
      t * (entry p 1 0 r c - entry p 0 0 r c) +
      (t * k) * (entry p 1 1 r c - entry p 1 0 r c) := by
  exact weighted_integral_affine hf t k

end CatalanCore.Uniform.Decay.Machine.RH.Beta


