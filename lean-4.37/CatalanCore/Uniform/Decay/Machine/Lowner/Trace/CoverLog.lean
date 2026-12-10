module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.AlgebraicLog
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Filter Set Topology

 theorem eval_hasDerivAt (d : CoverAux.Data) (p : Polynomial ℝ) {w : ℂ}
    (hw : w ∈ CoverAux.upper) :
    HasDerivAt (fun v => CoverAux.eval p (d.z v))
      (CoverAux.eval p.derivative (d.z w) * CoverAux.zPrime d.η w) w := by
  simpa only [CoverAux.eval, Polynomial.derivative_map, CoverAux.Data.z, Function.comp_def] using
    ((p.map (algebraMap ℝ ℂ)).hasDerivAt (d.z w)).comp w
      (CoverAux.hasDerivAt_projection d.ξ d.η hw)

/-- The logarithmic derivative, expressed without derivatives of any radical. -/
 theorem cover_phase_deriv (d : CoverAux.Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (hexp : ∀ w ∈ CoverAux.upper, Complex.exp (Θ w) = d.phaseExp w)
    {w : ℂ} (hw : w ∈ CoverAux.upper) (hy : d.y w ≠ 0) :
    deriv Θ w = CoverAux.zPrime d.η w *
      (2 * CoverAux.eval d.E (d.z w) * CoverAux.eval d.N.derivative (d.z w) -
        CoverAux.eval d.N (d.z w) * CoverAux.eval d.E.derivative (d.z w)) /
      (2 * d.y w * CoverAux.eval d.E (d.z w)) := by
  have hn := eval_hasDerivAt d d.N hw
  have hp := (d.piValue_differentiable h.η_pos hw).hasDerivAt
  have hyr := (d.y_differentiable h.η_pos hw).hasDerivAt
  have ht := ((hΘ w hw).differentiableAt (CoverAux.upper_open.mem_nhds hw)).hasDerivAt
  have he := eval_hasDerivAt d d.E hw
  have hde := (hp.pow 2).unique (he.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun v => d.piValue_sq v)))
  simp only [show (2:ℕ)-1=1 from rfl, pow_one, Nat.cast_ofNat] at hde
  have hp0 := d.piValue_ne_zero h.η_pos hw
  have hE : CoverAux.eval d.E (d.z w) ≠ 0 := by rw [← d.piValue_sq w]; exact pow_ne_zero 2 hp0
  have hd := logarithmic_derivative_of_squares hn hyr hp ht hy hp0
    (by filter_upwards [CoverAux.upper_open.mem_nhds hw] with v hv; exact d.y_sq h hv)
    (by filter_upwards [CoverAux.upper_open.mem_nhds hw] with v hv; exact hexp v hv)
  rw [hd]
  apply (div_eq_div_iff (mul_ne_zero hy hp0) (mul_ne_zero (mul_ne_zero (by norm_num) hy) hE)).mpr
  rw [← d.piValue_sq w]
  linear_combination -CoverAux.eval d.N (d.z w) * d.piValue w * d.y w * hde

#print axioms cover_phase_deriv
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


