module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Extension
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Differential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Set Filter Topology

private theorem upper_real_neBot (u : ℝ) : NeBot (𝓝[CoverAux.upper] (u : ℂ)) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  simp [CoverAux.upper, Complex.closure_setOfPred_lt_im]

/-- The boundary derivative of an analytic extension is fixed by the phase trace. -/
theorem deriv_extension_eq (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ)
    (hη : 0 < η) (hR : Primitive.radicalMoment ξ η charges = 0)
    (hu : RegularReal ξ η charges u) {K : ℂ → ℂ} (hK : AnalyticAt ℂ K (u : ℂ))
    (heq : K =ᶠ[𝓝[CoverAux.upper] (u : ℂ)] potential ξ η charges) :
    deriv K (u : ℂ) = phase ξ η charges (u : ℂ) * CoverAux.zPrime η (u : ℂ) := by
  haveI := upper_real_neBot u
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1
  have hz : ContinuousAt (CoverAux.zPrime η) (u : ℂ) := by
    unfold CoverAux.zPrime
    fun_prop (disch := assumption)
  have hlim := ((phase_continuousWithinAt ξ η charges u hη hu).fun_mul hz.continuousWithinAt).tendsto
  have hd : deriv K =ᶠ[𝓝[CoverAux.upper] (u : ℂ)]
      (fun w => phase ξ η charges w * CoverAux.zPrime η w) := by
    filter_upwards [heq.derivWithin, self_mem_nhdsWithin] with w hw hwu
    rw [derivWithin_of_isOpen CoverAux.upper_open hwu,
      derivWithin_of_isOpen CoverAux.upper_open hwu] at hw
    rw [hw, (potential_hasDerivAt ξ η charges hη hR hwu).deriv]
  exact tendsto_nhds_unique (hK.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hlim.congr' hd.symm)

theorem zPrime_real_ne_zero (η u : ℝ) (hη : 0 < η) : CoverAux.zPrime η (u : ℂ) ≠ 0 := by
  have hp : 0 < (η / 2) * (1 + (u⁻¹) ^ 2) := by positivity
  have he : CoverAux.zPrime η (u : ℂ) = (((η / 2) * (1 + (u⁻¹) ^ 2) : ℝ) : ℂ) := by
    simp [CoverAux.zPrime, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_inv]
  rw [he]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

/-- The finite endpoint is regular whenever the real phase trace is nonzero. -/
theorem potentialExtension_deriv_ne_zero (ξ η : ℝ) (charges : List (ℝ × ℝ)) (u : ℝ)
    (hη : 0 < η) (hR : Primitive.radicalMoment ξ η charges = 0)
    (hu : RegularReal ξ η charges u) (hphase : (phase ξ η charges (u : ℂ)).re ≠ 0) :
    deriv (potentialExtension ξ η charges u) (u : ℂ) ≠ 0 := by
  obtain ⟨hK, hval, heq⟩ := potentialExtension_spec ξ η charges u hη hu
  rw [deriv_extension_eq ξ η charges u hη hR hu hK heq]
  apply mul_ne_zero _ (zPrime_real_ne_zero η u hη)
  intro h
  exact hphase (by simpa only [h, Complex.zero_re])

theorem phase_real_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) :
    (phase ξ η charges (Primitive.w ξ η t : ℂ)).re =
      (charges.map fun q => q.2 * Primitive.ell ξ η q.1 t).sum := by
  have hs : ((charges.map fun q => (q.2 : ℂ) *
      Complex.log (ratio ξ η q.1 (Primitive.w ξ η t : ℂ))).sum).re =
      (charges.map fun q => q.2 * Primitive.ell ξ η q.1 t).sum := by
    induction charges with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      rw [ih]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        log_ratio_real_re]
  unfold phase
  rw [Complex.add_re, hs]
  simp

/-- The derivative needed at J is the real boundary phase, not monotonicity alone. -/
theorem phase_real_re_eq_U_deriv (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ)
    (hη : 0 < η) (hR : Primitive.radicalMoment ξ η charges = 0)
    (ht : ∀ q ∈ charges, t ≠ q.1) :
    (phase ξ η charges (Primitive.w ξ η t : ℂ)).re = deriv (Primitive.U ξ η charges) t := by
  rw [phase_real_re, Primitive.U_deriv ξ η charges t hη ht hR]

#print axioms potentialExtension_deriv_ne_zero
#print axioms phase_real_re_eq_U_deriv

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
