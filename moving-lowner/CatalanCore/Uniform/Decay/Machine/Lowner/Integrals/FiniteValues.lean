module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteCover

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
open Complex Set Filter Topology Polynomial CoverAux Band MeasureTheory

 theorem regular_kernel_continuousOn (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (B : Polynomial ℂ) :
    ContinuousOn (fun t : ℝ=>B.eval (t : ℂ)/(g.denominator m t*g.radical m t)) (Icc (0 : ℝ) 1) := by
  have hD : Continuous (g.denominator m) := by
    simpa only [Function.comp_def,denominatorPolynomial_eval] using
      (g.denominatorPolynomial m).continuous.comp Complex.continuous_ofReal
  have hB : ContinuousOn (fun t : ℝ=>B.eval (t : ℂ)) (Icc 0 1) := by
    simpa only [Function.comp_def] using (B.continuous.comp Complex.continuous_ofReal).continuousOn
  exact hB.div
    (hD.continuousOn.fun_mul (h.radical_continuousOn m hm))
    (fun t ht=>mul_ne_zero (h.denominator_ne m hm ht) (h.radical_ne m hm ht))

 theorem Matches.moment_pullback {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (ha : d.Admissible) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w)
    (k j : ℕ) (hk : 0<k) (hj : 0<j) (c : ℂ) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    (g.momentNumerator k j c ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (t : ℂ)/
      (g.denominator (2*k) t*g.radical (2*k) t)=
      c*((g.q : ℂ)-g.path (2*k) t)^j*deriv Θ (g.liftedPath (2*k) t)*deriv (g.liftedPath (2*k)) t := by
  rw [moment_kernel g h k j hk hj c _ ht]
  conv_rhs => rw [mul_assoc]
  rw [hd.phase_pullback h ha hΘ hexp k hk ht]
  have hm : 0<2*k := by omega
  rw [(path_hasDerivAt g (2*k) hm t).deriv]
  simp only [CoverAux.eval]
  push_cast
  ring

 theorem Matches.endpoint_projection {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) : d.z (g.liftedEndpoint : ℂ)=(g.q : ℂ) := by
  rw [h.endpoint_cast]
  simpa only [Data.z,hd.xi,hd.eta] using projection_coverLift g.ξ g.η (g.q : ℂ) (ne_of_gt h.eta_pos)

 theorem firstMoment_value {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (ha : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (k : ℕ) (hk : 0<k) :
    (∫t in Ioo (0 : ℝ) 1,
      (g.momentNumerator k 1 1 ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (t : ℂ)/
        (g.denominator (2*k) t*g.radical (2*k) t))=boundaryTrace (d.potential Θ) g.liftedEndpoint := by
  have hm : 0<2*k := by omega
  let F : ℝ→ℂ := fun t=>(g.momentNumerator k 1 1 ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (t : ℂ)/
    (g.denominator (2*k) t*g.radical (2*k) t)
  have he : EqOn F (fun t=>(d.z (g.liftedEndpoint : ℂ)-d.z (g.liftedPath (2*k) t))*
      deriv Θ (g.liftedPath (2*k) t)*deriv (g.liftedPath (2*k)) t) (Ioo 0 1) := by
    intro t ht
    dsimp only [F]
    rw [hd.endpoint_projection h,hd.projection h]
    simpa only [one_mul,pow_one] using hd.moment_pullback h ha hΘ hexp k 1 hk (by decide) 1 ht
  have hint := (regular_kernel_continuousOn g h (2*k) hm
    (g.momentNumerator k 1 1 ((canceledCritical d).map (algebraMap ℝ ℂ)))).intervalIntegrable_of_Icc (μ := volume)
      (by norm_num : (0 : ℝ)≤1)
  have hi := hint.congr_uIoo (by simpa only [uIoo_of_lt (by norm_num : (0 : ℝ)<1)] using he)
  have hv := cover_firstMoment_value d ha hu hΘ hΘ0 hexp h.endpoint_ne_zero
    (g.liftedPath (2*k)) (deriv (g.liftedPath (2*k)))
    (fun t ht=>(h.liftedPath_differentiableAt (2*k) hm ht).hasDerivAt)
    (fun t ht=>h.liftedPath_upper (2*k) ht) (h.liftedPath_tendsto_tip (2*k) hm)
    (h.liftedPath_tendsto_endpoint (2*k) hm) hi
  exact (setIntegral_congr_fun measurableSet_Ioo he).trans hv

 theorem secondMoment_value {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (ha : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (k : ℕ) (hk : 0<k) :
    (∫t in Ioo (0 : ℝ) 1,
      (g.momentNumerator k 2 (1/2) ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (t : ℂ)/
        (g.denominator (2*k) t*g.radical (2*k) t))=boundaryTrace (coverSecond d Θ) g.liftedEndpoint := by
  have hm : 0<2*k := by omega
  let F : ℝ→ℂ := fun t=>(g.momentNumerator k 2 (1/2) ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (t : ℂ)/
    (g.denominator (2*k) t*g.radical (2*k) t)
  have he : EqOn F (fun t=>(d.z (g.liftedEndpoint : ℂ)-d.z (g.liftedPath (2*k) t))^2*
      deriv Θ (g.liftedPath (2*k) t)*deriv (g.liftedPath (2*k)) t/2) (Ioo 0 1) := by
    intro t ht
    dsimp only [F]
    rw [hd.endpoint_projection h,hd.projection h]
    have hv := hd.moment_pullback h ha hΘ hexp k 2 hk (by decide) (1/2) ht
    rw [hv]
    ring
  have hint := (regular_kernel_continuousOn g h (2*k) hm
    (g.momentNumerator k 2 (1/2) ((canceledCritical d).map (algebraMap ℝ ℂ)))).intervalIntegrable_of_Icc (μ := volume)
      (by norm_num : (0 : ℝ)≤1)
  have hi := hint.congr_uIoo (by simpa only [uIoo_of_lt (by norm_num : (0 : ℝ)<1)] using he)
  have hv := cover_secondMoment_value d ha hu hΘ hΘ0 hexp h.endpoint_ne_zero
    (g.liftedPath (2*k)) (deriv (g.liftedPath (2*k)))
    (fun t ht=>(h.liftedPath_differentiableAt (2*k) hm ht).hasDerivAt)
    (fun t ht=>h.liftedPath_upper (2*k) ht) (h.liftedPath_tendsto_tip (2*k) hm)
    (h.liftedPath_tendsto_endpoint (2*k) hm) hi
  exact (setIntegral_congr_fun measurableSet_Ioo he).trans hv

#print axioms firstMoment_value
#print axioms secondMoment_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
