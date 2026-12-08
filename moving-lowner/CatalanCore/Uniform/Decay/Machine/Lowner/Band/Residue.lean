module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Charges

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def squaredPhaseExtension (d : Data) (j : ℝ) (w : ℂ) : ℂ :=
  (CoverAux.eval d.N (d.z w)+d.yExtension (d.realProjection j) w)^2/CoverAux.eval d.E (d.z w)

/-- The signed half-order is the logarithmic residue of the marked phase.
The square allows both charged polynomial poles and the two node endpoints. -/
theorem charged_phase_logarithmic_order (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {j : ℝ} (hj : j ≠ 0) (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    meromorphicOrderAt (squaredPhaseExtension d j) (j : ℂ) ≠ ⊤ ∧
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (j : ℂ) ∧
      ∀ᶠ w in 𝓝[upper] (j : ℂ), 2*Θ w =
        ((meromorphicOrderAt (squaredPhaseExtension d j) (j : ℂ)).untop₀ : ℂ)*Complex.log (w-j)+K w := by
  let F := squaredPhaseExtension d j
  have hn : AnalyticAt ℂ (fun w => CoverAux.eval d.N (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have hE : AnalyticAt ℂ (fun w => CoverAux.eval d.E (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (d.E.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have hF : MeromorphicAt F (j : ℂ) :=
    ((hn.add (yExtension_analytic_real d hj hr)).pow 2).meromorphicAt.div hE.meromorphicAt
  have heF : (fun w => Complex.exp (2*Θ w)) =ᶠ[𝓝[upper] (j : ℂ)] F := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have he2 : Complex.exp (2*Θ w) = Complex.exp (Θ w)^2 := by
      simpa only [Nat.cast_ofNat] using Complex.exp_natCast_mul 2 (Θ w)
    rw [he2,hexp w hw,← d.phaseExpExtension_eq h.η_pos (d.realProjection j) hw]
    change ((CoverAux.eval d.N (d.z w)+d.yExtension (d.realProjection j) w)/
      d.piExtension (d.realProjection j) (d.z w))^2 = _
    rw [div_pow,piExtension_square]
    rfl
  haveI : NeBot (𝓝[upper] (j : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (real_mem_closure_upper j)
  have hsub : upper ⊆ {(j : ℂ)}ᶜ := by
    intro w hw
    change w ≠ (j : ℂ)
    intro hh
    rw [hh] at hw
    simpa [upper] using hw
  have hord : meromorphicOrderAt F (j : ℂ) ≠ ⊤ := by
    intro hz
    have hzero := (meromorphicOrderAt_eq_top_iff.mp hz).filter_mono (nhdsWithin_mono _ hsub)
    obtain ⟨w,hw,hw0⟩ := (heF.and hzero).exists
    exact Complex.exp_ne_zero _ (hw.trans hw0)
  obtain ⟨g,hg,hg0,hge⟩ := (meromorphicOrderAt_ne_top_iff hF).mp hord
  obtain ⟨K,hK,heK⟩ := logarithmic_phase_germ j (meromorphicOrderAt F (j : ℂ)).untop₀ hΘ hg hg0 (by
    filter_upwards [heF,hge.filter_mono (nhdsWithin_mono _ hsub)] with w hw hgw
    exact hw.trans hgw)
  exact ⟨hord,K,hK,heK⟩

theorem phase_derivative_residue {Θ K : ℂ → ℂ} {j : ℝ} {k : ℤ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hK : AnalyticAt ℂ K (j : ℂ))
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), 2*Θ w = (k : ℂ)*Complex.log (w-j)+K w) :
    ∀ᶠ w in 𝓝[upper] (j : ℂ), deriv Θ w =
      ((k : ℂ)/2)/(w-j)+deriv K w/2 := by
  have hloc := eventually_nhds_nhdsWithin.mpr he
  filter_upwards [hloc.filter_mono nhdsWithin_le_nhds,
    hK.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with w hw hKw hwu
  have hEq : (fun v => 2*Θ v) =ᶠ[𝓝 w] (fun v => (k : ℂ)*Complex.log (v-j)+K v) := by
    rwa [nhdsWithin_eq_nhds.mpr (upper_open.mem_nhds hwu)] at hw
  have hs : w-(j : ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using ne_of_gt hwu
  have hdL := ((hΘ.differentiableAt (upper_open.mem_nhds hwu)).hasDerivAt.const_mul 2).deriv
  have hdlog := ((hasDerivAt_id w).sub_const (j : ℂ)).clog hs
  have hdR := ((hdlog.const_mul (k : ℂ)).add hKw.differentiableAt.hasDerivAt).deriv
  change deriv (fun v => (k : ℂ)*Complex.log (v-j)+K v) w =
    (k : ℂ)*(1/(w-j))+deriv K w at hdR
  have hh := hEq.deriv_eq
  rw [hdL,hdR] at hh
  simp only [one_div] at hh
  simp only [div_eq_mul_inv]
  linear_combination hh/2

#print axioms charged_phase_logarithmic_order
#print axioms phase_derivative_residue

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
