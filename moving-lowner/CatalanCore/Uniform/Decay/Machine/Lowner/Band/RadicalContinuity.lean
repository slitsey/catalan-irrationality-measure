module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ContinuousLog
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PrimitiveLimit

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem realRadicalExtension_continuousAt (r j : ℝ) :
    ContinuousAt (realRadicalExtension r j) (j : ℂ) := by
  by_cases hj : j = r
  · subst r
    have heq : realRadicalExtension j j = (fun z : ℂ => Complex.sqrt (z-(j : ℂ))) := by
      funext z
      unfold realRadicalExtension
      rw [if_neg (lt_irrefl j)]
    rw [heq]
    have hs : ContinuousAt Complex.sqrt ((j : ℂ)-(j : ℂ)) :=
      Complex.continuousAt_sqrt (Or.inl (by simp))
    exact ContinuousAt.comp (f := fun z : ℂ => z-(j : ℂ)) hs
      (continuousAt_id.sub continuousAt_const)
  · exact (realRadicalExtension_analyticAt r j hj).continuousAt

theorem rootsExtension_continuousAt (d : Data) (J : ℝ) :
    ContinuousAt (d.rootsExtension J) (J : ℂ) := by
  unfold Data.rootsExtension
  induction d.roots with
  | nil => simp only [List.map_nil,List.prod_nil]; exact continuousAt_const
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (realRadicalExtension_continuousAt r J).mul ih

theorem piExtension_continuousAt (d : Data) (J : ℝ) :
    ContinuousAt (d.piExtension J) (J : ℂ) := by
  have hp : ContinuousAt (fun z => CoverAux.eval d.P z) (J : ℂ) :=
    (Polynomial.differentiable (d.P.map (algebraMap ℝ ℂ))).continuous.continuousAt
  exact (hp.mul (realRadicalExtension_continuousAt 1 J)).mul
    (realRadicalExtension_continuousAt d.e J)

theorem phaseExpExtension_continuousAt (d : Data) {j : ℝ} (hj : j ≠ 0)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e) :
    ContinuousAt (d.phaseExpExtension (d.realProjection j)) (j : ℂ) := by
  have hz := (projection_analytic_real d hj).continuousAt
  have hN := (Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).continuous.continuousAt (x := d.z (j : ℂ))
  have hH := (Polynomial.differentiable (d.H.map (algebraMap ℝ ℂ))).continuous.continuousAt (x := d.z (j : ℂ))
  have hπ : ContinuousAt (d.piExtension (d.realProjection j)) (d.z (j : ℂ)) := by
    simpa only [Data.z_ofReal] using piExtension_continuousAt d (d.realProjection j)
  have hroots : ContinuousAt (d.rootsExtension (d.realProjection j)) (d.z (j : ℂ)) := by
    simpa only [Data.z_ofReal] using rootsExtension_continuousAt d (d.realProjection j)
  have hden : d.piExtension (d.realProjection j) (d.z (j : ℂ)) ≠ 0 := by
    simpa only [Data.z_ofReal] using d.piExtension_ne_zero (d.realProjection j) hp h1 he
  exact ((hN.comp hz).add (((continuousAt_const.mul (hH.comp hz)).mul
    (tipRoot_analytic_real d.η hj).continuousAt).mul (hroots.comp hz))).div (hπ.comp hz) hden

/-- Unlike analytic continuation, continuous phase continuation includes all real radical
endpoints away from the charged denominator. -/
theorem continuous_phase_extension (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e) :
    ∃ θ : ℂ → ℂ, ContinuousAt θ (j : ℂ) ∧ θ =ᶠ[𝓝[upper] (j : ℂ)] Θ ∧
      Complex.exp (θ j) = d.phaseExpExtension (d.realProjection j) j := by
  have hFj := phaseExpExtension_continuousAt d hj hp h1 he
  have hF : ContinuousOn (d.phaseExpExtension (d.realProjection j)) upper := by
    apply (Complex.continuous_exp.comp_continuousOn hΘ).congr
    intro w hw
    exact (d.phaseExpExtension_eq h.η_pos _ hw).trans (hexp w hw).symm
  obtain ⟨θ,hθ,heθ⟩ := extend_log_continuously_real j hΘ hF hFj
    (phaseExpExtension_nonzero d h hj hp h1 he) (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hexp w hw).trans (d.phaseExpExtension_eq h.η_pos _ hw).symm)
  refine ⟨θ,hθ,heθ,?_⟩
  apply boundary_value_eq (Complex.continuous_exp.continuousAt.comp hθ) hFj
  filter_upwards [heθ,self_mem_nhdsWithin] with w hw hwu
  change Complex.exp (θ w) = d.phaseExpExtension (d.realProjection j) w
  rw [hw,hexp w hwu,d.phaseExpExtension_eq h.η_pos _ hwu]

theorem uncharged_boundary_limits (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {j : ℝ} (hj : j ≠ 0) (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e) :
    ∃ θ : ℂ → ℂ, ∃ v : ℂ, ContinuousAt θ (j : ℂ) ∧
      θ =ᶠ[𝓝[upper] (j : ℂ)] Θ ∧
      Complex.exp (θ j) = d.phaseExpExtension (d.realProjection j) j ∧
      Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v) := by
  obtain ⟨θ,hθ,heθ,hθexp⟩ := continuous_phase_extension d h hΘ hexp hj hp h1 he
  obtain ⟨v,hv⟩ := primitive_limit_of_continuous_differential j hW
    (hθ.mul (zPrime_analytic_real d.η hj).continuousAt) (by
      filter_upwards [heθ,self_mem_nhdsWithin] with w hw hwu
      change deriv W w = θ w*zPrime d.η w
      rw [hder w hwu,hw])
  exact ⟨θ,v,hθ,heθ,hθexp,hv⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
