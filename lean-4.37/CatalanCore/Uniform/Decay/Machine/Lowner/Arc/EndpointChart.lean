module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Regularity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

/-- A regular boundary extension parametrizes the terminal inverse branch by
an analytic chart with the same imaginary-height clock. -/
 theorem regular_endpoint_chart {K : ℂ → ℂ} {f : ℝ → ℂ} {c : ℂ} {T : ℝ}
    {F : Filter ℝ} [F.NeBot] (hK : AnalyticAt ℂ K c) (hd : deriv K c ≠ 0)
    (hf : Tendsto f F (𝓝 c)) (hT : Tendsto (fun t : ℝ => (t:ℂ)) F (𝓝 (T:ℂ)))
    (hlevel : ∀ᶠ t in F, K (f t) = (t:ℂ)*I) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (T:ℂ) ∧ g (T:ℂ)=c ∧
      HasDerivAt g ((deriv K c)⁻¹*I) (T:ℂ) ∧
      f =ᶠ[F] (fun t => g (t:ℂ)) := by
  have hval : K c=(T:ℂ)*I := tendsto_nhds_unique
    (hK.continuousAt.tendsto.comp hf) ((hT.mul_const I).congr' (by filter_upwards [hlevel] with t ht; exact ht.symm))
  let r := hK.hasStrictDerivAt.localInverse K (deriv K c) c hd
  let g : ℂ → ℂ := fun z => r (z*I)
  have hr : AnalyticAt ℂ r ((T:ℂ)*I) := by
    rw [←hval]
    exact hK.analyticAt_localInverse hd
  have hrd : HasDerivAt r ((deriv K c)⁻¹) ((T:ℂ)*I) := by
    rw [←hval]
    exact (hK.hasStrictDerivAt.to_localInverse hd).hasDerivAt
  have hga : AnalyticAt ℂ g (T:ℂ) := by
    simpa only [Function.comp_def] using AnalyticAt.comp (f := fun z : ℂ => z*I) hr
      (analyticAt_id.fun_mul analyticAt_const)
  have hgd : HasDerivAt g ((deriv K c)⁻¹*I) (T:ℂ) := by
    simpa only [Function.comp_def,id_eq,one_mul] using
      hrd.comp (T:ℂ) ((hasDerivAt_id (T:ℂ)).mul_const I)
  have hv : g (T:ℂ)=c := by
    dsimp only [g]
    rw [←hval]
    exact (hK.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hleft : ∀ᶠ t in F, r (K (f t))=f t :=
    hf.eventually (hK.hasStrictDerivAt.eventually_left_inverse hd)
  refine ⟨g,hga,hv,hgd,?_⟩
  filter_upwards [hleft,hlevel] with t ht hl
  dsimp only [g]
  rw [←hl]
  exact ht.symm

#print axioms regular_endpoint_chart
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

