module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Marking

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Bornology Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem upperReal_neBot (x : ℝ) : NeBot (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) := by
  haveI := upperZero_neBot
  let T : ℂ → ℂ := fun z => (x : ℂ)+z
  have hc : Continuous T := by fun_prop
  have ht : Tendsto T (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ)) (𝓝 (x : ℂ)) := by
    simpa only [T,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp : Tendsto T (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ)) (𝓟 {z : ℂ | 0 < z.im}) := by
    apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [T] using hz
  exact (show Tendsto T (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ))
    (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | 0 < z.im}) from tendsto_inf.mpr ⟨ht,hp⟩).neBot

theorem SheetFields.upper_continuousWithinAt {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (I : Fin 9) {x : ℝ}
    (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (k : Fin 4) :
    ContinuousWithinAt (y k) {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
  obtain ⟨F,hF,hEq⟩ := (hy.y_real I x hx hx0 k).1
  have heqx : y k (x : ℂ)=F x := (mem_of_mem_nhds hEq) (by simp)
  have ht := hF.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ) ≤ 𝓝 (x : ℂ))
  rw [← heqx] at ht
  apply ht.congr'
  change ∀ᶠ z : ℂ in (𝓝 (x : ℂ) ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}), F z=y k z
  rw [eventually_inf_principal]
  filter_upwards [hEq] with z hz hi
  exact (hz hi).symm

theorem norm_bound_at_real_of_upper {f : ℂ → ℂ} {x : ℝ} {a : ℂ} {R ε : ℝ}
    (hc : ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} (x : ℂ)) (hx : R < ‖(x : ℂ)‖)
    (hb : ∀ z : ℂ, 0 < z.im → R < ‖z‖ → ‖f z-a‖ ≤ ε) : ‖f x-a‖ ≤ ε := by
  haveI := upperReal_neBot x
  have ht := (hc.sub (continuousWithinAt_const (b := a))).norm
  have ht' : Tendsto (fun z : ℂ => ‖f z-a‖) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 ‖f x-a‖) :=
    ht.mono_left (nhdsWithin_mono _ (fun z hz => show 0 ≤ z.im from (show 0 < z.im from hz).le))
  have hn : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), R < ‖z‖ :=
    continuous_norm.continuousAt.eventually (isOpen_Ioi.eventually_mem hx)
  apply le_of_tendsto ht'
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hi
  exact hb z hi hz

theorem real_bound_of_upperInfinity {f : ℂ → ℂ} {J : Set ℝ} {a : ℂ}
    (hc : ∀ x ∈ J, ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} (x : ℂ))
    (ht : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ x ∈ J, R < ‖(x : ℂ)‖ → ‖f x-a‖ ≤ ε := by
  have he : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}), ‖f z-a‖ < ε := by
    simpa only [Metric.mem_ball,dist_eq_norm] using ht.eventually (Metric.ball_mem_nhds a hε)
  rw [eventually_inf_principal] at he
  obtain ⟨R,hR,hbase⟩ := hasBasis_cobounded_norm.eventually_iff.mp he
  refine ⟨R,?_⟩
  intro x hx hnorm
  exact norm_bound_at_real_of_upper (hc x hx) hnorm
    (fun z hz hzn => (hbase hzn.le hz).le)

#print axioms real_bound_of_upperInfinity
end CatalanCore.Uniform.Root.G239.Curve
