module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperExtension
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CurvePhase

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

theorem curve_analytic_corrections {P : Parameters} (C : Curve P) {e : ℝ}
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ∃ r : Fin 4 → ℂ → ℂ, (∀ i, AnalyticAt ℂ (r i) (e : ℂ)) ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → ∀ i, HasDerivAt (C.g i) (C.y i z + r i z) z := by
  obtain ⟨q,hq,_,hq0,hmatch⟩ := analytic_sq_germ hem he1
  have he0C : (e : ℂ) ≠ 0 := by exact_mod_cast he0
  have he1C : (e : ℂ) ≠ 1 := by exact_mod_cast he1
  refine ⟨fun i => correction P q i,
    fun i => correction_analytic hq hq0 he0C he1C i, ?_⟩
  filter_upwards [hmatch] with z hz
  intro him i
  have he : correction P q i z = correction P Beta.sq i z := by
    simp only [correction, hz him.le]
  rw [he]
  exact C.g_deriv i z him

set_option maxHeartbeats 600000 in
theorem curve_pair_sum_extension {P : Parameters} (C : Curve P) {e : ℝ} (i j : Fin 4)
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hm : MeetAt (1/2) e (C.y i) (C.y j)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G e ∧ G e = C.g i e + C.g j e ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → C.g i z + C.g j z = G z := by
  obtain ⟨a,b,ha,_,_,hmeet⟩ := hm
  obtain ⟨r,hr,hgd⟩ := curve_analytic_corrections C hem he0 he1
  have hcont : ContinuousWithinAt (fun z => C.g i z + C.g j z)
      {z : ℂ | 0 ≤ z.im} (e : ℂ) :=
    (C.g_cont i (e : ℂ) (by simp)).add (C.g_cont j (e : ℂ) (by simp))
  have hrsum : AnalyticAt ℂ (fun z => 2*a z+r i z+r j z) (e : ℂ) :=
    ((analyticAt_const.mul ha).add (hr i)).add (hr j)
  apply analytic_extension_upper hcont hrsum
  have hm' : ∀ᶠ z in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im →
      C.y i z = a z + b z*(z-e)^(1/2 : ℂ) ∧ C.y j z = a z-b z*(z-e)^(1/2 : ℂ) := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hmeet
  filter_upwards [hm',hgd] with z hzm hzd
  intro him
  have hzne : z ≠ (e : ℂ) := by intro h; simpa [h] using him
  obtain ⟨hyi,hyj⟩ := hzm hzne him.le
  have he : (C.y i z+r i z)+(C.y j z+r j z) = 2*a z+r i z+r j z := by
    rw [hyi,hyj]
    ring
  simpa only [Pi.add_def] using ((hzd him i).add (hzd him j)).congr_deriv he

theorem curve_spectator_extension {P : Parameters} (C : Curve P) {e : ℝ} (i : Fin 4)
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1) (hp : PoleAt 0 e (C.y i)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G e ∧ G e = C.g i e ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → C.g i z = G z := by
  obtain ⟨a,ha,hpole⟩ := hp
  obtain ⟨r,hr,hgd⟩ := curve_analytic_corrections C hem he0 he1
  apply analytic_extension_upper (C.g_cont i (e : ℂ) (by simp)) (ha.add (hr i))
  have hp' : ∀ᶠ z in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im → C.y i z = a z := by
    simpa only [Complex.ofReal_zero, zero_div, zero_add, eventually_nhdsWithin_iff,
      mem_compl_iff, mem_singleton_iff] using hpole
  filter_upwards [hp',hgd] with z hzp hzd
  intro him
  have hzne : z ≠ (e : ℂ) := by intro h; simpa [h] using him
  have hy := hzp hzne him.le
  simpa only [hy, Pi.add_def] using hzd him i

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
