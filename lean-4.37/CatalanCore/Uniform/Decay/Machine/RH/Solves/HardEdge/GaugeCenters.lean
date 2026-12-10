module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveData

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

/-- Equality of continuous upper germs also holds at their real base point. -/
theorem upper_germ_value {f g : ℂ → ℂ} {e : ℂ} (he : e.im = 0)
    (hf : ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} e)
    (hg : ContinuousWithinAt g {z : ℂ | 0 ≤ z.im} e)
    (hfg : ∀ᶠ z in 𝓝 e, 0 < z.im → f z = g z) : f e = g e := by
  have hc : e ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    simpa [he]
  letI : NeBot (𝓝[{z : ℂ | 0 < z.im}] e) := mem_closure_iff_nhdsWithin_neBot.mp hc
  have heq : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] e, f z = g z :=
    eventually_nhdsWithin_iff.mpr hfg
  have hsub : {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    change 0 < z.im at hz
    change 0 ≤ z.im
    exact hz.le
  have hf' : ContinuousWithinAt f {z : ℂ | 0 < z.im} e := hf.mono hsub
  have hg' : ContinuousWithinAt g {z : ℂ | 0 < z.im} e := hg.mono hsub
  exact tendsto_nhds_unique hf'.tendsto (hg'.tendsto.congr' (Filter.EventuallyEq.symm heq))

theorem CurveData.gauge_centers {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    X.A (-1) = C.g 0 (-1) - C.g 2 (-1) ∧
    X.S₀ (-1) = C.g 0 (-1) + C.g 2 (-1) ∧
    X.S₁ (-1) = C.g 1 (-1) ∧ X.S₃ (-1) = C.g 3 (-1) := by
  obtain ⟨hA, hH, hf, hS0, hS1, hS3⟩ := X.analytic (-1) X.center
  have hGc (a : Fin 4) := C.g_cont a (-1) (by simp : 0 ≤ (-1 : ℂ).im)
  have hBc := X.primitive.1
  have hscale : ContinuousWithinAt (fun z : ℂ => ((P.g0 / P.n0 : ℝ) : ℂ) * X.B z)
      {z : ℂ | 0 ≤ z.im} (-1) := continuousWithinAt_const.mul hBc
  have hphase : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im →
      4 * phaseRoot X.H z = C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * X.B z - X.A z := by
    filter_upwards [X.open_set.mem_nhds X.center] with z hz him
    exact (X.upper z hz him).2.2.2.1
  have hroot := (phaseRoot_orders hH (X.coefficient_ne (-1) X.center)).1
  have he := upper_germ_value (by simp : (-1 : ℂ).im = 0)
    (continuousWithinAt_const.mul hroot.continuousWithinAt)
    ((((hGc 0).sub (hGc 2)).sub hscale).sub hA.continuousAt.continuousWithinAt) hphase
  have hAe : X.A (-1) = C.g 0 (-1) - C.g 2 (-1) := by
    norm_num [phaseRoot, X.primitive.2] at he
    linear_combination he
  have hU : ∀ᶠ z in 𝓝 (-1 : ℂ), z ∈ X.U := X.open_set.mem_nhds X.center
  have hS0e := upper_germ_value (by simp : (-1 : ℂ).im = 0)
    hS0.continuousAt.continuousWithinAt (((hGc 0).add (hGc 2)).sub hscale)
    (hU.mono fun z hz him => (X.upper z hz him).2.2.2.2.1)
  have hS1e := upper_germ_value (by simp : (-1 : ℂ).im = 0)
    hS1.continuousAt.continuousWithinAt ((hGc 1).add hscale)
    (hU.mono fun z hz him => (X.upper z hz him).2.2.2.2.2.1)
  have hS3e := upper_germ_value (by simp : (-1 : ℂ).im = 0)
    hS3.continuousAt.continuousWithinAt (hGc 3)
    (hU.mono fun z hz him => (X.upper z hz him).2.2.2.2.2.2.1)
  exact ⟨hAe, by simpa [X.primitive.2] using hS0e, by simpa [X.primitive.2] using hS1e, hS3e⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
