module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.SquareRoot

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

def correction (P : Parameters) (q : ℂ → ℂ) (i : Fin 4) (z : ℂ) : ℂ :=
  (![(P.g0 / P.n0 : ℝ) / q z - (P.h0 / P.n0 : ℝ) / (z - 1) +
        ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
      -((P.g0 / P.n0 : ℝ) / q z) - (P.h0 / P.n0 : ℝ) / (z - 1) +
        ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
      0, (P.b0 / P.n0 : ℝ) / z + (P.q0 / P.n0 : ℝ) / (z - 1)] : Fin 4 → ℂ) i

theorem correction_analytic {P : Parameters} {q : ℂ → ℂ} {e : ℂ}
    (hq : AnalyticAt ℂ q e) (hq0 : q e ≠ 0) (he0 : e ≠ 0) (he1 : e ≠ 1) (i : Fin 4) :
    AnalyticAt ℂ (correction P q i) e := by
  have hzm : AnalyticAt ℂ (fun z : ℂ => z - 1) e := analyticAt_id.sub analyticAt_const
  have hzm0 : e - 1 ≠ 0 := sub_ne_zero.mpr he1
  fin_cases i <;> dsimp [correction]
  · exact ((analyticAt_const.div hq hq0).sub (analyticAt_const.div hzm hzm0)).add
      (analyticAt_const.div analyticAt_id he0)
  · exact ((analyticAt_const.div hq hq0).neg.sub (analyticAt_const.div hzm hzm0)).add
      (analyticAt_const.div analyticAt_id he0)
  · exact analyticAt_const
  · exact (analyticAt_const.div analyticAt_id he0).add (analyticAt_const.div hzm hzm0)

set_option maxHeartbeats 600000 in
theorem corrected_curve_phase {P : Parameters} (C : Curve P) {e : ℝ}
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1) (i j : Fin 4) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A e ∧ A e = C.g i e - C.g j e ∧
      ContinuousWithinAt (fun z => C.g i z - C.g j z - A z) {z : ℂ | 0 ≤ z.im} (e : ℂ) ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        HasDerivAt (fun z => C.g i z - C.g j z - A z) (C.y i z - C.y j z) z := by
  obtain ⟨q, hq, hqe, hq0, hmatch⟩ := analytic_sq_germ hem he1
  have he0C : (e : ℂ) ≠ 0 := by exact_mod_cast he0
  have he1C : (e : ℂ) ≠ 1 := by exact_mod_cast he1
  have hri := correction_analytic (P := P) hq hq0 he0C he1C i
  have hrj := correction_analytic (P := P) hq hq0 he0C he1C j
  obtain ⟨A, hA, hAe, hAd⟩ := analytic_primitive_germ (hri.sub hrj) (C.g i e - C.g j e)
  have hcont : ContinuousWithinAt (fun z => C.g i z - C.g j z - A z)
      {z : ℂ | 0 ≤ z.im} (e : ℂ) := by
    simpa only [Pi.sub_def] using ((C.g_cont i (e : ℂ) (by simp)).sub
      (C.g_cont j (e : ℂ) (by simp))).sub hA.continuousAt.continuousWithinAt
  refine ⟨A, hA, hAe, hcont, ?_⟩
  filter_upwards [hmatch, hAd] with z hmatch hAd
  intro hzim
  have hdi : HasDerivAt (C.g i) (C.y i z + correction P Beta.sq i z) z := C.g_deriv i z hzim
  have hdj : HasDerivAt (C.g j) (C.y j z + correction P Beta.sq j z) z := C.g_deriv j z hzim
  have hqi : correction P q i z = correction P Beta.sq i z := by
    simp only [correction, hmatch hzim.le]
  have hqj : correction P q j z = correction P Beta.sq j z := by
    simp only [correction, hmatch hzim.le]
  have hd := (hdi.sub hdj).sub hAd
  have he : (C.y i z + correction P Beta.sq i z) -
      (C.y j z + correction P Beta.sq j z) - (correction P q i z - correction P q j z) =
      C.y i z - C.y j z := by rw [hqi, hqj]; ring
  simpa only [Pi.sub_def] using hd.congr_deriv he

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
