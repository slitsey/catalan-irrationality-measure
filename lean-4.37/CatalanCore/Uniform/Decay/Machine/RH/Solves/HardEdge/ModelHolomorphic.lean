module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelBoundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveData

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem phaseRoot_analyticAt {H : ℂ → ℂ} {z : ℂ} (hH : AnalyticAt ℂ H z) (him : z.im ≠ 0) :
    AnalyticAt ℂ (phaseRoot H) z := by
  have hs : z + 1 ∈ Complex.slitPlane := Or.inr (by simpa using him)
  have hh := Beta.analyticAt_sqrt_comp (x := z) (f := fun w : ℂ => w + 1)
    (analyticAt_id.fun_add analyticAt_const) hs
  have hr : AnalyticAt ℂ (fun w : ℂ => (w + 1) ^ (1 / 2 : ℂ)) z := by
    simpa only [Complex.sqrt, ← one_div] using hh
  exact (hr.fun_mul hH).div_const

theorem phaseRoot_ne_zero {H : ℂ → ℂ} {z : ℂ} (hH : H z ≠ 0) (him : z.im ≠ 0) :
    phaseRoot H z ≠ 0 := by
  apply div_ne_zero
  · apply mul_ne_zero _ hH
    apply Complex.cpow_ne_zero_iff.mpr
    left
    intro he
    apply him
    have hi := congrArg Complex.im he
    simpa using hi
  · norm_num

theorem physicalModel_analyticAt (p : Beta.Tuple) (sign κ : ℂ) {H : ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H z) (hH0 : H z ≠ 0) (hleft : z.re < 0) (him : z.im ≠ 0) :
    AnalyticAt ℂ (physicalModel p sign κ H) z := by
  have hz0 : z ≠ 0 := by intro he; simpa [he] using hleft
  have hz1 : z ≠ 1 := by intro he; norm_num [he] at hleft
  have hd := (rowCoefficient_germ p hH (rootCoefficient_analyticAt_left hleft)
    hz0 hz1 hH0 (rootCoefficient_ne_of_ne_one hz1)).1
  have hn := (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds him
  have hq := Beta.differentiableOn_z₂.analyticAt hn
  have hs := Beta.differentiableOn_sq.analyticAt hn
  apply (modelFrame_analyticAt p sign κ (decide (0 ≤ z.im))
    (phaseRoot_analyticAt hH him) hd hq hs (phaseRoot_ne_zero hH0 him) (Beta.z₂_ne_zero z)).congr
  have hside : ∀ᶠ w : ℂ in 𝓝 z, decide (0 ≤ w.im) = decide (0 ≤ z.im) := by
    rcases lt_or_gt_of_ne him with hneg | hpos
    · filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with w hw
      simp [not_le.mpr hneg, not_le.mpr hw]
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos] with w hw
      simp [hpos.le, hw.le]
  filter_upwards [hside] with w hw
  simp only [physicalModel, hw]

theorem CurveData.model_holomorphic {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (p : Beta.Tuple) (sign κ : ℂ) :
    DifferentiableOn ℂ (physicalModel p sign κ X.H) {z | z ∈ X.U ∧ z.im ≠ 0} := by
  intro z hz
  exact (physicalModel_analyticAt p sign κ (X.analytic z hz.1).2.1
    (X.coefficient_ne z hz.1) (X.negative_re z hz.1) hz.2).differentiableAt.differentiableWithinAt

theorem CurveData.model_unit {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (p : Beta.Tuple) {sign κ : ℂ} (hsign : sign ≠ 0) (hκ : κ ≠ 0)
    {z : ℂ} (hz : z ∈ X.U) (him : z.im ≠ 0) : IsUnit (physicalModel p sign κ X.H z) := by
  have hz0 : z ≠ 0 := by intro he; have hh := X.negative_re z hz; simpa [he] using hh
  have hz1 : z ≠ 1 := by intro he; have hh := X.negative_re z hz; norm_num [he] at hh
  have hd := (rowCoefficient_germ p (X.analytic z hz).2.1 (rootCoefficient_analyticAt_left (X.negative_re z hz))
    hz0 hz1 (X.coefficient_ne z hz) (rootCoefficient_ne_of_ne_one hz1)).2
  exact modelFrame_unit p sign κ _ hsign hκ (phaseRoot_ne_zero (X.coefficient_ne z hz) him)
    hd (Beta.z₂_ne_zero z) (Beta.sq_ne_zero_offReal him)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
