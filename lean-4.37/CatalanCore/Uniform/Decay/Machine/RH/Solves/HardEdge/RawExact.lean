module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.BoundaryFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawHolomorphic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

theorem rootCoefficient_analyticAt_left {z : ℂ} (hz : z.re < 0) :
    AnalyticAt ℂ rootCoefficient z := by
  have hs : 1 - z ∈ Complex.slitPlane := Or.inl (by simp; linarith)
  have hh := Beta.analyticAt_sqrt_comp (x := z) (f := fun w : ℂ => 1 - w)
    (analyticAt_const.fun_sub analyticAt_id) hs
  have hr : AnalyticAt ℂ (fun w : ℂ => (1 - w) ^ (1 / 2 : ℂ)) z := by
    simpa only [Complex.sqrt, ← one_div] using hh
  exact analyticAt_const.fun_mul hr

/-- The physical hard-edge expression is an ordinary exact frame on the punctured left domain. -/
theorem physicalFrame_exact (p : Beta.Tuple) (t k : ℂ) {m : ℂ} (hm : m ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hleft : ∀ z ∈ U, z.re < 0)
    {H : ℂ → ℂ} {E : ℂ → Mat} (hH : AnalyticOnNhd ℂ H U) (hH0 : ∀ z ∈ U, H z ≠ 0)
    (hE : AnalyticOnNhd ℂ E U) (hE0 : ∀ z ∈ U, IsUnit (E z)) :
    SimpleEnd.ExactFrame (U \ {(-1 : ℂ)}) p t k (physicalFrame p m H E) := by
  let d := rowCoefficient p H rootCoefficient
  have hreg (z : ℂ) (hz : z ∈ U) : z ≠ 0 ∧ z ≠ 1 := by
    constructor
    · intro he; have hh := hleft z hz; simpa [he] using hh
    · intro he; have hh := hleft z hz; norm_num [he] at hh
  have hd (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ d z ∧ d z ≠ 0 :=
    rowCoefficient_germ p (hH z hz) (rootCoefficient_analyticAt_left (hleft z hz))
      (hreg z hz).1 (hreg z hz).2 (hH0 z hz) (rootCoefficient_ne_of_ne_one (hreg z hz).2)
  have hw0 (z : ℂ) (hz : z ∈ U) (him : z.im ≠ 0) : phaseRoot H z ≠ 0 := by
    apply div_ne_zero
    · apply mul_ne_zero _ (hH0 z hz)
      apply Complex.cpow_ne_zero_iff.mpr
      left
      intro he
      apply him
      have hi := congrArg Complex.im he
      simpa using hi
    · norm_num
  have hw (z : ℂ) (hz : z ∈ U) (him : z.im ≠ 0) : AnalyticAt ℂ (phaseRoot H) z := by
    have hs : z + 1 ∈ Complex.slitPlane := Or.inr (by simpa using him)
    have hh := Beta.analyticAt_sqrt_comp (x := z) (f := fun w : ℂ => w + 1)
      (analyticAt_id.fun_add analyticAt_const) hs
    have hr : AnalyticAt ℂ (fun w : ℂ => (w + 1) ^ (1 / 2 : ℂ)) z := by
      simpa only [Complex.sqrt, ← one_div] using hh
    exact (hr.fun_mul (hH z hz)).div_const
  constructor
  · exact hU.sdiff isClosed_singleton
  · refine ⟨by simp, ?_, ?_⟩
    · intro hz; exact (hreg 0 hz.1).1 rfl
    · intro hz; exact (hreg 1 hz.1).2 rfl
  · intro z hz him
    exact rawFrame_unit p hm (hw0 z hz.1 him) (hd z hz.1).2 (hE0 z hz.1)
      (Beta.sq_ne_zero_offReal him)
  · change DifferentiableOn ℂ (fun z => rawFrame p m (phaseRoot H z) (d z) (E z) z)
      {z : ℂ | z ∈ U \ {(-1 : ℂ)} ∧ z.im ≠ 0}
    apply rawFrame_differentiableOn p (U := {z : ℂ | z ∈ U \ {(-1 : ℂ)} ∧ z.im ≠ 0})
      (fun z hz => hz.2) hm
    · intro z hz
      exact (hw z hz.1.1 hz.2).differentiableAt.differentiableWithinAt
    · exact fun z hz => hw0 z hz.1.1 hz.2
    · exact fun z hz => (hd z hz.1.1).1.differentiableAt.differentiableWithinAt
    · exact fun z hz => (hE z hz.1.1).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx0 : x < 0 := by simpa using hleft (x : ℂ) hx.1
    have hxm : x ≠ -1 := by
      intro he
      apply hx.2
      simpa [he]
    by_cases hxm' : x < -1
    · exact physicalFrame_boundary_germ p t k hm true hxm'
        (hH x hx.1) (hH0 x hx.1) (hE x hx.1) (hE0 x hx.1)
    · exact physicalFrame_boundary_germ p t k hm false
        ⟨lt_of_le_of_ne (le_of_not_gt hxm') (Ne.symm hxm), hx0⟩
        (hH x hx.1) (hH0 x hx.1) (hE x hx.1) (hE0 x hx.1)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

