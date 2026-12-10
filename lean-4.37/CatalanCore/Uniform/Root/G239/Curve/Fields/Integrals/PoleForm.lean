module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.CorrectionForm

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem EndFields.corrected_square_chart_zero {P : Parameters} {e : Ends} {y : Fin 4 → ℂ → ℂ}
    (he : EndFields P e y) (k : Fin 4) : HasSquareChart (correctedSheet P y k) 0 := by
  have hd1 (a : ℂ) : HasSquareChart (fun z : ℂ => a/(z-1)) 0 :=
    square_chart_analytic (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num))
  fin_cases k
  · convert (PoleAt.cancel_square_chart he.end_zero.1).add
      ((inverse_root_square_chart (P.g0/P.n0 : ℝ) 0).sub (hd1 (P.h0/P.n0 : ℝ))) using 1
    funext z
    simp [correctedSheet]
    <;> push_cast
    <;> ring
  · convert (PoleAt.cancel_square_chart he.end_zero.2.1).add
      (((inverse_root_square_chart (P.g0/P.n0 : ℝ) 0).neg).sub (hd1 (P.h0/P.n0 : ℝ))) using 1
    funext z
    simp [correctedSheet]
    <;> push_cast
    <;> ring
  · convert PoleAt.zero_square_chart he.end_zero.2.2.1 using 1
    funext z
    simp [correctedSheet]
  · convert (PoleAt.cancel_square_chart he.end_zero.2.2.2).add (hd1 (P.q0/P.n0 : ℝ)) using 1
    funext z
    simp [correctedSheet]
    <;> push_cast
    <;> ring

 theorem EndFields.corrected_square_chart_one {P : Parameters} {e : Ends} {y : Fin 4 → ℂ → ℂ}
    (he : EndFields P e y) (k : Fin 4) : HasSquareChart (correctedSheet P y k) 1 := by
  obtain ⟨a,b,ha,hb,hex⟩ := he.end_one.2.2
  have heq : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), z ≠ 1 → 0 ≤ z.im →
      y 0 z=(P.h0/P.n0 : ℝ)/(z-1)+a z+b z*(z-1)^(-1/2 : ℂ) ∧
      y 1 z=(P.h0/P.n0 : ℝ)/(z-1)+a z-b z*(z-1)^(-1/2 : ℂ) := by
    simpa only [nhdsWithin,eventually_inf_principal,mem_compl_iff,mem_singleton_iff] using hex
  have hplus : HasSquareChart (fun z => y 0 z-(P.h0/P.n0 : ℝ)/(z-1)) 1 := by
    apply ((square_chart_analytic ha).add (square_chart_half_term hb (Or.inr rfl))).congr
    filter_upwards [heq] with z hz hn hi
    rw [(hz hn hi).1]
    simp only [Complex.ofReal_one]
    ring
  have hminus : HasSquareChart (fun z => y 1 z-(P.h0/P.n0 : ℝ)/(z-1)) 1 := by
    apply ((square_chart_analytic ha).sub (square_chart_half_term hb (Or.inr rfl))).congr
    filter_upwards [heq] with z hz hn hi
    rw [(hz hn hi).2]
    simp only [Complex.ofReal_one]
    ring
  have hd0 (a : ℂ) : HasSquareChart (fun z : ℂ => a/z) 1 :=
    square_chart_analytic (analyticAt_const.div analyticAt_id (by norm_num))
  fin_cases k
  · convert (hplus.add (inverse_root_square_chart (P.g0/P.n0 : ℝ) 1)).add
      (hd0 ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ)) using 1
    funext z
    simp [correctedSheet]
    <;> ring
  · convert (hminus.sub (inverse_root_square_chart (P.g0/P.n0 : ℝ) 1)).add
      (hd0 ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ)) using 1
    funext z
    simp [correctedSheet]
    <;> ring
  · convert PoleAt.zero_square_chart he.end_one.1 using 1
    funext z
    simp [correctedSheet]
  · convert (PoleAt.cancel_square_chart he.end_one.2.1).add (hd0 (P.b0/P.n0 : ℝ)) using 1
    funext z
    simp [correctedSheet]
    <;> push_cast
    <;> ring

#print axioms EndFields.corrected_square_chart_zero
#print axioms EndFields.corrected_square_chart_one
end CatalanCore.Uniform.Root.G239.Curve
