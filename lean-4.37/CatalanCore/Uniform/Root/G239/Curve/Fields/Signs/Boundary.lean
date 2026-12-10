module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Bornology
open CatalanCore.Uniform.Decay.Machine.RH

theorem AlgebraicData.continuous_G {P : CatalanMeasure.Parametric.Parameters} (d : AlgebraicData P) :
    Continuous (fun p : ℂ × ℂ => d.G p.1 p.2) := by
  have he (s t : ℂ) : d.G s t =
      t^3*(t-1)^3*(t+1)*s^4 -
      (((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)*t^3*(t-1)^2*(t+1) -
        ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)*t^2*(t-1)^3*(t+1))*s^3 +
      (t*(t-1)*d.N2 t)*s^2 - d.N3 t*s + d.N4 t := by
    simp only [AlgebraicData.G,AlgebraicData.GPolynomial,Polynomial.eval_add,
      Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  have hf : (fun p : ℂ × ℂ => d.G p.1 p.2) = (fun p : ℂ × ℂ =>
      p.2^3*(p.2-1)^3*(p.2+1)*p.1^4 -
      (((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)*p.2^3*(p.2-1)^2*(p.2+1) -
        ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)*p.2^2*(p.2-1)^3*(p.2+1))*p.1^3 +
      (p.2*(p.2-1)*d.N2 p.2)*p.1^2 - d.N3 p.2*p.1 + d.N4 p.2) := by
    funext p
    exact he p.1 p.2
  rw [hf]
  unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4
  fun_prop

theorem SheetFields.trace_continuousAt {P : CatalanMeasure.Parametric.Parameters}
    {d : AlgebraicData P} {e : Ends} {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (k : Fin 4) :
    ContinuousAt (fun t : ℝ => y k (t : ℂ)) x := by
  obtain ⟨F,hF,hEq⟩ := (hy.y_real I x hx hx0 k).1
  have heqx : y k (x : ℂ) = F x := (mem_of_mem_nhds hEq) (by simp)
  have ht := hF.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto x)
  rw [← heqx] at ht
  apply ht.congr'
  have he := (Complex.continuous_ofReal.tendsto x).eventually hEq
  filter_upwards [he] with t ht
  exact (ht (by simp)).symm

theorem SheetFields.quartic_real {P : CatalanMeasure.Parametric.Parameters}
    {d : AlgebraicData P} {e : Ends} {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (k : Fin 4) :
    d.G (y k x) x = 0 := by
  obtain ⟨F,hF,hEq⟩ := (hy.y_real I x hx hx0 k).1
  have heqx : y k (x : ℂ) = F x := (mem_of_mem_nhds hEq) (by simp)
  have hG : ContinuousAt (fun z : ℂ => d.G (F z) z) (x : ℂ) := by
    simpa only [Function.comp_def,id_eq] using d.continuous_G.continuousAt.comp
      (hF.continuousAt.prodMk continuousAt_id)
  let γ : ℝ → ℂ := fun t => (x : ℂ)+(t : ℂ)*Complex.I
  have hc : Continuous γ := by fun_prop
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    simpa only [γ,Complex.ofReal_zero,zero_mul,add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlim := hG.tendsto.comp hγ
  change Tendsto (fun t : ℝ => d.G (F (γ t)) (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (d.G (F x) x)) at hlim
  have hevent : (fun t : ℝ => d.G (F (γ t)) (γ t)) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : ℂ)) := by
    filter_upwards [hγ.eventually hEq, self_mem_nhdsWithin] with t ht hpos
    have him : 0 < (γ t).im := by simpa [γ] using hpos
    have hr := hy.quartic k (γ t) him
    rw [ht him.le] at hr
    exact hr
  have hr : d.G (F x) x = 0 := tendsto_nhds_unique (hlim.congr' hevent) tendsto_const_nhds
  rw [← heqx] at hr
  exact hr

#print axioms SheetFields.trace_continuousAt
#print axioms SheetFields.quartic_real
end CatalanCore.Uniform.Root.G239.Curve

