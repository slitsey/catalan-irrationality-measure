module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.BoundaryPrimitive

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex

 def HasSquareChart (f : ℂ → ℂ) (e : ℝ) : Prop := ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧
    ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), 0 < w.re → 0 < w.im → 2*w*f ((e : ℂ)+w^2)=Q w

 theorem HasSquareChart.add {f g : ℂ → ℂ} {e : ℝ} (hf : HasSquareChart f e) (hg : HasSquareChart g e) :
    HasSquareChart (fun z => f z+g z) e := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun w => F w+G w,hF.add hG,?_⟩
  filter_upwards [heF,heG] with w hw hw' hre him
  rw [mul_add,hw hre him,hw' hre him]

 theorem HasSquareChart.neg {f : ℂ → ℂ} {e : ℝ} (hf : HasSquareChart f e) :
    HasSquareChart (fun z => -f z) e := by
  obtain ⟨F,hF,heF⟩ := hf
  refine ⟨fun w => -F w,hF.neg,?_⟩
  filter_upwards [heF] with w hw hre him
  rw [mul_neg,hw hre him]

 theorem HasSquareChart.sub {f g : ℂ → ℂ} {e : ℝ} (hf : HasSquareChart f e) (hg : HasSquareChart g e) :
    HasSquareChart (fun z => f z-g z) e := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

 theorem square_chart_of_germ {f F : ℂ → ℂ} {e : ℝ} (hF : AnalyticAt ℂ F e)
    (heq : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im → f z=F z) :
    HasSquareChart f e := by
  let P : ℂ → ℂ := fun w => (e : ℂ)+w^2
  have hP : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_id.pow 2)
  have hP0 : P 0=(e : ℂ) := by simp [P]
  have hFC : AnalyticAt ℂ (fun w => F (P w)) 0 := by
    simpa only [Function.comp_def] using hF.comp_of_eq hP hP0
  have hPt : Tendsto P (𝓝 (0 : ℂ)) (𝓝 (e : ℂ)) := by
    simpa only [hP0] using hP.continuousAt.tendsto
  refine ⟨fun w => 2*w*F (P w),(analyticAt_const.mul analyticAt_id).mul hFC,?_⟩
  filter_upwards [hPt.eventually heq] with w hw hre him
  have hPu : 0 ≤ (P w).im := by
    dsimp [P]
    simp only [add_im,ofReal_im,pow_two,mul_im,zero_add]
    nlinarith [mul_pos hre him]
  have hPn : P w ≠ (e : ℂ) := by
    intro he
    have hs : w^2=0 := by dsimp [P] at he; linear_combination he
    have hw0 : w=0 := sq_eq_zero_iff.mp hs
    subst w; simpa using hre
  exact congrArg (fun z : ℂ => 2*w*z) (hw hPn hPu)

 theorem HasSquareChart.primitive_limit {f g : ℂ → ℂ} {e : ℝ} (hf : HasSquareChart f e)
    (hg : ∀ z : ℂ, 0 < z.im → HasDerivAt g (f z) z) :
    ∃ L : ℂ, Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 L) := by
  obtain ⟨Q,hQ,he⟩ := hf
  exact primitive_limit_of_square_chart hg hQ he

#print axioms square_chart_of_germ
end CatalanCore.Uniform.Root.G239.Curve
