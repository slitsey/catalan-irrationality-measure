module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.LocalPullback

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex
open CatalanCore.Uniform.Decay.Machine.RH

 theorem square_chart_analytic {f : ℂ → ℂ} {e : ℝ} (hf : AnalyticAt ℂ f e) : HasSquareChart f e :=
    square_chart_of_germ hf (Filter.Eventually.of_forall (fun _ _ _ => rfl))

 theorem square_chart_half_term {b : ℂ → ℂ} {e : ℝ} (hb : AnalyticAt ℂ b e)
    {s : ℂ} (hs : s=(1/2 : ℂ) ∨ s=(-1/2 : ℂ)) :
    HasSquareChart (fun z => b z*(z-e)^s) e := by
  let P : ℂ → ℂ := fun w => (e : ℂ)+w^2
  have hP : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_id.pow 2)
  have hP0 : P 0=(e : ℂ) := by simp [P]
  have hbc : AnalyticAt ℂ (fun w => b (P w)) 0 := by
    simpa only [Function.comp_def] using hb.comp_of_eq hP hP0
  rcases hs with rfl | rfl
  · refine ⟨fun w => 2*w^2*b (P w),(analyticAt_const.mul (analyticAt_id.pow 2)).mul hbc,?_⟩
    apply Filter.Eventually.of_forall
    intro w hre him
    have hp : (w^2)^(1/2 : ℂ)=w := by simpa only [one_div] using Complex.sq_cpow_two_inv hre
    change 2*w*(b (P w)*((e : ℂ)+w^2-e)^(1/2 : ℂ))=2*w^2*b (P w)
    rw [add_sub_cancel_left,hp]
    ring
  · refine ⟨fun w => 2*b (P w),analyticAt_const.mul hbc,?_⟩
    apply Filter.Eventually.of_forall
    intro w hre him
    have hp : (w^2)^(1/2 : ℂ)=w := by simpa only [one_div] using Complex.sq_cpow_two_inv hre
    have hn : w ≠ 0 := by intro he; subst w; simpa using hre
    have hs : (-1/2 : ℂ)=-(1/2 : ℂ) := by ring
    change 2*w*(b (P w)*((e : ℂ)+w^2-e)^(-1/2 : ℂ))=2*b (P w)
    rw [add_sub_cancel_left,hs,Complex.cpow_neg,hp]
    field_simp
    <;> ring

 theorem MeetAt.square_charts {f g : ℂ → ℂ} {e : ℝ} {s : ℂ}
    (hm : MeetAt s e f g) (hs : s=(1/2 : ℂ) ∨ s=(-1/2 : ℂ)) :
    HasSquareChart f e ∧ HasSquareChart g e := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hm
  have hfa := square_chart_analytic ha
  have hfb := square_chart_half_term hb hs
  have he' : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im →
      f z=a z+b z*(z-e)^s ∧ g z=a z-b z*(z-e)^s := by
    simpa only [nhdsWithin,eventually_inf_principal,mem_compl_iff,mem_singleton_iff] using he
  constructor
  · apply (hfa.add hfb).congr
    filter_upwards [he'] with z hz hn hi
    exact (hz hn hi).1.symm
  · apply (hfa.sub hfb).congr
    filter_upwards [he'] with z hz hn hi
    exact (hz hn hi).2.symm

 theorem PoleAt.cancel_square_chart {f : ℂ → ℂ} {e c : ℝ} (hp : PoleAt c e f) :
    HasSquareChart (fun z => f z-(c : ℂ)/(z-e)) e := by
  obtain ⟨a,ha,he⟩ := hp
  apply square_chart_of_germ ha
  have he' : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im → f z=(c : ℂ)/(z-e)+a z := by
    simpa only [nhdsWithin,eventually_inf_principal,mem_compl_iff,mem_singleton_iff] using he
  filter_upwards [he'] with z hz hn hi
  rw [hz hn hi]
  ring

 theorem PoleAt.zero_square_chart {f : ℂ → ℂ} {e : ℝ} (hp : PoleAt 0 e f) : HasSquareChart f e := by
  simpa only [Complex.ofReal_zero,zero_div,sub_zero] using PoleAt.cancel_square_chart hp

#print axioms MeetAt.square_charts
#print axioms PoleAt.cancel_square_chart
end CatalanCore.Uniform.Root.G239.Curve
