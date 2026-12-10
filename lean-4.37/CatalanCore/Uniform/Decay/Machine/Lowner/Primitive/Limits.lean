module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Asymptotic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Reflection
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Finite

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

open Filter Topology

private theorem reflect_tendsto_atBot (ξ : ℝ) :
    Tendsto (fun t : ℝ => 2*ξ-t) atBot atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_le_atBot (2*ξ-b)] with t ht
  linarith

 theorem term_residual_tendsto_atBot (ξ η x : ℝ) (hη : 0 < η) :
    Tendsto (fun t => term ξ η x t-2*(t-x)*Real.log (w ξ η x)) atBot (𝓝 (R ξ η x)) := by
  have h := ((term_tendsto_atTop ξ η (2*ξ-x) hη).comp (reflect_tendsto_atBot ξ)).neg
  simp only [neg_neg,R_reflect] at h
  convert h using 1
  funext t
  dsimp only [Function.comp_def]
  have hr := term_reflect ξ η x t hη
  linarith

private theorem chargeTrace_tendsto_atTop (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    Tendsto (fun t => (charges.map fun c => c.2*term ξ η c.1 t).sum)
      atTop (𝓝 (-radicalMoment ξ η charges)) := by
  induction charges with
  | nil => simpa [radicalMoment] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
  | cons c cs ih =>
    simpa only [List.map_cons,List.sum_cons,radicalMoment,neg_add,mul_neg] using
      ((term_tendsto_atTop ξ η c.1 hη).const_mul c.2).add ih

 theorem U_tendsto_atTop (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hR : radicalMoment ξ η charges=0) :
    Tendsto (U ξ η charges) atTop (𝓝 (L ξ η charges)) := by
  have h := (chargeTrace_tendsto_atTop ξ η charges hη).const_add (L ξ η charges)
  change Tendsto (fun t => L ξ η charges + (charges.map fun c => c.2*term ξ η c.1 t).sum) atTop (𝓝 (L ξ η charges))
  simpa only [hR,neg_zero,add_zero] using h

private theorem logarithmic_linear (ξ η t : ℝ) (charges : List (ℝ × ℝ)) :
    (charges.map fun c => c.2*(t-c.1)*Real.log (w ξ η c.1)).sum =
      t*logarithmicMoment ξ η charges-L ξ η charges := by
  induction charges with
  | nil => simp [logarithmicMoment,L]
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,logarithmicMoment,L] at ih ⊢
    rw [ih]
    ring

private theorem U_residual (ξ η t : ℝ) (charges : List (ℝ × ℝ))
    (hlog : logarithmicMoment ξ η charges=0) :
    U ξ η charges t = -L ξ η charges +
      (charges.map fun c => c.2*(term ξ η c.1 t-2*(t-c.1)*Real.log (w ξ η c.1))).sum := by
  have hs : (charges.map fun c => c.2*(term ξ η c.1 t-2*(t-c.1)*Real.log (w ξ η c.1))).sum =
      (charges.map fun c => c.2*term ξ η c.1 t).sum -
        2*(charges.map fun c => c.2*(t-c.1)*Real.log (w ξ η c.1)).sum := by
    clear hlog
    induction charges with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons,List.sum_cons]; rw [ih]; ring
  rw [hs,logarithmic_linear ξ η t charges,hlog]
  unfold U
  ring

private theorem residualTrace_tendsto_atBot (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    Tendsto (fun t => (charges.map fun c => c.2*(term ξ η c.1 t-2*(t-c.1)*Real.log (w ξ η c.1))).sum)
      atBot (𝓝 (radicalMoment ξ η charges)) := by
  induction charges with
  | nil => simpa [radicalMoment] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0))
  | cons c cs ih =>
    simpa only [List.map_cons,List.sum_cons,radicalMoment] using
      ((term_residual_tendsto_atBot ξ η c.1 hη).const_mul c.2).add ih

 theorem U_tendsto_atBot (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hR : radicalMoment ξ η charges=0) (hlog : logarithmicMoment ξ η charges=0) :
    Tendsto (U ξ η charges) atBot (𝓝 (-L ξ η charges)) := by
  have h := (residualTrace_tendsto_atBot ξ η charges hη).const_add (-L ξ η charges)
  have he : U ξ η charges = fun t => -L ξ η charges +
      (charges.map fun c => c.2*(term ξ η c.1 t-2*(t-c.1)*Real.log (w ξ η c.1))).sum := by
    funext t
    exact U_residual ξ η t charges hlog
  rw [he]
  simpa only [hR,add_zero] using h

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


