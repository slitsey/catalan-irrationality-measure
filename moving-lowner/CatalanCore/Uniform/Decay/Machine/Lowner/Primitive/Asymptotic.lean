module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Log
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

open Filter Topology

 theorem w_tendsto_atTop (ξ η : ℝ) (hη : 0 < η) : Tendsto (w ξ η) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (η*b+ξ)] with t ht
  have hr := R_positive ξ η t hη
  unfold w
  apply (le_div_iff₀ hη).mpr
  linarith

 theorem w_inv_tendsto_zero (ξ η : ℝ) (hη : 0 < η) :
    Tendsto (fun t => (w ξ η t)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (w_tendsto_atTop ξ η hη)

private noncomputable def logFraction (b s : ℝ) : ℝ := Real.log ((1-b*s)/(1+s/b))

private theorem logFraction_hasDerivAt (b : ℝ) :
    HasDerivAt (logFraction b) (-b-1/b) 0 := by
  unfold logFraction
  have hn : HasDerivAt (fun s : ℝ => 1-b*s) (-b) 0 := by
    simpa only [Pi.sub_apply,zero_sub,mul_one,id_eq] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul b)
  have hd : HasDerivAt (fun s : ℝ => 1+s/b) (1/b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const b).const_add 1
  have h := (hn.div hd (by simp)).log (by simp)
  simpa using h

private theorem logFraction_div_tendsto (b : ℝ) :
    Tendsto (fun s => logFraction b s/s) (𝓝[≠] 0) (𝓝 (-b-1/b)) := by
  have h := (logFraction_hasDerivAt b).tendsto_slope_zero
  simpa [logFraction,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

 theorem term_tendsto_atTop (ξ η x : ℝ) (hη : 0 < η) :
    Tendsto (term ξ η x) atTop (𝓝 (-R ξ η x)) := by
  let b := w ξ η x
  have hb : 0 < b := w_positive ξ η x hη
  have hs := w_inv_tendsto_zero ξ η hη
  have hsne : Tendsto (fun t => (w ξ η t)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hs,Eventually.of_forall (fun t => by
      simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using
        inv_ne_zero (ne_of_gt (w_positive ξ η t hη)))⟩
  have hquot := (logFraction_div_tendsto b).comp hsne
  have hell (t : ℝ) : ell ξ η x t = logFraction b (w ξ η t)⁻¹ := by
    have hpw := w_positive ξ η t hη
    have ha := ne_of_gt hpw
    have hd := ne_of_gt (logDen_positive ξ η x t hη)
    have he : (1+(w ξ η t)⁻¹/b) ≠ 0 := by positivity
    unfold ell logFraction
    rw [Real.log_abs]
    congr 1
    dsimp [b] at *
    field_simp [ha,ne_of_gt hb,hd,he]
    <;> ring
  have helllim : Tendsto (fun t => ell ξ η x t/(w ξ η t)⁻¹) atTop (𝓝 (-b-1/b)) := by
    simpa only [Function.comp_def,← hell] using hquot
  have hm (t : ℝ) : (t-x)/w ξ η t =
      (ξ-x)*(w ξ η t)⁻¹+η/2*(1-((w ξ η t)⁻¹)^2) := by
    have hpw := w_positive ξ η t hη
    have ha := ne_of_gt hpw
    have htx : t-ξ = η/2*(w ξ η t-(w ξ η t)⁻¹) := by
      rw [w_sub_inv ξ η t hη]
      field_simp [ne_of_gt hη]
      <;> ring
    calc
      _ = ((ξ-x)+η/2*(w ξ η t-(w ξ η t)⁻¹))/w ξ η t := by rw [← htx] <;> ring
      _ = _ := by field_simp [ha] <;> ring
  have hmlim : Tendsto (fun t => (t-x)/w ξ η t) atTop (𝓝 (η/2)) := by
    have h1 := hs.const_mul (ξ-x)
    have h2 := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub (hs.pow 2)).const_mul (η/2)
    have h := h1.add h2
    convert h using 1
    · funext t
      exact hm t
    · ring
  have hconstant : η/2*(-b-1/b) = -R ξ η x := by
    have hsum : b+1/b = 2*R ξ η x/η := by simpa only [one_div] using w_add_inv ξ η x hη
    calc
      _ = -(η/2*(b+1/b)) := by ring
      _ = _ := by rw [hsum]; field_simp [ne_of_gt hη] <;> ring
  have h := hmlim.mul helllim
  rw [hconstant] at h
  convert h using 1
  funext t
  unfold term
  field_simp [ne_of_gt (w_positive ξ η t hη)]
  <;> ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive



