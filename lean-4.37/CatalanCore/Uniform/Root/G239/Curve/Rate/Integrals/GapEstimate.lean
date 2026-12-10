module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.G239CorrectedRoot
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CorrectionComponentFormula
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.ZeroCorrectionChecks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.OneCorrectionChecks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PrimitiveDerivativeBound
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.Values
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SemanticInputs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Continuity
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CubicBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensReal

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.RH
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

 theorem family_height_gap (t : NodeParameter) (C : CatalanCore.Uniform.Decay.Machine.RH.Curve CatalanCore.GNV.g239)
    (hCy : C.y=(familyPrepared t).y) :
    height₁ C (familyData t).w-height₀ C (familyData t).w≤-65.6 := by
  let τ := cubicPath (familyData t).w
  let dt := cubicDerivative (familyData t).w
  let F : ℝ → ℝ := fun s => height₁ C (τ s)-height₀ C (τ s)
  let D : ℝ → ℝ := fun s => 232*((C.y 1 (τ s)-C.y 0 (τ s))*dt s).re
  let f : RootInput → ℝ → ℝ := fun input s => 232*((familyCorrectionTerms t input s).getD 5 0).re
  have hτ : Continuous τ := cubicPath_continuous _
  have hτ0 : (τ 0).im=0 ∧ 0<(τ 0).re ∧ (τ 0).re<1 := by simp [τ,cubicPath_zero]; norm_num
  have hτ1 : (τ 1).im=0 ∧ -1<(τ 1).re ∧ (τ 1).re<0 := by simp [τ,cubicPath_one]; norm_num
  have hτi (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : 0<(τ s).im :=
    cubicPath_im_pos _ (familyData_im t) s hs
  have hF : ContinuousOn F (Icc (0:ℝ) (1/2:ℝ)) := by
    have h0 := heightPart_path_continuousOn C 0 hτ hτ0 hτ1 hτi
    have h1 := heightPart_path_continuousOn C 1 hτ hτ0 hτ1 hτi
    change ContinuousOn (fun s => height₁ C (τ s)) (Icc 0 1) at h1
    change ContinuousOn (fun s => height₀ C (τ s)) (Icc 0 1) at h0
    exact (h1.sub h0).mono (by intro s hs; exact ⟨hs.1,hs.2.trans (by norm_num)⟩)
  have hD (s : ℝ) (hs : s∈Ioo (0:ℝ) (1/2:ℝ)) : HasDerivAt F (D s) s := by
    have hi : s∈Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans (by norm_num)⟩
    have h0 := heightPart_hasDerivAt C (familyEnds_regular t).admissible (cubicPath_hasDerivAt _ s) (hτi s hi) 0
    have h1 := heightPart_hasDerivAt C (familyEnds_regular t).admissible (cubicPath_hasDerivAt _ s) (hτi s hi) 1
    have hh := h1.sub h0
    change HasDerivAt F _ s at hh
    convert hh using 1
    simp only [D,dt,τ,Complex.sub_re,Complex.mul_re,Complex.sub_im]
    norm_num [CatalanCore.GNV.g239]
    ring
  have hf (input : RootInput) : Continuous (f input) :=
    continuous_const.mul (Complex.continuous_re.comp (familyCorrectionTerms_continuous t input 5))
  have hbound (input : RootInput) (errorDen den : ℕ) (num : ℤ)
      (hbU : input.approximation.bits=0) (hbJ : input.inverse.bits=0)
      (hc : correctionComponentCheck unitBases 2048 unitScale 232 unitNormalized
        familyParameterJets input errorDen num den=true) :
      (∫ s in (0:ℝ)..(1/2:ℝ), f input s)≤(num:ℝ)/(den:ℝ) := by
    rw [show f input=(fun s => 232*((familyCorrectionTerms t input s).getD 5 0).re) from rfl,
      intervalIntegral.integral_const_mul]
    exact family_correction_integral_bound t input hbU hbJ errorDen den num hc
  obtain ⟨u0,u3,hu0,hu3,hclose,hys⟩ := family_sheet_enclosures t
  have herr (s : ℝ) (hs : s∈Ioo (0:ℝ) (1/2:ℝ)) :
      ‖D s-(f zeroRoot s+f oneRoot s)‖≤(232*16/200000)*(1/2-s)+(232*16/5000000) := by
    have hi : s∈Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans (by norm_num)⟩
    have hscc : s∈Icc (0:ℝ) 1 := ⟨hi.1.le,hi.2.le⟩
    have hquartic (k : Fin 4) : (familyData t).G (C.y k (τ s)) (τ s)=0 := by
      have hh := (familyPrepared t).sheets.quartic k (τ s) (hτi s hi)
      rw [familyPrepared_data] at hh
      simpa only [hCy] using hh
    have hy0 : C.y 0 (τ s)=(familyData t).yw+((s-1/2:ℝ):ℂ)*u0 s := by
      simpa only [hCy] using (hys s hi).1
    have hroot0 := pathRoot_of_physical_zero t zeroRoot s (ne_of_lt hs.2) (u0 s) (by
      change (familyData t).G ((familyData t).yw+((s-1/2:ℝ):ℂ)*u0 s) (τ s)=0
      rw [← hy0]; exact hquartic 0)
    have hroot1 := pathRoot_of_physical_zero t oneRoot s (ne_of_lt hs.2) (C.y 1 (τ s)) (hquartic 1)
    have he0 := family_corrected_root_error t zeroRoot rfl rfl 200000 1000 (-107560)
      zeroCorrection_checked s hscc (u0 s) hroot0 (hclose s hscc).1
    have he1 := family_corrected_root_error t oneRoot rfl rfl 5000000 1000 41951
      oneCorrection_checked s hscc (C.y 1 (τ s)) hroot1 (by simpa [hCy,τ,oneRoot,oneApprox] using (hclose s hscc).2.1)
    have hb := gap_derivative_error 232 s (1/2) (1/200000) (1/5000000) 16
      (C.y 1 (τ s)) (familyData t).yw (u0 s) (correctedApprox t zeroRoot s)
      (correctedApprox t oneRoot s) (dt s) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      he0 he1 (cubicDerivative_norm_le_sixteen (familyData_w_norm_le_two t) hscc)
    dsimp only [D,f]
    rw [hy0,correction_component_formula,correction_component_formula]
    change ‖232*((C.y 1 (τ s)-((familyData t).yw+((s-1/2:ℝ):ℂ)*u0 s))*dt s).re-
      (232*((-((s-1/2:ℝ):ℂ)*correctedApprox t zeroRoot s)*dt s).re+
       232*((correctedApprox t oneRoot s-(familyData t).yw)*dt s).re)‖≤_
    have hab : |s-1/2|=1/2-s := by rw [abs_of_neg (sub_neg.mpr hs.2)]; ring
    simpa only [hab,mul_one_div] using hb
  have hmain := primitive_half_bound_derivative F D (f zeroRoot) (f oneRoot)
    (-107560/1000) (41951/1000) (232*16/200000) (232*16/5000000)
    hF hD (hf _) (hf _) (by simpa using hbound zeroRoot 200000 1000 (-107560) rfl rfl zeroCorrection_checked)
    (by simpa using hbound oneRoot 5000000 1000 41951 rfl rfl oneCorrection_checked) herr
  have hF0 : F 0=0 := by
    dsimp only [F,τ]
    rw [cubicPath_zero,height_difference]
    have hfree := C.lensPhase_eq_zero_on_free (1/2) (show (1/2:ℝ)∈Icc C.cb 1 by
      constructor <;> linarith [C.order.2.2.1])
    simpa using congrArg (fun x : ℝ => (CatalanCore.GNV.g239.n0:ℝ)*x) hfree
  rw [hF0,sub_zero] at hmain
  have hh : F (1/2)=height₁ C (familyData t).w-height₀ C (familyData t).w := by
    simp only [F,τ,cubicPath_half]
  rw [hh] at hmain
  norm_num at hmain ⊢
  linarith

#print axioms family_height_gap
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals



