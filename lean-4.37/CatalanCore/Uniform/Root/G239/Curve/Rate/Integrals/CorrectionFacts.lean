module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CorrectionTerms
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JetHalfIntegral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

 theorem correctionCheck_conditions {bases : Powers} {width scale n : ℕ} {d : Normalized}
    {params : ParameterJets} {input : RootInput} {errorDen den : ℕ} {num : ℤ}
    (h : correctionComponentCheck bases width scale n d params input errorDen num den=true) :
    let ts := correctionJets bases width scale d params input
    let t := rootTerm bases scale ts
    let b := (t 1).fineBound bases width scale
    let c := (t 2).coarseBound bases width scale
    let dd := (t 3).coarseBound bases width scale
    let e := (t 4).coarseBound bases width scale
    let r := input.radiusDenominator
    input.approximation.valid=true ∧ input.inverse.valid=true ∧
      (t 0).fineCheck width=true ∧ (t 1).fineCheck width=true ∧
      (t 2).coarseCheck width=true ∧ (t 3).coarseCheck width=true ∧ (t 4).coarseCheck width=true ∧
      (t 5).fineCheck width=true ∧
      0<scale ∧ 0<r ∧ 0<errorDen ∧ 0<den ∧
      errorDen*(b*r^3+c*r^2+dd*r+e)≤ scale*r^4 ∧
      (n:ℤ)*jetHalfUpper bases width scale (t 5)*(den:ℤ)≤num*(scale:ℤ) := by
  simpa only [correctionComponentCheck,correctionJets,correctionTerms,rootTerms,rootTerm,
    List.getD_cons_zero,List.getD_cons_succ,jetHalfUpper,
    Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

 theorem correction_error_ratio (b c d e r scale errorDen : ℕ)
    (hr : 0<r) (hs : 0<scale) (he : 0<errorDen)
    (h : errorDen*(b*r^3+c*r^2+d*r+e)≤ scale*r^4) :
    (b:ℝ)/(scale:ℝ)*(1/(r:ℝ))+(c:ℝ)/(scale:ℝ)*(1/(r:ℝ))^2+
      (d:ℝ)/(scale:ℝ)*(1/(r:ℝ))^3+(e:ℝ)/(scale:ℝ)*(1/(r:ℝ))^4 ≤ 1/(errorDen:ℝ) := by
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hsR : (0:ℝ)<scale := by exact_mod_cast hs
  have heR : (0:ℝ)<errorDen := by exact_mod_cast he
  have hcast : (errorDen:ℝ)*((b:ℝ)*(r:ℝ)^3+(c:ℝ)*(r:ℝ)^2+(d:ℝ)*(r:ℝ)+e)≤
      (scale:ℝ)*(r:ℝ)^4 := by exact_mod_cast h
  have hnum : ((b:ℝ)*(r:ℝ)^3+(c:ℝ)*(r:ℝ)^2+(d:ℝ)*(r:ℝ)+e)/
      ((scale:ℝ)*(r:ℝ)^4) ≤ 1/(errorDen:ℝ) := by
    apply (div_le_div_iff₀ (mul_pos hsR (pow_pos hrR _)) heR).mpr
    simpa only [one_mul,mul_one,mul_comm] using hcast
  convert hnum using 1
  field_simp
  <;> ring

 theorem scaled_integral_limit (I : ℝ) (J num : ℤ) (n scale den : ℕ)
    (hs : 0<scale) (hd : 0<den) (hI : I≤(J:ℝ)/(scale:ℝ))
    (h : (n:ℤ)*J*(den:ℤ)≤num*(scale:ℤ)) :
    (n:ℝ)*I ≤ (num:ℝ)/(den:ℝ) := by
  have hsR : (0:ℝ)<scale := by exact_mod_cast hs
  have hdR : (0:ℝ)<den := by exact_mod_cast hd
  have hcast : (n:ℝ)*(J:ℝ)*(den:ℝ)≤(num:ℝ)*(scale:ℝ) := by exact_mod_cast h
  calc
    _ ≤ (n:ℝ)*((J:ℝ)/(scale:ℝ)) := mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg _)
    _ = ((n:ℝ)*(J:ℝ))/(scale:ℝ) := by ring
    _ ≤ _ := (div_le_div_iff₀ hsR hdR).mpr hcast

#print axioms correctionCheck_conditions
#print axioms correction_error_ratio
#print axioms scaled_integral_limit
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

