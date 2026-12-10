module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfDefs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.MidpointChecks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.RootCheckSound
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Checks
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputMeaning
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelPoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

theorem input_midpoint_complex (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0) :
    inputFunction p (1/2)=KernelPoint.complexPair (midpointRaw p)/(2*(unitScale:ℂ)) := by
  have hv : KernelPoint.meaning p Complex.I=Packed.polyValue p Complex.I := by
    rw [KernelPoint.meaning,Packed.loadPolynomial_valid p hp]
    rfl
  have ht := KernelPoint.point_eval p
  rw [hv] at ht
  have he : CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients.normalizer p.point=KernelPoint.complexPair (midpointRaw p) := by
    simp only [Kernel.Poly.point,CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients.normalizer,midpointRaw,
      KernelPoint.complexPair,hb,pow_zero,Rat.cast_div,Rat.cast_intCast,Rat.cast_one,div_one]
  rw [he] at ht
  have hc := circleInput_coordinate p hp hb (1/2) Complex.I (by simp)
    (by norm_num [Complex.inv_I])
  have hr : circleInput p Complex.I=Packed.polyValue p Complex.I/(2*(unitScale:ℂ)) := by
    simp only [circleInput,Packed.polyValue,hb,pow_zero,div_one]
    ring
  rw [hr,← ht] at hc
  exact hc.symm

theorem halfMiddleRational_meaning (k : Fin 4) :
    (halfMiddleCentre k).re=((halfMiddleRational k).1:ℝ) ∧
    (halfMiddleCentre k).im=((halfMiddleRational k).2:ℝ) := by
  have h0 := input_midpoint_complex Arithmetic.H0.approximation (unitCheck_valid Arithmetic.H0.checked).1 rfl
  have h1 := input_midpoint_complex Arithmetic.H1.approximation (unitCheck_valid Arithmetic.H1.checked).1 rfl
  have h2 := input_midpoint_complex Arithmetic.H2.approximation (unitCheck_valid Arithmetic.H2.checked).1 rfl
  have hS : (unitScale:ℝ)≠0 := by exact_mod_cast (by decide : unitScale≠0)
  change seedFunction Arithmetic.H0.approximation (1/2)=_ at h0
  change seedFunction Arithmetic.H1.approximation (1/2)=_ at h1
  change seedFunction Arithmetic.H2.approximation (1/2)=_ at h2
  fin_cases k <;>
    simp [halfMiddleCentre,halfPhysical,halfApprox,halfReference,rootSum,infinityPath,
      h0,h1,h2,halfMiddleRational,midpointRational,KernelPoint.complexPair,
      AlgebraicData.a1,AlgebraicData.beta,AlgebraicData.a2,AlgebraicData.a3,AlgebraicData.b1,
      AlgebraicData.b2,CatalanCore.GNV.g239,Complex.div_re,Complex.div_im,Complex.normSq]
  all_goals norm_num [Fin.sum_univ_succ,h0,h1,h2,KernelPoint.complexPair,
    Complex.div_re,Complex.div_im,Complex.normSq]
  all_goals constructor <;> push_cast <;> field_simp [hS] <;> ring

theorem half_middle_fourth_separated (i : Fin 3) :
    (1/100:ℝ)<‖halfMiddleCentre 3-halfMiddleCentre i.castSucc‖ := by
  obtain ⟨h0,h1,h2⟩ := half_middle_separation_checked
  have hR (k : Fin 4) := halfMiddleRational_meaning k
  fin_cases i
  · have hh : (1/100:ℝ)<(halfMiddleCentre 3).re-(halfMiddleCentre 0).re := by
      rw [(hR 3).1,(hR 0).1]
      have hx := (Rat.cast_lt (K:=ℝ)).mpr h0
      simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx
    change (1/100:ℝ)<‖halfMiddleCentre 3-halfMiddleCentre 0‖
    have hn : (halfMiddleCentre 3).re-(halfMiddleCentre 0).re≤‖halfMiddleCentre 3-halfMiddleCentre 0‖ := by
      simpa only [Complex.sub_re] using (le_abs_self (halfMiddleCentre 3-halfMiddleCentre 0).re).trans (Complex.abs_re_le_norm _)
    exact hh.trans_le hn
  · have hh : (1/100:ℝ)<(halfMiddleCentre 3).re-(halfMiddleCentre 1).re := by
      rw [(hR 3).1,(hR 1).1]
      have hx := (Rat.cast_lt (K:=ℝ)).mpr h1
      simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx
    change (1/100:ℝ)<‖halfMiddleCentre 3-halfMiddleCentre 1‖
    have hn : (halfMiddleCentre 3).re-(halfMiddleCentre 1).re≤‖halfMiddleCentre 3-halfMiddleCentre 1‖ := by
      simpa only [Complex.sub_re] using (le_abs_self (halfMiddleCentre 3-halfMiddleCentre 1).re).trans (Complex.abs_re_le_norm _)
    exact hh.trans_le hn
  · have hh : (1/100:ℝ)<(halfMiddleCentre 3).im-(halfMiddleCentre 2).im := by
      rw [(hR 3).2,(hR 2).2]
      have hx := (Rat.cast_lt (K:=ℝ)).mpr h2
      simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx
    change (1/100:ℝ)<‖halfMiddleCentre 3-halfMiddleCentre 2‖
    have hn : (halfMiddleCentre 3).im-(halfMiddleCentre 2).im≤‖halfMiddleCentre 3-halfMiddleCentre 2‖ := by
      simpa only [Complex.sub_im] using (le_abs_self (halfMiddleCentre 3-halfMiddleCentre 2).im).trans (Complex.abs_im_le_norm _)
    exact hh.trans_le hn

#print axioms half_middle_fourth_separated
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
