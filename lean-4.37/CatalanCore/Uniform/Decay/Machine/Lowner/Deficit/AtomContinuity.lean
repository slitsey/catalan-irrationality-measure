module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.SimplePoles
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Field
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

private theorem simple_pole_primitive_continuous (f : RatFun)
    (hmult : ∀ a ∈ f.poles, f.mult a ≤ 1) :
    Continuous (fun t : ℝ => (f.doublePrimitive (t : ℂ)).re) := by
  classical
  have hG : Continuous (GtermRe 1) := by
    have he : GtermRe 1 = fun t => t * Real.log t - t := by
      funext t
      simp [GtermRe,Real.log_abs]
    rw [he]
    exact Real.continuous_mul_log.sub continuous_id
  unfold RatFun.doublePrimitive
  simp only [Complex.add_re,Complex.re_sum]
  refine Continuous.add ?_ (continuous_finsetSum _ fun a ha => ?_)
  · unfold polyDP
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun k hk => by fun_prop)
  · have hpos : 0 < f.mult a := by
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
    have hm : f.mult a = 1 := by have hh := hmult a ha; omega
    rw [hm]
    simp only [Finset.sum_range_one,Nat.sub_zero]
    by_cases ha0 : a.im = 0
    · have hc := f.pfC_real a ha ha0 0
      have he : (fun t : ℝ => (f.pfC a 0 * Gterm 1 ((t : ℂ)-a)).re) =
          fun t => (f.pfC a 0).re * GtermRe 1 (t-a.re) := by
        funext t
        have ht : (t : ℂ)-a = ((t-a.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [ha0]
        rw [Complex.mul_re,hc,zero_mul,sub_zero,ht,Gterm_re_real]
      rw [he]
      exact continuous_const.mul (hG.comp (continuous_id.sub continuous_const))
    · refine Complex.continuous_re.comp (continuous_const.mul ?_)
      apply continuous_iff_continuousAt.mpr
      intro t
      have hs : (t : ℂ)-a ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using ha0))
      exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ)-a) (g := Gterm 1)
        (Gterm_hasDerivAt 1 hs).continuousAt (by fun_prop)

/-- The real atom field is continuous even at all logarithmic block endpoints. -/
theorem atom_field_continuous (D : ClassDRationalDesign) :
    Continuous (fun t : ℝ => ((atomField D).potential (t : ℂ)).re) := by
  have he : (fun t : ℝ => ((atomField D).potential (t : ℂ)).re) =
      fun t : ℝ => (((atomField D).Vpp).doublePrimitive (t : ℂ)).re +
        (atomField D).const.re + (atomField D).linear.re * t := by
    funext t
    simp [EPField.potential]
  rw [he]
  exact ((simple_pole_primitive_continuous _ (atom_poles_simple D)).add continuous_const).add
    (continuous_const.mul continuous_id)

/-- BallMajA alone makes the non-probe effective field continuous; all atom-field
endpoint continuity is structural and has already been proved. -/
theorem nonprobe_continuous_of_ball (D : ClassDRationalDesign) (C : Curve (ep D))
    {b A α : ℝ} (h : CatalanCore.Decay.ComplexEnergy.BallMajA (C.plane 0 0) b A α) :
    Continuous (siteField D C 0) :=
  continuous_nonprobe_field D C (atom_field_continuous D) h

#print axioms atom_field_continuous
#print axioms nonprobe_continuous_of_ball
end CatalanCore.Uniform.Decay.Machine.Lowner
