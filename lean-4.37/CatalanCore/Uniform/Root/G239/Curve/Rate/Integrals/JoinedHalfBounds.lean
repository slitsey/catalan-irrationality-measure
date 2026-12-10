module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedPolyIntegral
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JoinedHalfError
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.JoinedHalfArithmetic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Set MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem weighted_represented_integral_bounds (right : Bool) {bases : Powers} {width scale : ℕ}
    {p : Poly} {P : Polynomial GaussianInt} (hp : Encodes width p P)
    (hcheck : p.stateCheck width=true) (hs : 0<scale) (hd : 0<p.denominator.value bases) :
    (weightedHalfLower right bases width scale p:ℝ)/(scale:ℝ) ≤
      (∫ s in halfStart right..halfEnd right, (representedCurve bases p P s).re) ∧
    (∫ s in halfStart right..halfEnd right, (representedCurve bases p P s).re) ≤
      (weightedHalfUpper right bases width scale p:ℝ)/(scale:ℝ) := by
  simpa only [representedCurve,← Complex.ofReal_natCast,Complex.div_ofReal_re] using
    weighted_packed_integral_bounds right hp hcheck hs hd

theorem joined_represented_integral_abs {bases : Powers} {width scale : ℕ}
    {p q : Poly} {P Q : Polynomial GaussianInt} (hp : Encodes width p P) (hq : Encodes width q Q)
    (hpc : p.stateCheck width=true) (hqc : q.stateCheck width=true)
    (hs : 0<scale) (hdp : 0<p.denominator.value bases) (hdq : 0<q.denominator.value bases) :
    |(∫ s in (0:ℝ)..(1/2:ℝ), (representedCurve bases p P s).re)+
      (∫ s in (1/2:ℝ)..1, (representedCurve bases q Q s).re)| ≤
      (joinedHalfAbsUpper bases width scale p q:ℝ)/(scale:ℝ) := by
  obtain ⟨hpl,hpu⟩ := weighted_represented_integral_bounds false hp hpc hs hdp
  obtain ⟨hql,hqu⟩ := weighted_represented_integral_bounds true hq hqc hs hdq
  simp only [halfStart,halfEnd,Bool.false_eq_true,ite_false,ite_true] at hpl hpu hql hqu
  have h := fixed_interval_abs_bound
    (weightedHalfLower false bases width scale p+weightedHalfLower true bases width scale q)
    (weightedHalfUpper false bases width scale p+weightedHalfUpper true bases width scale q)
    scale hs _ (by simpa only [Int.cast_add,add_div] using add_le_add hpl hql)
      (by simpa only [Int.cast_add,add_div] using add_le_add hpu hqu)
  exact h

#print axioms joined_represented_integral_abs

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

