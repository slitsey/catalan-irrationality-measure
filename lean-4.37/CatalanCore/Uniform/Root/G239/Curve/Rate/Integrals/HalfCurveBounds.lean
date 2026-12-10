module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PolyHalfIntegral
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.RealizedCurve

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem representedCurve_continuous (bases : Powers) (p : Poly) (P : Polynomial GaussianInt) :
    Continuous (representedCurve bases p P) := by
  unfold representedCurve Packed.polynomialCurve chebyshevOn
  fun_prop

 theorem natAbs_real (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by
  have hh := congrArg (fun a : ℤ => (a:ℝ)) (Int.natCast_natAbs z)
  simpa only [Int.cast_natCast,Int.cast_abs] using hh
 theorem fixed_interval_abs_bound (lo hi : ℤ) (scale : ℕ) (hs : 0<scale) (X : ℝ)
    (hlo : (lo:ℝ)/(scale:ℝ)≤X) (hhi : X≤(hi:ℝ)/(scale:ℝ)) :
    |X|≤(max lo.natAbs hi.natAbs:ℕ)/(scale:ℝ) := by
  have hSR : (0:ℝ)≤ scale := Nat.cast_nonneg _
  have hL : |(lo:ℝ)|≤(max lo.natAbs hi.natAbs:ℕ) := by
    rw [← natAbs_real lo]
    exact_mod_cast Nat.le_max_left lo.natAbs hi.natAbs
  have hU : |(hi:ℝ)|≤(max lo.natAbs hi.natAbs:ℕ) := by
    rw [← natAbs_real hi]
    exact_mod_cast Nat.le_max_right lo.natAbs hi.natAbs
  apply abs_le.mpr
  constructor
  · have hh := div_le_div_of_nonneg_right ((neg_le_neg hL).trans (neg_abs_le (lo:ℝ))) hSR
    rw [neg_div] at hh
    exact hh.trans hlo
  · exact hhi.trans (div_le_div_of_nonneg_right ((le_abs_self (hi:ℝ)).trans hU) hSR)

 theorem representedCurve_integral_bounds {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (hs : 0<scale) (hd : 0<p.denominator.value bases) :
    (halfLower bases width scale p:ℝ)/(scale:ℝ) ≤
      (∫ s in (0:ℝ)..(1/2:ℝ), (representedCurve bases p P s).re) ∧
    (∫ s in (0:ℝ)..(1/2:ℝ), (representedCurve bases p P s).re) ≤
      (halfUpper bases width scale p:ℝ)/(scale:ℝ) := by
  have hh := packed_integral_bounds hp hcheck hs hd
  simpa only [representedCurve,← Complex.ofReal_natCast,Complex.div_ofReal_re] using hh

 theorem representedCurve_integral_abs {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (hs : 0<scale) (hd : 0<p.denominator.value bases) :
    |∫ s in (0:ℝ)..(1/2:ℝ), (representedCurve bases p P s).re| ≤
      (halfAbsUpper bases width scale p:ℝ)/(scale:ℝ) := by
  obtain ⟨hL,hU⟩ := representedCurve_integral_bounds hp hcheck hs hd
  have hh := fixed_interval_abs_bound _ _ scale hs _ hL hU
  by_cases h0 : p.cap=0
  · simpa [halfAbsUpper,halfLower,halfUpper,h0] using hh
  · simpa [halfAbsUpper,halfUpper,h0] using hh

#print axioms representedCurve_integral_bounds
#print axioms representedCurve_integral_abs
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


