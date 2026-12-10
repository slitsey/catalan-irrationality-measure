module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNormSound
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HalfCurveBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Polynomial Set
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing
open CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

 theorem real_mass_read {width : ℕ} {p : Poly} {P : Polynomial GaussianInt}
    (hp : Encodes width p P) (hcheck : p.stateCheck width=true) :
    Kernel.mass width (2^(width-1)) p.readDepth
      (p.numerator.1+Kernel.offset width p.readDepth).toNat=
      ∑ j∈Finset.range (2^p.readDepth), (P.coeff j).re.natAbs := by
  have hh : 2<width ∧ 2*p.pole<2^p.readDepth ∧ p.cap<2^(width-2) := of_decide_eq_true hcheck
  have hdeg : P.natDegree<2^p.readDepth := hp.degree_le.trans_lt hh.2.1
  have hmass : polynomialMass P<2^(width-1) := hp.mass_le.trans_lt
    (hh.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  let cs := (List.range (2^p.readDepth)).map (fun j => (P.coeff j).re)
  have hc : ∀ a∈cs, |a|<((2^(width-1):ℕ):ℤ) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact (coefficient_guard_of_mass (width-1) P hmass j).1
  have hr := mass_signed width p.readDepth (by omega) cs (by simp [cs]) hc
  dsimp only [cs] at hr
  rw [← packed_real P (2^width) (2^p.readDepth) hdeg] at hr
  rw [hp.numerator_eq]
  simpa only [encode,Prod.fst,mass_kernel,offset_kernel,List.map_map,Function.comp_def,
    sum_range_list] using hr

 theorem polynomialCurve_real_bound (P : Polynomial GaussianInt) (pole : ℕ) (s : ℝ)
    (hs : s∈Icc (0:ℝ) 1) :
    |(Packed.polynomialCurve P (2*pole+1) 0 pole 0 1 s).re|≤
      ((∑ j∈Finset.range (2*pole+1), (P.coeff j).re.natAbs:ℕ):ℝ) := by
  have he := polynomial_realCurve_eq 1 pole P s
  simp only [Nat.cast_one,div_one] at he
  rw [← he,realCoefficientList,listCurve_ofFn]
  simp only [Nat.cast_one,Nat.zero_add]
  calc
    _ ≤ ∑ i : Fin (2*pole+1), |((P.coeff i.val).re:ℝ)/1*
        (Chebyshev.T ℝ ((((i.val:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2*pole+1), ((P.coeff i.val).re.natAbs:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have ht := Chebyshev.abs_eval_T_real_le_one
        (((((i.val:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ))
        (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩ : |2*s-1|≤1)
      rw [abs_mul,div_one,← natAbs_real]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) ht
    _ = _ := by exact_mod_cast (Fin.sum_univ_eq_sum_range (fun j : ℕ => (P.coeff j).re.natAbs) (2*pole+1))

 theorem representedCurve_real_bound {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (hs : 0<scale) (hd : 0<p.denominator.value bases) (s : ℝ) (hss : s∈Icc (0:ℝ) 1) :
    |(representedCurve bases p P s).re|≤(p.realMassUpper bases width scale:ℝ)/(scale:ℝ) := by
  by_cases h0 : p.cap=0
  · have hP : P=0 := eq_zero_of_polynomialMass_zero P (by have h:=hp.mass_le; omega)
    subst P
    simp [representedCurve,Packed.polynomialCurve,Poly.realMassUpper,h0]
  have hstate : 2<width ∧ 2*p.pole<2^p.readDepth ∧ p.cap<2^(width-2) := of_decide_eq_true hcheck
  have hm : (∑ j∈Finset.range (2*p.pole+1), (P.coeff j).re.natAbs)≤
      ∑ j∈Finset.range (2^p.readDepth), (P.coeff j).re.natAbs := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro j hj hnot
    exact Nat.zero_le _
  have hden : (0:ℝ)<p.denominator.value bases := by exact_mod_cast hd
  have he : (representedCurve bases p P s).re=
      (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases:ℝ) := by
    unfold representedCurve
    rw [show (p.denominator.value bases:ℂ)=((p.denominator.value bases:ℝ):ℂ) by simp,
      Complex.div_ofReal_re]
  rw [he,abs_div,abs_of_pos hden]
  have hmR : ((∑ j∈Finset.range (2*p.pole+1), (P.coeff j).re.natAbs:ℕ):ℝ)≤
      ((∑ j∈Finset.range (2^p.readDepth), (P.coeff j).re.natAbs:ℕ):ℝ) := by exact_mod_cast hm
  have hb := div_le_div_of_nonneg_right
    ((polynomialCurve_real_bound P p.pole s hss).trans hmR) hden.le
  apply hb.trans
  have hread := real_mass_read hp hcheck
  simpa only [Poly.realMassUpper,h0,↓reduceIte,hread] using
    quotient_upper_scaled (∑ j∈Finset.range (2^p.readDepth), (P.coeff j).re.natAbs)
      (p.denominator.value bases) scale hd hs

#print axioms representedCurve_real_bound
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals

