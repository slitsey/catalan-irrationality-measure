module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WholePack
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PolyHalfDecode

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

def upper (bases : Powers) (width scale : ℕ) (p : Poly) : ℤ :=
  if p.cap=0 then lower bases width scale p else lower bases width scale p+(2*p.pole+1:ℕ)

 theorem lower_eq_coefficients {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (h0 : p.cap≠0) :
    lower bases width scale p=
      roundedCoefficients scale (p.denominator.value bases) p.pole 0 (realCoefficientList p.pole P) := by
  have hh : 2<width ∧ 2*p.pole<2^p.readDepth ∧ p.cap<2^(width-2) := of_decide_eq_true hcheck
  have hmass : polynomialMass P<2^(width-1) :=
    hp.mass_le.trans_lt (hh.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hdeg : P.natDegree<2*p.pole+1 := hp.degree_le.trans_lt (Nat.lt_succ_self _)
  have hc : ∀ a∈realCoefficientList p.pole P, |a|<((2^(width-1):ℕ):ℤ) := by
    intro a ha
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    rw [← hi]
    exact (coefficient_guard_of_mass (width-1) P hmass i.val).1
  have he := sum_pack width scale (p.denominator.value bases) p.pole (by omega)
    (realCoefficientList p.pole P) 0 hc
  have hlen : (realCoefficientList p.pole P).length=2*p.pole+1 := by simp [realCoefficientList]
  rw [hlen] at he
  rw [lower,if_neg h0,hp.numerator_eq]
  change sum width scale (p.denominator.value bases) p.pole (2*p.pole+1) 0
    (P.eval ((2^width:ℕ):GaussianInt)).re=_
  rw [packed_real P (2^width) (2*p.pole+1) hdeg,range_map_eq_ofFn]
  exact he

 theorem exactCoefficientsIntegral_zero (den pole index n : ℕ) :
    exactCoefficientsIntegral den pole index (List.replicate n 0)=0 := by
  induction n generalizing index with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,exactCoefficientsIntegral,ih]

 theorem packed_coefficients_bounds {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (hs : 0<scale) (hd : 0<p.denominator.value bases) :
    (lower bases width scale p:ℝ)/(scale:ℝ) ≤
        exactCoefficientsIntegral (p.denominator.value bases) p.pole 0 (realCoefficientList p.pole P) ∧
    exactCoefficientsIntegral (p.denominator.value bases) p.pole 0 (realCoefficientList p.pole P) ≤
      (upper bases width scale p:ℝ)/(scale:ℝ) := by
  by_cases h0 : p.cap=0
  · have hP : P=0 := eq_zero_of_polynomialMass_zero P (by have h:=hp.mass_le; omega)
    subst P
    have hcs : realCoefficientList p.pole (0 : Polynomial GaussianInt)=List.replicate (2*p.pole+1) 0 := by
      simp [realCoefficientList,List.replicate_succ]
    rw [hcs,exactCoefficientsIntegral_zero]
    simp [lower,upper,h0]
  have h := roundedCoefficients_bounds scale (p.denominator.value bases) p.pole hs hd
    (realCoefficientList p.pole P) 0
  rw [← lower_eq_coefficients hp hcheck h0] at h
  simpa only [upper,h0,↓reduceIte,Int.cast_add,Int.cast_natCast,
    realCoefficientList,List.length_ofFn] using h


#print axioms lower_eq_coefficients
#print axioms packed_coefficients_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole

