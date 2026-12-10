module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.DecodedChebyshev
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ChebyshevEval
@[expose] public section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct Polynomial
open scoped BigOperators

theorem readIntegers_kernelVector (p : Kernel.Poly) (hp : p.valid=true) :
    readIntegers p.width p.count p.packed.1=
      List.ofFn (fun i : Fin (2*p.pole+1) => (Packed.kernelVector p i).1) := by
  rw [readIntegers_eq_offsetDigits,(Packed.polyFacts_of_valid p hp).count_eq,
    Packed.offsetDigits_ofFn]
  rfl

theorem kernelFunction_real_sum (p : Kernel.Poly) (hbits : p.bits=0) (s : ℝ) :
    (Packed.kernelFunction p 0 1 s).re=
      ∑ i : Fin (2*p.pole+1), ((Packed.kernelVector p i).1:ℝ)*
        (Chebyshev.T ℝ ((((i.val:ℤ)-(p.pole:ℤ)).natAbs:ℤ))).eval (2*s-1) := by
  simp only [Packed.kernelFunction,coefficientCurve,symmetricCurve,scaledCoefficient,
    hbits,pow_zero,div_one,Complex.re_sum,Complex.mul_re,Complex.add_re,
    Complex.add_im,Complex.intCast_re,Complex.intCast_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  simp only [chebyshevOn,Rat.cast_zero,Rat.cast_one,sub_zero,div_one]

theorem kernelFunction_real_power (p : Kernel.Poly) (hp : p.valid=true)
    (hbits : p.bits=0) (s : ℝ) :
    (Packed.kernelFunction p 0 1 s).re=
      (realPowerPolynomial (chebyshevPower (positiveChebyshev p))).eval s := by
  let cs := readIntegers p.width p.count p.packed.1
  have hc : p.count=2*p.pole+1 := (Packed.polyFacts_of_valid p hp).count_eq
  have hget (i : Fin (2*p.pole+1)) : cs.getD i.val 0=(Packed.kernelVector p i).1 := by
    dsimp only [cs]
    rw [readIntegers_kernelVector p hp]
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
    simp only [List.getElem_ofFn]

  have hsym (i : ℕ) (hi : i<2*p.pole+1) :
      (cs.getD (2*p.pole-i) 0:ℝ)=(cs.getD i 0:ℝ) := by
    have he := congrArg Prod.fst (Packed.kernelVector_symmetric p hp ⟨i,hi⟩)
    have hh := hget (Fin.rev ⟨i,hi⟩)
    simp only [Fin.val_rev] at hh
    rw [show 2*p.pole+1-(i+1)=2*p.pole-i by omega] at hh
    rw [hh,hget ⟨i,hi⟩,he]
  rw [kernelFunction_real_sum p hbits,realPowerPolynomial_chebyshev,
    positiveChebyshev_sum p hc]
  have hh := symmetric_sum_fold p.pole (fun i => (cs.getD i 0:ℝ))
    (fun j => (Chebyshev.T ℝ (j:ℤ)).eval (2*s-1)) hsym
  rw [← hh]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hget]

#print axioms kernelFunction_real_power
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
