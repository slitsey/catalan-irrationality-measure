module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.IntegerEncoding
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputReal
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralSymmetric
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Symmetric

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed

 theorem readIntegers_symmetric (p : Kernel.Poly) (hp : p.valid=true)
    (i : ℕ) (hi : i<2*p.pole+1) :
    (readIntegers p.width p.count p.packed.1).getD (2*p.pole-i) 0=
      (readIntegers p.width p.count p.packed.1).getD i 0 := by
  have hget (j : Fin (2*p.pole+1)) :
      (readIntegers p.width p.count p.packed.1).getD j.val 0=(Packed.kernelVector p j).1 := by
    rw [readIntegers_kernelVector p hp,List.getD_eq_getElem _ _ (by simpa using j.isLt)]
    simp only [List.getElem_ofFn]
  have he := congrArg Prod.fst (Packed.kernelVector_symmetric p hp ⟨i,hi⟩)
  have hh := hget (Fin.rev ⟨i,hi⟩)
  simp only [Fin.val_rev] at hh
  rw [show 2*p.pole+1-(i+1)=2*p.pole-i by omega] at hh
  rw [hh,hget ⟨i,hi⟩]
  exact he

 theorem positiveChebyshev_sum_complex (p : Kernel.Poly) (hc : p.count=2*p.pole+1) (b : ℕ → ℂ) :
    (∑ i∈Finset.range (positiveChebyshev p).length, ( (positiveChebyshev p).getD i 0:ℂ)*b i)=
      ((readIntegers p.width p.count p.packed.1).getD p.pole 0:ℂ)*b 0+
      ∑ j∈Finset.range p.pole,
        (2*((readIntegers p.width p.count p.packed.1).getD (p.pole+1+j) 0:ℂ))*b (j+1) := by
  apply Complex.ext
  · simpa [Complex.mul_re] using positiveChebyshev_sum p hc (fun j => (b j).re)
  · simpa [Complex.mul_im] using positiveChebyshev_sum p hc (fun j => (b j).im)

 theorem symmetric_sum_fold_complex (n : ℕ) (c : ℕ → ℤ) (b : ℕ → ℂ)
    (hsym : ∀ i<2*n+1, c (2*n-i)=c i) :
    (∑ i∈Finset.range (2*n+1), (c i:ℂ)*b (((i:ℤ)-(n:ℤ)).natAbs))=
      (c n:ℂ)*b 0+∑ j∈Finset.range n, (2*(c (n+1+j):ℂ))*b (j+1) := by
  have hR (i : ℕ) (hi : i<2*n+1) : (c (2*n-i):ℝ)=(c i:ℝ) := by exact_mod_cast hsym i hi
  apply Complex.ext
  · simpa [Complex.mul_re] using symmetric_sum_fold n (fun j => (c j:ℝ)) (fun j => (b j).re) hR
  · simpa [Complex.mul_im] using symmetric_sum_fold n (fun j => (c j:ℝ)) (fun j => (b j).im) hR

 theorem realPower_laurent_coordinate (p : Kernel.Poly) (hp : p.valid=true) (u : ℂ) (hu : u≠0) :
    ((realPowerPolynomial (chebyshevPower (positiveChebyshev p))).map Complex.ofRealHom).eval
      (1/2+(u+u⁻¹)/4)=
      (Packed.scalarPolynomial (readIntegers p.width p.count p.packed.1)).eval₂ GaussianInt.toComplex u/u^p.pole := by
  let cs := readIntegers p.width p.count p.packed.1
  let b : ℕ → ℂ := fun j => (Chebyshev.T ℂ (j:ℤ)).eval ((u+u⁻¹)/2)
  have hc : p.count=2*p.pole+1 := (Packed.polyFacts_of_valid p hp).count_eq
  have hl : cs.length=2*p.pole+1 := by simp only [cs,readIntegers_length,hc]
  have hs := readIntegers_symmetric p hp
  have henc := scalar_encodes 8 p.pole cs ⟨0,0,0,0⟩ hl.le
  have hnorm := Packed.normalized_signed_sum (Packed.scalarPolynomial cs) (2*p.pole+1) 0 p.pole
    (henc.degree_le.trans_lt (Nat.lt_succ_self _)) u hu
  simp only [pow_zero,div_one,scalarPolynomial_coeff,map_intCast] at hnorm
  have hsym (i : Fin (2*p.pole+1)) :
      (cs.getD i.rev.val 0:ℂ)=(cs.getD i.val 0:ℂ) := by
    simp only [Fin.val_rev]
    rw [show 2*p.pole+1-(i.val+1)=2*p.pole-i.val by omega]
    exact_mod_cast hs i.val i.isLt
  have hfold := symmetric_sum_fold_complex p.pole (fun j => cs.getD j 0) b hs
  rw [realPowerPolynomial_complex_chebyshev]
  rw [show 2*(1/2+(u+u⁻¹)/4)-1=(u+u⁻¹)/2 by ring]
  rw [positiveChebyshev_sum_complex p hc]
  rw [← hfold]
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← symmetric_laurent_sum p.pole (fun i => (cs.getD i.val 0:ℂ)) hsym u hu]
  exact hnorm.symm

#print axioms realPower_laurent_coordinate
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals

