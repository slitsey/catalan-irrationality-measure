module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RepresentationSum
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RepresentationProduct

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

theorem realizes_one (bases : Powers) (width : ℕ) :
    Realizes bases width (Poly.constant (1,0)) (fun _ : ℂ => 1) := by
  simpa [Powers.value,GaussianInt.toComplex_def'] using realizes_constant bases width (1,0) ⟨0,0,0,0⟩

theorem Realizes.pow {bases : Powers} {width : ℕ} {p : Poly} {f : ℂ → ℂ}
    (hp : Realizes bases width p f) (k : ℕ) :
    Realizes bases width (p.pow k) (fun z => f z^k) := by
  induction k with
  | zero => simpa only [Poly.pow,pow_zero] using realizes_one bases width
  | succ k ih => simpa only [Poly.pow,pow_succ] using ih.mul hp

theorem realizes_halfCoordinate (bases : Powers) (width : ℕ) (hb : bases.a=2) :
    Realizes bases width (Poly.halfCoordinate width) (fun z => (z+z⁻¹)/4) := by
  refine ⟨monomial 2 1+C 1,⟨?_,?_,?_⟩,?_⟩
  · have he : (((2^width:ℕ):GaussianInt))^2=((2^(2*width):ℕ):GaussianInt) := by
      simp only [Nat.cast_pow,Nat.cast_ofNat,pow_mul,Nat.mul_comm]
    apply Prod.ext <;>
      simp only [Poly.halfCoordinate,encode,eval_add,eval_monomial,eval_C,one_mul,he,
        Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_natCast,Zsqrtd.im_natCast,
        Zsqrtd.re_one,Zsqrtd.im_one,Nat.cast_add,Nat.cast_one,add_zero]
  · simpa only [Poly.halfCoordinate] using
      (natDegree_add_le (monomial 2 (1:GaussianInt)) (C 1)).trans (by simp)
  · have hm1 : polynomialMass (1:Polynomial GaussianInt)=1 := by
      simpa [gaussianMass] using polynomialMass_C (1:GaussianInt)
    simpa only [Poly.halfCoordinate] using
      (polynomialMass_add (monomial 2 (1:GaussianInt)) (C 1)).trans (by
        rw [polynomialMass_monomial,show (C (1:GaussianInt):Polynomial GaussianInt)=1 from map_one C,hm1]
        norm_num [gaussianMass])
  · intro z hz
    have hz0 : z≠0 := by intro he; simpa [he] using hz
    simp only [polynomialValue,Poly.halfCoordinate,Powers.value,hb,pow_zero,
      mul_one,eval₂_add,eval₂_monomial,eval₂_C,map_one,one_mul,pow_one]
    norm_num
    field_simp
    <;> ring

#print axioms Realizes.pow
#print axioms realizes_halfCoordinate
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
