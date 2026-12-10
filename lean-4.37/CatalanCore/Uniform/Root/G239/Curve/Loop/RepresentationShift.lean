module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Representation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

noncomputable def weightedShift (a k : ℕ) (P : Polynomial GaussianInt) : Polynomial GaussianInt :=
  monomial k (a:GaussianInt)*P

theorem weightedShift_degree (a k : ℕ) (P : Polynomial GaussianInt) :
    (weightedShift a k P).natDegree≤k+P.natDegree := by
  exact (natDegree_mul_le (p:=monomial k (a:GaussianInt)) (q:=P)).trans
    (Nat.add_le_add_right (natDegree_monomial_le (a:GaussianInt)) _)

theorem weightedShift_mass (a k : ℕ) (P : Polynomial GaussianInt) :
    polynomialMass (weightedShift a k P)≤a*polynomialMass P := by
  have hh := polynomialMass_mul (monomial k (a:GaussianInt)) P
  rw [polynomialMass_monomial] at hh
  simpa [weightedShift,gaussianMass] using hh

theorem encode_weightedShift (width a k : ℕ) (P : Polynomial GaussianInt) :
    encode width (weightedShift a k P)=
      (((a*2^(width*k):ℕ):ℤ)*(encode width P).1,((a*2^(width*k):ℕ):ℤ)*(encode width P).2) := by
  have he : (((2^width:ℕ):GaussianInt))^k=((2^(width*k):ℕ):GaussianInt) := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  apply Prod.ext <;>
    simp only [weightedShift,encode,eval_mul,eval_monomial,he,Zsqrtd.re_mul,Zsqrtd.im_mul,
      Zsqrtd.re_natCast,Zsqrtd.im_natCast,Nat.cast_mul,mul_zero,zero_mul,add_zero,sub_zero]

theorem encode_add (width : ℕ) (P Q : Polynomial GaussianInt) :
    encode width (P+Q)=((encode width P).1+(encode width Q).1,(encode width P).2+(encode width Q).2) := by
  simp [encode,eval_add]

theorem weightedShift_value (a k oldPole newPole oldDen newDen : ℕ)
    (P : Polynomial GaussianInt) (z : ℂ) (hz : z≠0)
    (ha : 0<a) (hD : 0<oldDen) (hden : newDen=a*oldDen) (hpole : k+oldPole=newPole) :
    (weightedShift a k P).eval₂ GaussianInt.toComplex z/(newDen:ℂ)/z^newPole=
      P.eval₂ GaussianInt.toComplex z/(oldDen:ℂ)/z^oldPole := by
  simp only [weightedShift,eval₂_mul,eval₂_monomial,map_natCast]
  rw [hden,← hpole,pow_add]
  push_cast
  field_simp [hz,show (a:ℂ)≠0 by exact_mod_cast (Nat.ne_of_gt ha),
    show (oldDen:ℂ)≠0 by exact_mod_cast (Nat.ne_of_gt hD)]
  <;> ring

#print axioms encode_weightedShift
#print axioms weightedShift_value
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
