module

public import CatalanCore.Uniform.Root.G239.Curve.QuarticDiscriminant
public import CatalanCore.Carried.Sturm.Root

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial

def quarticSturmA {R : Type*} [CommRing R] (b c : R) : R := 3*b^2-8*c
def quarticSturmB {R : Type*} [CommRing R] (b c d : R) : R := 2*b*c-12*d
def quarticSturmC {R : Type*} [CommRing R] (b d e : R) : R := b*d-16*e
def quarticSturmD {R : Type*} [CommRing R] (b c d e : R) : R :=
  2*(b^2*c^2-4*c^3-3*b^3*d+14*b*c*d-6*b^2*e+16*c*e-18*d^2)
def quarticSturmE {R : Type*} [CommRing R] (b c d e : R) : R :=
  b^2*c*d-4*c^2*d-9*b^3*e+32*b*c*e+3*b*d^2-48*d*e
noncomputable def quarticP {R : Type*} [CommRing R] (b c d e : R) : R[X] :=
  X^4+C b*X^3+C c*X^2+C d*X+C e
noncomputable def quarticP₁ {R : Type*} [CommRing R] (b c d : R) : R[X] :=
  4*X^3+C (3*b)*X^2+C (2*c)*X+C d
noncomputable def quarticP₂ {R : Type*} [CommRing R] (b c d e : R) : R[X] :=
  C (quarticSturmA b c)*X^2+C (quarticSturmB b c d)*X+C (quarticSturmC b d e)
noncomputable def quarticP₃ {R : Type*} [CommRing R] (b c d e : R) : R[X] :=
  C (quarticSturmD b c d e)*X+C (quarticSturmE b c d e)

theorem quarticP_derivative {R : Type*} [CommRing R] (b c d e : R) :
    (quarticP b c d e).derivative=quarticP₁ b c d := by
  norm_num [quarticP,quarticP₁,Polynomial.derivative_mul,Polynomial.derivative_pow]
  <;> simp only [Polynomial.C_ofNat] <;> ring

theorem quartic_remainder₁ {R : Type*} [CommRing R] (b c d e : R) :
    C 16*quarticP b c d e=(4*X+C b)*quarticP₁ b c d-quarticP₂ b c d e := by
  norm_num [quarticP,quarticP₁,quarticP₂,quarticSturmA,quarticSturmB,quarticSturmC]
  <;> simp only [Polynomial.C_ofNat] <;> ring

theorem quartic_remainder₂ {R : Type*} [CommRing R] (b c d e : R) :
    C ((quarticSturmA b c)^2)*quarticP₁ b c d=
      (C (4*quarticSturmA b c)*X+C (3*b*quarticSturmA b c-4*quarticSturmB b c d))*
        quarticP₂ b c d e-C 16*quarticP₃ b c d e := by
  norm_num [quarticP₁,quarticP₂,quarticP₃,quarticSturmA,quarticSturmB,quarticSturmC,quarticSturmD,quarticSturmE]
  <;> simp only [Polynomial.C_ofNat] <;> ring

theorem quartic_remainder₃ {R : Type*} [CommRing R] (b c d e : R) :
    C ((quarticSturmD b c d e)^2)*quarticP₂ b c d e=
      (C (quarticSturmA b c*quarticSturmD b c d e)*X+
        C (quarticSturmB b c d*quarticSturmD b c d e-quarticSturmA b c*quarticSturmE b c d e))*
        quarticP₃ b c d e-C ((quarticSturmA b c)^2)*C (quarticDiscriminant 1 b c d e) := by
  norm_num [quarticP₂,quarticP₃,quarticSturmA,quarticSturmB,quarticSturmC,quarticSturmD,quarticSturmE,quarticDiscriminant]
  <;> simp only [Polynomial.C_ofNat] <;> ring

#print axioms quartic_remainder₃

end CatalanCore.Uniform.Root.G239.Curve
