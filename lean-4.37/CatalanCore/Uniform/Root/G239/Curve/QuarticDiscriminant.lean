module

public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

def quarticDiscriminant {R : Type*} [CommRing R] (a b c d e : R) : R :=
  256*a^3*e^3-192*a^2*b*d*e^2-128*a^2*c^2*e^2+
  144*a^2*c*d^2*e-27*a^2*d^4+144*a*b^2*c*e^2-
  6*a*b^2*d^2*e-80*a*b*c^2*d*e+18*a*b*c*d^3+
  16*a*c^4*e-4*a*c^3*d^2-27*b^4*e^2+18*b^3*c*d*e-
  4*b^3*d^3-4*b^2*c^3*e+b^2*c^2*d^2

theorem quarticDiscriminant_zero_of_double {R : Type*} [CommRing R]
    (a b c d e y : R) (h : a*y^4+b*y^3+c*y^2+d*y+e=0)
    (hy : 4*a*y^3+3*b*y^2+2*c*y+d=0) : quarticDiscriminant a b c d e=0 := by
  have hd : d= -4*a*y^3-3*b*y^2-2*c*y := by linear_combination hy
  have he : e=3*a*y^4+2*b*y^3+c*y^2 := by linear_combination h-y*hy
  rw [hd,he]
  unfold quarticDiscriminant
  ring

def reducedDiscriminant {R : Type*} [CommRing R] (t u v B c d e : R) : R :=
  256*t^3*u^3*v^2*e^3-192*t^2*u^2*v^2*B*d*e^2-
  128*t^2*u^2*v*c^2*e^2+144*t*u*v*c*d^2*e-27*v*d^4+
  144*t^2*u^2*v^2*B^2*c*e^2-6*t*u*v^2*B^2*d^2*e-
  80*t*u*v*B*c^2*d*e+18*v*B*c*d^3+16*t*u*c^4*e-
  4*c^3*d^2-27*t^2*u^2*v^3*B^4*e^2+18*t*u*v^2*B^3*c*d*e-
  4*v^2*B^3*d^3-4*t*u*v*B^2*c^3*e+v*B^2*c^2*d^2

theorem quarticDiscriminant_scaled {R : Type*} [CommRing R] (t u v B c d e : R) :
    quarticDiscriminant (t^3*u^3*v) (-t^2*u^2*v*B) (t*u*c) (-d) e =
      t^6*u^6*v*reducedDiscriminant t u v B c d e := by
  unfold quarticDiscriminant reducedDiscriminant
  ring

#print axioms quarticDiscriminant_zero_of_double
#print axioms quarticDiscriminant_scaled

end CatalanCore.Uniform.Root.G239.Curve
