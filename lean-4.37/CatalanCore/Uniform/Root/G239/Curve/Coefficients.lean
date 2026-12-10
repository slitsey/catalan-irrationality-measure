module

public import Mathlib
public import CatalanCore.GNV.GFamily

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric CatalanCore.Uniform CatalanCore.GNV Polynomial

structure AlgebraicData (P : Parameters) where
  v : Fin 4 → ℝ
  ca : ℝ
  ya : ℝ
  w : ℂ
  yw : ℂ

namespace AlgebraicData

noncomputable def a1 (P : Parameters) : ℝ := (P.b0+P.q0+2*P.g0)/P.n0
noncomputable def a2 (P : Parameters) : ℝ := 2*P.h0/P.n0
noncomputable def a3 (P : Parameters) : ℝ := (P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0
noncomputable def b1 (P : Parameters) : ℝ := P.b0/P.n0
noncomputable def b2 (P : Parameters) : ℝ := P.q0/P.n0
noncomputable def beta (P : Parameters) : ℝ := 1+b1 P+b2 P

noncomputable def A0 (P : Parameters) : ℝ := (a3 P)^2+2*a3 P*b1 P
noncomputable def A3 (P : Parameters) : ℝ := 2*a1 P*beta P+(beta P)^2
noncomputable def A1 {P : Parameters} (d : AlgebraicData P) : ℝ :=
  (a2 P)^2/2-2*a2 P*b2 P-A0 P-A3 P-d.v 0
noncomputable def B0 (P : Parameters) : ℝ := (a3 P)^2*b1 P
noncomputable def B4 (P : Parameters) : ℝ := -a1 P*(beta P)^2
noncomputable def B1 {P : Parameters} (d : AlgebraicData P) : ℝ :=
  -(a2 P)^2*b2 P/2-B0 P-B4 P-d.v 1-d.v 2
noncomputable def C0 {P : Parameters} (d : AlgebraicData P) : ℝ :=
  -(a2 P-b2 P)*(a3 P)^3+(d.A1+A0 P)*(a3 P)^2-(d.B1+2*B0 P)*a3 P
noncomputable def C2 {P : Parameters} (d : AlgebraicData P) : ℝ :=
  -((a2 P-b2 P)*(beta P)^3+(d.v 0+A3 P)*(beta P)^2+(d.v 2+2*B4 P)*beta P)
noncomputable def N2 {P : Parameters} (d : AlgebraicData P) (t : ℂ) : ℂ :=
  A0 P+d.A1*t+(d.v 0 : ℂ)*t^2+(A3 P : ℂ)*t^3
noncomputable def N3 {P : Parameters} (d : AlgebraicData P) (t : ℂ) : ℂ :=
  B0 P+d.B1*t+(d.v 1 : ℂ)*t^2+(d.v 2 : ℂ)*t^3+(B4 P : ℂ)*t^4
noncomputable def N4 {P : Parameters} (d : AlgebraicData P) (t : ℂ) : ℂ :=
  d.C0+(d.v 3 : ℂ)*t+(d.C2 : ℂ)*t^2

noncomputable def GPolynomial {P : Parameters} (d : AlgebraicData P) (t : ℂ) : ℂ[X] :=
  C (t^3*(t-1)^3*(t+1))*X^4-
  C (((a2 P-b2 P : ℝ) : ℂ)*t^3*(t-1)^2*(t+1)-
    ((2*a3 P+b1 P : ℝ) : ℂ)*t^2*(t-1)^3*(t+1))*X^3+
  C (t*(t-1)*d.N2 t)*X^2-C (d.N3 t)*X+C (d.N4 t)
noncomputable def G {P : Parameters} (d : AlgebraicData P) (y t : ℂ) : ℂ :=
  (d.GPolynomial t).eval y
noncomputable def Gy {P : Parameters} (d : AlgebraicData P) (y t : ℂ) : ℂ :=
  (d.GPolynomial t).derivative.eval y
noncomputable def Gt {P : Parameters} (d : AlgebraicData P) (y t : ℂ) : ℂ :=
  deriv (fun z => d.G y z) t
noncomputable def Gyy {P : Parameters} (d : AlgebraicData P) (y t : ℂ) : ℂ :=
  (d.GPolynomial t).derivative.derivative.eval y
noncomputable def Gyt {P : Parameters} (d : AlgebraicData P) (y t : ℂ) : ℂ :=
  deriv (fun z => d.Gy y z) t
noncomputable def Gtt {P : Parameters} (d : AlgebraicData P) (y t : ℂ) : ℂ :=
  deriv (fun z => d.Gt y z) t

def Nodes {P : Parameters} (d : AlgebraicData P) : Prop :=
  d.G d.ya d.ca=0 ∧ d.Gy d.ya d.ca=0 ∧ d.Gt d.ya d.ca=0 ∧
  d.G d.yw d.w=0 ∧ d.Gy d.yw d.w=0 ∧ d.Gt d.yw d.w=0

end AlgebraicData

noncomputable def dataOfCoordinates (z : Fin 10 → ℝ) : AlgebraicData g239 where
  v := ![z 0,z 1,z 2,z 3]
  ca := z 4
  ya := z 5
  w := ⟨z 6,z 7⟩
  yw := ⟨z 8,z 9⟩


end CatalanCore.Uniform.Root.G239.Curve
