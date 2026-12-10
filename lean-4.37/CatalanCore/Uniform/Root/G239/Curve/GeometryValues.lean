module

public import CatalanCore.Uniform.Root.G239.Curve.RealQuartic

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open CatalanMeasure.Parametric

noncomputable def sturmA {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  3*(monicB P t)^2-8*d.monicC t

noncomputable def sturmD {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  let b := monicB P t
  let c := d.monicC t
  let q := d.monicD t
  let e := d.monicE t
  2*(b^2*c^2-4*c^3-3*b^3*q+14*b*c*q-6*b^2*e+16*c*e-18*q^2)

noncomputable def branchDiscriminant {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  reducedDiscriminant t (t-1) (t+1)
    ((a2 P-b2 P)*t-(2*a3 P+b1 P)*(t-1)) (d.N2Real t) (d.N3Real t) (d.N4Real t)/(t^2*(t-1))

noncomputable def localTT {P : Parameters} (d : AlgebraicData P) (r : ℝ) : ℝ :=
  2*(a2 P-b2 P)*r^3+2*(d.A1-d.v 0)*r^2-2*d.v 1*r+2*d.v 3

noncomputable def zeroYY (P : Parameters) (r : ℝ) : ℝ :=
  -12*r^2-6*(2*a3 P+b1 P)*r-2*A0 P

noncomputable def zeroYT {P : Parameters} (d : AlgebraicData P) (r : ℝ) : ℝ :=
  8*r^3-3*(a2 P-b2 P-2*(2*a3 P+b1 P))*r^2+2*(A0 P-d.A1)*r-d.B1

noncomputable def zeroHessian {P : Parameters} (d : AlgebraicData P) : ℝ :=
  zeroYY P (-a3 P)*d.localTT (-a3 P)-(d.zeroYT (-a3 P))^2

noncomputable def infinityYY (P : Parameters) (r : ℝ) : ℝ :=
  12*r^2-6*(a2 P-b2 P-(2*a3 P+b1 P))*r+2*A3 P

noncomputable def infinityYT {P : Parameters} (d : AlgebraicData P) (r : ℝ) : ℝ :=
  -8*r^3-3*(-(a2 P-b2 P)+2*(2*a3 P+b1 P))*r^2+2*(d.v 0-A3 P)*r-d.v 2

noncomputable def infinityHessian {P : Parameters} (d : AlgebraicData P) : ℝ :=
  infinityYY P (-beta P)*d.localTT (-beta P)-(d.infinityYT (-beta P))^2

noncomputable def oneBranchDerivative {P : Parameters} (d : AlgebraicData P) : ℝ :=
  let r := a2 P/2
  7*r^4-(7*(a2 P-b2 P)-2*(2*a3 P+b1 P))*r^3+
    (A0 P+2*d.A1+3*d.v 0+4*A3 P)*r^2-
    (d.B1+2*d.v 1+3*d.v 2+4*B4 P)*r+d.C0+d.v 3+d.C2

noncomputable def minusOneDiscriminant {P : Parameters} (d : AlgebraicData P) : ℝ :=
  (d.N3Real (-1))^2-8*d.N2Real (-1)*d.N4Real (-1)

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
