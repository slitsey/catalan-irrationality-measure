module

public import CatalanCore.Uniform.Root.G239.Curve.Coefficients
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDiscriminant

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open CatalanMeasure.Parametric Polynomial

noncomputable def coefficientData (P : Parameters) (v : Fin 4 → ℝ) : AlgebraicData P :=
  ⟨v,0,0,0,0⟩

noncomputable def N2Real {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  A0 P+d.A1*t+d.v 0*t^2+A3 P*t^3
noncomputable def N3Real {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  B0 P+d.B1*t+d.v 1*t^2+d.v 2*t^3+B4 P*t^4
noncomputable def N4Real {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  d.C0+d.v 3*t+d.C2*t^2

noncomputable def monicB (P : Parameters) (t : ℝ) : ℝ :=
  -(a2 P-b2 P)/(t-1)+(2*a3 P+b1 P)/t
noncomputable def monicC {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  d.N2Real t/(t^2*(t-1)^2*(t+1))
noncomputable def monicD {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  -d.N3Real t/(t^3*(t-1)^3*(t+1))
noncomputable def monicE {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  d.N4Real t/(t^3*(t-1)^3*(t+1))
noncomputable def monicPolynomial {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ[X] :=
  X^4+C (monicB P t)*X^3+C (d.monicC t)*X^2+C (d.monicD t)*X+C (d.monicE t)
noncomputable def monicDiscriminant {P : Parameters} (d : AlgebraicData P) (t : ℝ) : ℝ :=
  quarticDiscriminant 1 (monicB P t) (d.monicC t) (d.monicD t) (d.monicE t)

theorem N2Real_cast {P : Parameters} (d : AlgebraicData P) (t : ℝ) :
    (d.N2Real t : ℂ)=d.N2 t := by simp [N2Real,N2]
theorem N3Real_cast {P : Parameters} (d : AlgebraicData P) (t : ℝ) :
    (d.N3Real t : ℂ)=d.N3 t := by simp [N3Real,N3]
theorem N4Real_cast {P : Parameters} (d : AlgebraicData P) (t : ℝ) :
    (d.N4Real t : ℂ)=d.N4 t := by simp [N4Real,N4]

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
