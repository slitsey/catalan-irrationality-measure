module

public import CatalanCore.Uniform.Root.G239.Curve.QuarticSturm

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
open Polynomial
open CatalanCore.Uniform.Root.G239.Curve

 theorem quartic_double_factor {R : Type*} [Field R] [CharZero R]
    (b c d e y r : R) (h : y^4+b*y^3+c*y^2+d*y+e=0)
    (hd : 4*y^3+3*b*y^2+2*c*y+d=0) :
    r^4+b*r^3+c*r^2+d*r+e=(r-y)^2*(r^2+(b+2*y)*r+c+2*b*y+3*y^2) := by
  linear_combination h+(r-y)*hd

/-- One orientation covers the least and greatest double roots. -/
 theorem quartic_double_extremal (b c d e y σ : ℝ) (hσ : σ^2=1)
    (h : y^4+b*y^3+c*y^2+d*y+e=0) (hd : 4*y^3+3*b*y^2+2*c*y+d=0)
    (hq : 0<6*y^2+3*b*y+c) (hs : 0<σ*(4*y+b)) :
    ∀ r : ℝ, r^4+b*r^3+c*r^2+d*r+e=0 → σ*(r-y)≤0 := by
  intro r hr
  by_contra hn
  have hpos : 0<σ*(r-y) := lt_of_not_ge hn
  have hmul : 0<(r-y)*(4*y+b) := by
    have hh := mul_pos hpos hs
    have he : (σ*(r-y))*(σ*(4*y+b))=(r-y)*(4*y+b) := by
      calc
        _=σ^2*((r-y)*(4*y+b)) := by ring
        _=_ := by rw [hσ,one_mul]
    rwa [he] at hh
  have he := quartic_double_factor b c d e y r h hd
  rw [hr] at he
  have hne : r-y≠0 := by intro hh; rw [hh,mul_zero] at hpos; exact (lt_irrefl 0) hpos
  have hq0 : r^2+(b+2*y)*r+c+2*b*y+3*y^2=0 :=
    (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 2 hne)
  nlinarith [sq_nonneg (r-y)]

 theorem quartic_common_root_linear {R : Type*} [Field R] [CharZero R]
    (b c d e y : R) (h : y^4+b*y^3+c*y^2+d*y+e=0)
    (hd : 4*y^3+3*b*y^2+2*c*y+d=0) : quarticSturmD b c d e*y+quarticSturmE b c d e=0 := by
  have hfirst := congrArg (Polynomial.eval y) (quartic_remainder₁ b c d e)
  have hsecond := congrArg (Polynomial.eval y) (quartic_remainder₂ b c d e)
  have hp : (quarticP b c d e).eval y=0 := by simpa [quarticP] using h
  have hp1 : (quarticP₁ b c d).eval y=0 := by simpa [quarticP₁] using hd
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_X,hp,hp1,mul_zero] at hfirst hsecond
  have hp2 : (quarticP₂ b c d e).eval y=0 := by linear_combination hfirst
  rw [hp2] at hsecond
  have hp3 : (quarticP₃ b c d e).eval y=0 := by linear_combination (1/16:R)*hsecond
  simpa [quarticP₃] using hp3

 theorem quartic_double_extremal_sturm (b c d e y σ : ℝ) (hσ : σ^2=1)
    (h : y^4+b*y^3+c*y^2+d*y+e=0) (hd : 4*y^3+3*b*y^2+2*c*y+d=0)
    (hD : quarticSturmD b c d e≠0)
    (hq : 0<6*(quarticSturmE b c d e)^2-3*b*(quarticSturmE b c d e)*(quarticSturmD b c d e)+c*(quarticSturmD b c d e)^2)
    (hs : 0<σ*(quarticSturmD b c d e)*(b*quarticSturmD b c d e-4*quarticSturmE b c d e)) :
    ∀ r : ℝ, r^4+b*r^3+c*r^2+d*r+e=0 → σ*(r-y)≤0 := by
  let D := quarticSturmD b c d e
  let E := quarticSturmE b c d e
  have he : E= -D*y := by linear_combination quartic_common_root_linear b c d e y h hd
  have hD2 : 0<D^2 := sq_pos_of_ne_zero hD
  have hqy : 0<6*y^2+3*b*y+c := by
    change 0<6*E^2-3*b*E*D+c*D^2 at hq
    rw [he] at hq
    have hh : 6*(-D*y)^2-3*b*(-D*y)*D+c*D^2=D^2*(6*y^2+3*b*y+c) := by ring
    rw [hh] at hq
    exact (mul_pos_iff_of_pos_left hD2).mp hq
  have hsy : 0<σ*(4*y+b) := by
    change 0<σ*D*(b*D-4*E) at hs
    rw [he] at hs
    have hh : σ*D*(b*D-4*(-D*y))=D^2*(σ*(4*y+b)) := by ring
    rw [hh] at hs
    exact (mul_pos_iff_of_pos_left hD2).mp hs
  exact quartic_double_extremal b c d e y σ hσ h hd hqy hsy
#print axioms quartic_double_extremal
#print axioms quartic_common_root_linear
end CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof


