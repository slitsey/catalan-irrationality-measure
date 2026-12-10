module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryValues

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanMeasure.Parametric

noncomputable def AlgebraicData.realNodeCore {P : Parameters} (d : AlgebraicData P) : ℝ :=
  let t := d.ca
  let B := (AlgebraicData.a2 P-AlgebraicData.b2 P)*t-
    (2*AlgebraicData.a3 P+AlgebraicData.b1 P)*(t-1)
  (t+1)*B^2-4*d.N2Real t+4*t*(t-1)*(t+1)*B*d.ya-
    8*t^2*(t-1)^2*(t+1)*d.ya^2

theorem unique_real_root_of_double_discriminant_neg (a b c d e y : ℝ)
    (h : a*y^4+b*y^3+c*y^2+d*y+e=0)
    (hy : 4*a*y^3+3*b*y^2+2*c*y+d=0)
    (hdisc : (b+2*a*y)^2-4*a*(c+2*b*y+3*a*y^2)<0)
    (r : ℝ) (hr : a*r^4+b*r^3+c*r^2+d*r+e=0) : r=y := by
  have hd : d= -4*a*y^3-3*b*y^2-2*c*y := by linear_combination hy
  have he : e=3*a*y^4+2*b*y^3+c*y^2 := by linear_combination h-y*hy
  have hfactor : a*r^4+b*r^3+c*r^2+d*r+e=
      (r-y)^2*(a*r^2+(b+2*a*y)*r+(c+2*b*y+3*a*y^2)) := by
    rw [hd,he]
    ring
  have hq : a*r^2+(b+2*a*y)*r+(c+2*b*y+3*a*y^2)≠0 := by
    intro hz
    have hs : (2*a*r+(b+2*a*y))^2=(b+2*a*y)^2-4*a*(c+2*b*y+3*a*y^2) := by
      linear_combination 4*a*hz
    exact (sq_nonneg _).not_gt (hs.symm ▸ hdisc)
  rw [hfactor] at hr
  have hs : (r-y)^2=0 := (mul_eq_zero.mp hr).resolve_right hq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

#print axioms unique_real_root_of_double_discriminant_neg

end CatalanCore.Uniform.Root.G239.Curve
