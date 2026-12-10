module
public import CatalanCore.Uniform.Root.G239.Curve.QuarticSturm
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Polynomial

theorem quartic_common_root_of_discriminant (b c d e : ℂ)
    (hq : quarticDiscriminant 1 b c d e = 0) :
    ∃ y : ℂ, y^4+b*y^3+c*y^2+d*y+e = 0 ∧ 4*y^3+3*b*y^2+2*c*y+d = 0 := by
  let A := quarticSturmA b c
  let D := quarticSturmD b c d e
  let E := quarticSturmE b c d e
  have heval (y : ℂ) := congrArg (Polynomial.eval y) (quartic_remainder₁ b c d e)
  have heval₂ (y : ℂ) := congrArg (Polynomial.eval y) (quartic_remainder₂ b c d e)
  have heval₃ (y : ℂ) := congrArg (Polynomial.eval y) (quartic_remainder₃ b c d e)
  simp only [eval_mul,eval_sub,eval_add,eval_C,eval_pow,eval_X,eval_ofNat] at heval heval₂ heval₃
  by_cases hA : A = 0
  · have hc : c = 3*b^2/8 := by
      dsimp [A,quarticSturmA] at hA
      linear_combination -(1/8:ℂ)*hA
    let q := d-b^3/16
    let r := e-b*d/4+3*b^4/256
    have hdr : 256*r^3-27*q^4 = 0 := by
      rw [hc] at hq
      unfold quarticDiscriminant at hq
      dsimp [r,q]
      linear_combination hq
    have hp (x : ℂ) :
        (x-b/4)^4+b*(x-b/4)^3+c*(x-b/4)^2+d*(x-b/4)+e = x^4+q*x+r := by
      rw [hc]; dsimp [q,r]; ring
    have hpy (x : ℂ) :
        4*(x-b/4)^3+3*b*(x-b/4)^2+2*c*(x-b/4)+d = 4*x^3+q := by
      rw [hc]; dsimp [q]; ring
    by_cases hq0 : q = 0
    · have hr0 : r = 0 := by
        rw [hq0] at hdr
        have hh : r^3 = 0 := by linear_combination (1/256:ℂ)*hdr
        exact eq_zero_of_pow_eq_zero hh
      refine ⟨0-b/4,?_,?_⟩
      · simpa [hq0,hr0] using hp 0
      · simpa [hq0] using hpy 0
    · let x := -4*r/(3*q)
      have hx : 4*x^3+q = 0 := by
        dsimp [x]
        field_simp [hq0]
        linear_combination -(1:ℂ)*hdr
      have hx4 : x^4+q*x+r = 0 := by
        have hqx : 3*q*x = -4*r := by dsimp [x]; field_simp [hq0]
        linear_combination (x/4)*hx+(1/4:ℂ)*hqx
      exact ⟨x-b/4,(hp x).trans hx4,(hpy x).trans hx⟩
  · have hA' : quarticSturmA b c ≠ 0 := hA
    by_cases hD : D = 0
    · have hE : E = 0 := by
        have hh := heval₃ 0
        rw [hq] at hh
        change D^2*(quarticP₂ b c d e).eval 0 =
          (A*D*0+(quarticSturmB b c d*D-A*E))*(quarticP₃ b c d e).eval 0-A^2*0 at hh
        simpa [hD,quarticP₃,E,hA] using hh
      have hp2deg : (quarticP₂ b c d e).natDegree = 2 := by
        unfold quarticP₂
        compute_degree!
      have hp2 : 0 < (quarticP₂ b c d e).degree :=
        natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨y,hy⟩ := Complex.exists_root hp2
      have hp3 : (quarticP₃ b c d e).eval y = 0 := by
        simp [quarticP₃,show quarticSturmD b c d e = 0 from hD,
          show quarticSturmE b c d e = 0 from hE]
      have hp1 : (quarticP₁ b c d).eval y = 0 := by
        have hh := heval₂ y
        rw [show (quarticP₂ b c d e).eval y = 0 from hy,hp3] at hh
        exact (mul_eq_zero.mp (by simpa only [mul_zero,sub_self] using hh)).resolve_left (pow_ne_zero 2 hA')
      have hp0 : (quarticP b c d e).eval y = 0 := by
        have hh := heval y
        rw [hp1,show (quarticP₂ b c d e).eval y = 0 from hy] at hh
        linear_combination (1/16:ℂ)*hh
      refine ⟨y,?_,?_⟩
      · simpa [quarticP] using hp0
      · simpa [quarticP₁] using hp1
    · let y := -E/D
      have hp3 : (quarticP₃ b c d e).eval y = 0 := by
        simp [quarticP₃,y]; change D*(-E/D)+E = 0
        field_simp
        ring
      have hp2 : (quarticP₂ b c d e).eval y = 0 := by
        have hh := heval₃ y
        rw [hp3,hq] at hh
        exact (mul_eq_zero.mp (by simpa only [mul_zero,sub_self] using hh)).resolve_left (pow_ne_zero 2 hD)
      have hp1 : (quarticP₁ b c d).eval y = 0 := by
        have hh := heval₂ y
        rw [hp2,hp3] at hh
        exact (mul_eq_zero.mp (by simpa only [mul_zero,sub_self] using hh)).resolve_left (pow_ne_zero 2 hA')
      have hp0 : (quarticP b c d e).eval y = 0 := by
        have hh := heval y
        rw [hp1,hp2] at hh
        linear_combination (1/16:ℂ)*hh
      refine ⟨y,?_,?_⟩
      · simpa [quarticP] using hp0
      · simpa [quarticP₁] using hp1
#print axioms quartic_common_root_of_discriminant
end CatalanCore.Uniform.Root.G239.Curve
