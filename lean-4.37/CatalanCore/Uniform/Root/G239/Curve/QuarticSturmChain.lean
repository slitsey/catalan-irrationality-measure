module

public import CatalanCore.Uniform.Root.G239.Curve.QuarticSturm

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial TauCeti.Sturm

theorem quartic_signed_chain (b c d e : ℝ)
    (hA : quarticSturmA b c≠0) (hD : quarticSturmD b c d e≠0)
    (hΔ : quarticDiscriminant 1 b c d e≠0) :
    IsSignedRemainderSeq [quarticP b c d e,quarticP₁ b c d,quarticP₂ b c d e,
      quarticP₃ b c d e,C (quarticDiscriminant 1 b c d e)] := by
  have hp : quarticP b c d e≠0 := by
    intro hh
    have hc := congrArg (fun p : ℝ[X] => p.coeff 4) hh
    norm_num [quarticP] at hc
  have hp₁ : quarticP₁ b c d≠0 := by
    intro hh
    have hcoeff : (quarticP₁ b c d).coeff 3=(4 : ℝ) := by
      unfold quarticP₁
      compute_degree!
    have hc := congrArg (fun p : ℝ[X] => p.coeff 3) hh
    rw [hcoeff,Polynomial.coeff_zero] at hc
    norm_num at hc
  have hp₂ : quarticP₂ b c d e≠0 := by
    intro hh
    have hc := congrArg (fun p : ℝ[X] => p.coeff 2) hh
    apply hA
    simpa [quarticP₂] using hc
  have hp₃ : quarticP₃ b c d e≠0 := by
    intro hh
    have hc := congrArg (fun p : ℝ[X] => p.coeff 1) hh
    apply hD
    simpa [quarticP₃] using hc
  have h₁ : IsRemainder (quarticP b c d e) (quarticP₁ b c d) (quarticP₂ b c d e) := by
    apply IsRemainder.of_identity 16 1 (4*X+C b) (by norm_num) (by norm_num)
    simpa using quartic_remainder₁ b c d e
  have h₂ : IsRemainder (quarticP₁ b c d) (quarticP₂ b c d e) (quarticP₃ b c d e) :=
    IsRemainder.of_identity ((quarticSturmA b c)^2) 16
      (C (4*quarticSturmA b c)*X+C (3*b*quarticSturmA b c-4*quarticSturmB b c d))
      (sq_pos_of_ne_zero hA) (by norm_num) (quartic_remainder₂ b c d e)
  have h₃ : IsRemainder (quarticP₂ b c d e) (quarticP₃ b c d e)
      (C (quarticDiscriminant 1 b c d e)) :=
    IsRemainder.of_identity ((quarticSturmD b c d e)^2) ((quarticSturmA b c)^2)
      (C (quarticSturmA b c*quarticSturmD b c d e)*X+
        C (quarticSturmB b c d*quarticSturmD b c d e-quarticSturmA b c*quarticSturmE b c d e))
      (sq_pos_of_ne_zero hD) (sq_pos_of_ne_zero hA) (quartic_remainder₃ b c d e)
  have htail : IsSignedRemainderSeq [quarticP₃ b c d e,C (quarticDiscriminant 1 b c d e)] := by
    apply IsSignedRemainderSeq.pair hp₃
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hΔ)).dvd
  exact IsSignedRemainderSeq.cons hp h₁
    (IsSignedRemainderSeq.cons hp₁ h₂ (IsSignedRemainderSeq.cons hp₂ h₃ htail))

theorem quartic_tarski_seed (b c d e : ℝ) :
    IsTarskiSeed (quarticP b c d e) 1 (quarticP₁ b c d) := by
  simpa only [one_mul,quarticP_derivative] using IsTarskiSeed.mul_derivative (quarticP b c d e) 1

#print axioms quartic_signed_chain

end CatalanCore.Uniform.Root.G239.Curve
