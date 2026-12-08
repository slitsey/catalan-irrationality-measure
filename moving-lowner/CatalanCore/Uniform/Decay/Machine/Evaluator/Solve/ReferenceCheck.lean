module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientCalculus
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.BranchOrientation

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux
open Lowner.Integrals.Coefficients CatalanCore.Uniform.Decay.CurveSign

namespace CoefficientPolynomial

def atRational {n : ℕ} : CoefficientPolynomial n → ℚ → ComplexScalar n
  | [],_ => .zero
  | a::p,q => .add a (.mul (.constant q 0) (atRational p q))

theorem atRational_eval {n : ℕ} (p : CoefficientPolynomial n) (q : ℚ) (x : Fin n → ℝ) :
    (atRational p q).eval x=p.eval x (q : ℝ) := by
  induction p with
  | nil => simp [atRational,eval]
  | cons a p ih =>
    simp only [atRational,ComplexScalar.eval_add,ComplexScalar.eval_mul,ComplexScalar.eval_constant,ih,eval]
    norm_cast
    simp

end CoefficientPolynomial

namespace ComplexScalar

theorem eval_re {n : ℕ} (a : ComplexScalar n) (x : Fin n → ℝ) : (a.eval x).re=a.re.eval x := by simp [eval]
theorem eval_im {n : ℕ} (a : ComplexScalar n) (x : Fin n → ℝ) : (a.eval x).im=a.im.eval x := by simp [eval]

end ComplexScalar

namespace CoefficientSlot

def midpointRadicand {n : ℕ} (S : CoefficientSlot n) : ComplexScalar n :=
  CoefficientPolynomial.atRational (S.polynomial .radicand) (1/2)

def referenceForm {n : ℕ} (S : CoefficientSlot n) : Scalar n :=
  .add (.mul (.const (S.normalizer.1^2-S.normalizer.2^2)) S.midpointRadicand.re)
    (.mul (.const (2*S.normalizer.1*S.normalizer.2)) S.midpointRadicand.im)

def referenceCheck {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) : Bool :=
  (S.referenceForm.enclosure lo hi).value.strictPositive

theorem normalizer_ne_complex {n : ℕ} (S : CoefficientSlot n) :
    Lowner.Integrals.Coefficients.normalizer S.normalizer≠0 := by
  intro hz
  have hr : (S.normalizer.1 : ℝ)=0 := by simpa [Lowner.Integrals.Coefficients.normalizer] using congrArg Complex.re hz
  have hi : (S.normalizer.2 : ℝ)=0 := by simpa [Lowner.Integrals.Coefficients.normalizer] using congrArg Complex.im hz
  rcases S.normalizer_ne with h|h
  · apply h; exact_mod_cast hr
  · apply h; exact_mod_cast hi

theorem midpointRadicand_eval {n : ℕ} (S : CoefficientSlot n) (x : Fin n → ℝ) :
    S.midpointRadicand.eval x=blockValue S.layout .radicand (S.map x) (1/2) := by
  rw [midpointRadicand,CoefficientPolynomial.atRational_eval]
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (S.blockValue_eq_polynomial .radicand x (1/2)).symm

theorem referenceForm_eval {n : ℕ} (S : CoefficientSlot n) (x : Fin n → ℝ) :
    S.referenceForm.eval x=
      (blockValue S.layout .radicand (S.map x) (1/2)).re*(Lowner.Integrals.Coefficients.normalizer S.normalizer^2).re+
      (blockValue S.layout .radicand (S.map x) (1/2)).im*(Lowner.Integrals.Coefficients.normalizer S.normalizer^2).im := by
  have hr := congrArg Complex.re (S.midpointRadicand_eval x)
  have hi := congrArg Complex.im (S.midpointRadicand_eval x)
  simp only [ComplexScalar.eval_re,ComplexScalar.eval_im] at hr hi
  unfold referenceForm
  change ((S.normalizer.1^2-S.normalizer.2^2 : ℚ) : ℝ)*S.midpointRadicand.re.eval x+
    ((2*S.normalizer.1*S.normalizer.2 : ℚ) : ℝ)*S.midpointRadicand.im.eval x=_
  rw [hr,hi]
  simp only [Lowner.Integrals.Coefficients.normalizer,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.ratCast_re,Complex.ratCast_im,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  ring

theorem referenceCheck_sound {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ)
    (h : S.referenceCheck lo hi=true) {x : Fin n → ℝ} (hx : InBox lo hi x) :
    0<(blockValue S.layout .radicand (S.map x) (1/2)/(Lowner.Integrals.Coefficients.normalizer S.normalizer)^2).re := by
  have hp := RatInterval.pos_of_strictPositive h (S.referenceForm.enclosure_contains lo hi hx).1
  rw [S.referenceForm_eval x] at hp
  rw [Complex.div_re,← add_div]
  exact div_pos hp (Complex.normSq_pos.mpr (pow_ne_zero 2 S.normalizer_ne_complex))

end CoefficientSlot
#print axioms CoefficientSlot.referenceCheck_sound
end CatalanCore.Uniform.Decay.Machine.SolveAux
