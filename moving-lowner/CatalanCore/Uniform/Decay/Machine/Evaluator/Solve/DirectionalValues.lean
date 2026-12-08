module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientCalculus

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals.Coefficients
open scoped BigOperators

 theorem coefficientTuple_blockValue {n : ℕ} (R B D : CoefficientPolynomial n) (b : Block)
    (x : Fin n → ℝ) (t : ℝ) :
    blockValue (coefficientLayout R B D) b (fun i => Scalar.eval (coefficientTuple R B D i) x) t =
      (match b with | .radicand => R | .numerator => B | .denominator => D).eval x t := by
  cases b
  all_goals
    rw [CoefficientPolynomial.eval_eq_sum]
    unfold blockValue
    rw [← Fin.sum_univ_def]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [coefficient,coefficientTuple_index,ComplexScalar.eval,ite_true,ite_false,Bool.false_eq_true]
    dsimp only [coefficientLayout,Layout.count] at k
    first
    | rw [List.getD_eq_get R ComplexScalar.zero k]
    | rw [List.getD_eq_get B ComplexScalar.zero k]
    | rw [List.getD_eq_get D ComplexScalar.zero k]

namespace CoefficientSlot

noncomputable def block {n : ℕ} (S : CoefficientSlot n) (b : Block) (x : Fin n → ℝ) (t : ℝ) : ℂ :=
  blockValue S.layout b (S.map x) t

noncomputable def blockDirection {n : ℕ} (S : CoefficientSlot n) (b : Block)
    (x : Fin n → ℝ) (j : Fin n) (t : ℝ) : ℂ := (S.polynomial b).derivative j |>.eval x t

noncomputable def physicalIntegrand {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ) : ℂ :=
  (S.amplitude : ℂ)*S.descriptor.integrand (S.map x) (Y x) t

theorem block_eq_polynomial {n : ℕ} (S : CoefficientSlot n) (b : Block) (x : Fin n → ℝ) (t : ℝ) :
    S.block b x t=(S.polynomial b).eval x t := S.blockValue_eq_polynomial b x t

theorem block_hasFDerivAt {n : ℕ} (S : CoefficientSlot n) (b : Block) (x : Fin n → ℝ) (t : ℝ) :
    HasFDerivAt (fun u => S.block b u t) ((S.polynomial b).differential x t) x := by
  simpa only [block_eq_polynomial] using (S.polynomial b).hasFDerivAt x t

theorem block_differential_column {n : ℕ} (S : CoefficientSlot n) (b : Block)
    (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    (S.polynomial b).differential x t (Pi.single j 1)=S.blockDirection b x j t :=
  (S.polynomial b).differential_column x t j

theorem directional_block_eq {n : ℕ} (S : CoefficientSlot n) (j : Fin n)
    (b : Block) (x : Fin n → ℝ) (t : ℝ) :
    let (R,U,V) := S.directionPolynomials j
    (S.directional j).block b x t=
      (match b with | .radicand => R | .numerator => U | .denominator => V).eval x t := by
  dsimp only [directional,block,map]
  exact coefficientTuple_blockValue _ _ _ b x t

theorem directional_radicand {n : ℕ} (S : CoefficientSlot n) (j : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    (S.directional j).block .radicand x t=S.block .radicand x t := by
  simpa only [directionPolynomials,block_eq_polynomial] using S.directional_block_eq j .radicand x t

theorem directional_numerator {n : ℕ} (S : CoefficientSlot n) (j : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    (S.directional j).block .numerator x t=
      2*S.block .radicand x t*(S.blockDirection .numerator x j t*S.block .denominator x t-
        S.block .numerator x t*S.blockDirection .denominator x j t)-
      S.block .numerator x t*S.block .denominator x t*S.blockDirection .radicand x j t := by
  have h := S.directional_block_eq j .numerator x t
  simpa only [directionPolynomials,CoefficientPolynomial.eval_sub,CoefficientPolynomial.eval_mul,
    CoefficientPolynomial.eval_scale,ComplexScalar.eval_constant,Rat.cast_ofNat,Rat.cast_zero,
    zero_mul,add_zero,mul_assoc,blockDirection,block_eq_polynomial] using h

theorem directional_denominator {n : ℕ} (S : CoefficientSlot n) (j : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    (S.directional j).block .denominator x t=2*S.block .denominator x t^2*S.block .radicand x t := by
  have h := S.directional_block_eq j .denominator x t
  simpa only [directionPolynomials,CoefficientPolynomial.eval_mul,CoefficientPolynomial.eval_scale,
    ComplexScalar.eval_constant,Rat.cast_ofNat,Rat.cast_zero,zero_mul,add_zero,pow_two,
    mul_assoc,block_eq_polynomial] using h

end CoefficientSlot

#print axioms CoefficientSlot.directional_numerator
#print axioms CoefficientSlot.directional_denominator

end CatalanCore.Uniform.Decay.Machine.SolveAux
