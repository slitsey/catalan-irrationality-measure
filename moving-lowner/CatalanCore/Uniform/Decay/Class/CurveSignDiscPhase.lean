module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Filter Set Metric
open scoped Topology

/-- A nonvanishing analytic factor has an analytic logarithm on a disc.
The prescribed value at the centre fixes the additive phase. -/
theorem disk_logarithm {G : ℂ → ℂ} {c initial : ℂ} {r : ℝ}
    (positive : 0 < r) (analytic : AnalyticOnNhd ℂ G (ball c r))
    (nonzero : ∀ z ∈ ball c r, G z ≠ 0) (initialValue : Complex.exp initial = G c) :
    ∃ F : ℂ → ℂ, F c = initial ∧ AnalyticOnNhd ℂ F (ball c r) ∧
      (∀ z ∈ ball c r, HasDerivAt F (deriv G z / G z) z) ∧
      EqOn (Complex.exp ∘ F) G (ball c r) := by
  have centre : c ∈ ball c r := mem_ball_self positive
  have logDerivative : DifferentiableOn ℂ (fun z => deriv G z / G z) (ball c r) :=
    fun z hz => (((analytic z hz).deriv.div (analytic z hz) (nonzero z hz)).differentiableAt).differentiableWithinAt
  obtain ⟨F, atCentre, derivative⟩ := logDerivative.isExactOn_ball.with_val_at c initial
  have diff : DifferentiableOn ℂ F (ball c r) :=
    fun z hz => (derivative z hz).differentiableAt.differentiableWithinAt
  let Q := fun z => Complex.exp (-F z) * G z
  have zeroDerivative (z : ℂ) (hz : z ∈ ball c r) : HasDerivAt Q 0 z := by
    convert (derivative z hz).neg.cexp.mul (analytic z hz).differentiableAt.hasDerivAt using 1
    field_simp [nonzero z hz]
    ring
  have initialQ : Q c = 1 := by
    simp [Q, atCentre, Complex.exp_neg, initialValue, nonzero c centre]
  have constant : EqOn Q (fun _ => 1) (ball c r) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
      (fun z hz => (zeroDerivative z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (1 : ℂ)) (fun z hz => by rw [(zeroDerivative z hz).deriv, deriv_const _ _])
      centre initialQ
  refine ⟨F, atCentre, diff.analyticOnNhd isOpen_ball, derivative, ?_⟩
  intro z hz
  have hz' := constant hz
  change Complex.exp (-F z) * G z = 1 at hz'
  calc
    Complex.exp (F z) = Complex.exp (F z) * (Complex.exp (-F z) * G z) := by rw [hz', mul_one]
    _ = G z := by rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Algebraically reciprocal characteristic factors produce the actual
analytic phase and its derivative from a single normalized logarithm. -/
theorem disk_characteristic_phase {N Pi D : ℂ → ℂ} {c initial : ℂ} {r : ℝ}
    (positive : 0 < r) (num : AnalyticOnNhd ℂ N (ball c r))
    (den : AnalyticOnNhd ℂ Pi (ball c r)) (squareRoot : AnalyticOnNhd ℂ D (ball c r))
    (nonzero : ∀ z ∈ ball c r, Pi z ≠ 0)
    (square : ∀ z ∈ ball c r, D z ^ 2 = N z ^ 2 - Pi z ^ 2)
    (initialValue : Complex.exp initial = (N c + D c) / Pi c) :
    ∃ F : ℂ → ℂ, F c = initial ∧ AnalyticOnNhd ℂ F (ball c r) ∧
      (∀ z ∈ ball c r, HasDerivAt F
        (deriv (fun w => (N w + D w) / Pi w) z / ((N z + D z) / Pi z)) z) ∧
      (∀ z ∈ ball c r, Complex.cosh (F z) * Pi z = N z) := by
  let G := fun z => (N z + D z) / Pi z
  have cross (z : ℂ) (hz : z ∈ ball c r) : (N z + D z) * (N z - D z) = Pi z ^ 2 := by
    linear_combination -(square z hz)
  have reciprocal (z : ℂ) (hz : z ∈ ball c r) : G z * ((N z - D z) / Pi z) = 1 := by
    dsimp only [G]
    rw [div_mul_div_comm, cross z hz, ← sq, div_self (pow_ne_zero _ (nonzero z hz))]
  have nonzeroG (z : ℂ) (hz : z ∈ ball c r) : G z ≠ 0 := by
    intro eq
    have product := reciprocal z hz
    rw [eq, zero_mul] at product
    exact zero_ne_one product
  obtain ⟨F, anchor, analytic, derivative, lifts⟩ := disk_logarithm positive
    (fun z hz => ((num z hz).add (squareRoot z hz)).div (den z hz) (nonzero z hz)) nonzeroG initialValue
  refine ⟨F, anchor, analytic, derivative, ?_⟩
  intro z hz
  have exp := lifts hz
  change Complex.exp (F z) = G z at exp
  have inverse : Complex.exp (-F z) = (N z - D z) / Pi z := by
    rw [Complex.exp_neg, exp]
    calc
      (G z)⁻¹ = (G z)⁻¹ * 1 := by rw [mul_one]
      _ = (G z)⁻¹ * (G z * ((N z - D z) / Pi z)) := by rw [reciprocal z hz]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (nonzeroG z hz), one_mul]
  rw [Complex.cosh, exp, inverse]
  dsimp only [G]
  field_simp [nonzero z hz]
  ring

/-- Integrate the actual normalized phase differential on a disc. -/
theorem disk_phase_primitive {F projection : ℂ → ℂ} {c initial : ℂ} {r : ℝ}
    (phase : AnalyticOnNhd ℂ F (ball c r)) (project : AnalyticOnNhd ℂ projection (ball c r)) :
    ∃ W : ℂ → ℂ, W c = initial ∧ AnalyticOnNhd ℂ W (ball c r) ∧
      ∀ z ∈ ball c r, HasDerivAt W (F z * deriv projection z) z := by
  have analytic : AnalyticOnNhd ℂ (fun z => F z * deriv projection z) (ball c r) :=
    fun z hz => (phase z hz).mul (project z hz).deriv
  obtain ⟨W, anchor, derivative⟩ :=
    analytic.differentiableOn.isExactOn_ball.with_val_at c initial
  have diff : DifferentiableOn ℂ W (ball c r) :=
    fun z hz => (derivative z hz).differentiableAt.differentiableWithinAt
  exact ⟨W, anchor, diff.analyticOnNhd isOpen_ball, derivative⟩

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.disk_characteristic_phase
