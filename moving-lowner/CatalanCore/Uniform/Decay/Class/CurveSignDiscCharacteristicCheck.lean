module

public import CatalanCore.Uniform.Decay.Class.CurveSignDiscCharacteristic
public import CatalanCore.Uniform.Decay.Class.CurveSignClosedFormIdentity

@[expose] public section
namespace CatalanCore.Uniform.Decay.Class.CurveSign

open CatalanCore.Uniform.Decay.CurveSign

def formalVariable {n : ℕ} (i : CandidateKept n) : SturmPolynomialExpr n :=
  [⟨1, fun j => if j = i then 1 else 0⟩]

def formalDifference {n : ℕ} (p q : SturmPolynomialExpr n) : SturmPolynomialExpr n :=
  p ++ CandidatePolynomial.neg q

private theorem specialize_variable {n : ℕ} (θ : Fin n → ℂ) (i : CandidateKept n) :
    closedFormSpecialize θ (formalVariable i) =
      i.elim Polynomial.X (fun j => Polynomial.C (θ j)) := by
  let f : CandidateKept n → Polynomial ℂ :=
    fun j => j.elim Polynomial.X (fun k => Polynomial.C (θ k))
  change CandidatePolynomial.eval (Polynomial.C.comp (Rat.castHom ℂ)) f (formalVariable i) = f i
  have prod : (∏ j, f j ^ (if j = i then 1 else 0)) = f i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ different
      simp [different]
    · simp
  simp [formalVariable, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial, prod]

private theorem specialize_difference {n : ℕ} (θ : Fin n → ℂ) (p q : SturmPolynomialExpr n) :
    closedFormSpecialize θ (formalDifference p q) =
      closedFormSpecialize θ p - closedFormSpecialize θ q := by
  have neg : closedFormSpecialize θ (CandidatePolynomial.neg q) = -closedFormSpecialize θ q := by
    induction q with
    | nil => simp [closedFormSpecialize, CandidatePolynomial.neg, CandidatePolynomial.eval]
    | cons term tail ih =>
      simp only [closedFormSpecialize, CandidatePolynomial.neg, CandidatePolynomial.eval, List.map_cons,
        List.sum_cons] at *
      simpa only [CandidatePolynomial.evalMonomial, map_neg, neg_mul, neg_add_rev, add_comm, ih]
  simp [formalDifference, closedFormSpecialize, CandidatePolynomial.eval, sub_eq_add_neg] at neg ⊢
  exact neg

def formalRootProduct {n : ℕ} (roots : List (Fin n)) : SturmPolynomialExpr n :=
  CandidatePolynomial.product (roots.map (fun i => formalDifference (formalVariable none) (formalVariable (some i))))

private theorem specialize_root_product {n : ℕ} (θ : Fin n → ℂ) (roots : List (Fin n))
    (real : ∀ i ∈ roots, (θ i).im = 0) :
    closedFormSpecialize θ (formalRootProduct roots) =
      realFactorPolynomial (roots.map (fun i => (θ i).re)) := by
  induction roots with
  | nil => simp [formalRootProduct, realFactorPolynomial, closedFormSpecialize, CandidatePolynomial.product,
      CandidatePolynomial.one, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]
  | cons i rest ih =>
    have eq : (↑(θ i).re : ℂ) = θ i := by
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, real i (List.mem_cons_self)]
    change closedFormSpecialize θ
      (CandidatePolynomial.mul (formalDifference (formalVariable none) (formalVariable (some i)))
        (formalRootProduct rest)) = _
    rw [show closedFormSpecialize θ (CandidatePolynomial.mul
      (formalDifference (formalVariable none) (formalVariable (some i))) (formalRootProduct rest)) =
      closedFormSpecialize θ (formalDifference (formalVariable none) (formalVariable (some i))) *
        closedFormSpecialize θ (formalRootProduct rest) from CandidatePolynomial.eval_mul _ _ _ _,
      specialize_difference, specialize_variable, specialize_variable,
      ih (fun j hj => real j (List.mem_cons_of_mem i hj))]
    simp [realFactorPolynomial, eq]

/-- Finite algebraic and scalar checks for a characteristic on the
normalized single-branch disc. Root IDs and scale IDs refer to the exact
solution and its algebraic auxiliaries. -/
structure DiscCharacteristicData (n : ℕ) where
  numerator : SturmPolynomialExpr n
  tip : Fin n
  conjugateTip : Fin n
  denominatorRoots : List (Fin n)
  denominatorScale : Fin n
  discriminantRoots : List (Fin n)
  discriminantScale : Fin n
  equations : List (SturmPolynomialExpr n)
  multipliers : List (SturmPolynomialExpr n)
  tipHeight : RatInterval
  denominatorScaleValue : RatInterval
  discriminantScaleValue : RatInterval
  tipRatio : RatInterval

noncomputable def DiscCharacteristicData.factors {n : ℕ} (d : DiscCharacteristicData n)
    (theta : Fin n → ℂ) : CharacteristicDiscFactors where
  tip := theta d.tip
  numerator := closedFormSpecialize theta d.numerator
  denominatorRoots := d.denominatorRoots.map (fun i => (theta i).re)
  denominatorScale := theta d.denominatorScale
  discriminantRoots := d.discriminantRoots.map (fun i => (theta i).re)
  discriminantScale := theta d.discriminantScale

def formalSquare {n : ℕ} (p : SturmPolynomialExpr n) : SturmPolynomialExpr n :=
  CandidatePolynomial.mul p p

private theorem specialize_square {n : ℕ} (theta : Fin n → ℂ) (p : SturmPolynomialExpr n) :
    closedFormSpecialize theta (formalSquare p) = closedFormSpecialize theta p ^ 2 := by
  rw [pow_two]
  exact CandidatePolynomial.eval_mul _ _ _ _

def DiscCharacteristicData.denominatorExpr {n : ℕ} (d : DiscCharacteristicData n) :
    SturmPolynomialExpr n :=
  CandidatePolynomial.mul (formalSquare (formalVariable (some d.denominatorScale)))
    (formalRootProduct d.denominatorRoots)

def DiscCharacteristicData.discriminantExpr {n : ℕ} (d : DiscCharacteristicData n) :
    SturmPolynomialExpr n :=
  CandidatePolynomial.product
    [formalSquare (formalVariable (some d.discriminantScale)), formalRootProduct d.discriminantRoots,
      formalDifference (formalVariable none) (formalVariable (some d.tip)),
      formalDifference (formalVariable none) (formalVariable (some d.conjugateTip))]

def checkDiscCharacteristic {n : ℕ} (d : DiscCharacteristicData n) : Bool :=
  checkClosedFormPolynomialIdentity (formalDifference (formalSquare d.numerator) d.denominatorExpr)
    d.discriminantExpr d.equations d.multipliers &&
  d.tipHeight.strictPositive && d.denominatorScaleValue.excludesZero &&
  d.discriminantScaleValue.excludesZero && d.tipRatio.strictPositive

/-- Interpretation of exact selected parameters and checked evaluator
values, shared by each specialization of this factor checker. -/
structure DiscCharacteristicData.ParameterBinding {n : ℕ} (d : DiscCharacteristicData n)
    (theta : Fin n → ℂ) : Prop where
  denominatorRootsReal : ∀ i ∈ d.denominatorRoots, (theta i).im = 0
  discriminantRootsReal : ∀ i ∈ d.discriminantRoots, (theta i).im = 0
  conjugateTip : theta d.conjugateTip = starRingEnd ℂ (theta d.tip)
  equations : ∀ p ∈ d.equations, closedFormSpecialize theta p = 0
  tipHeight : d.tipHeight.Contains (theta d.tip).im
  denominatorScale : d.denominatorScaleValue.Contains (theta d.denominatorScale).re
  discriminantScale : d.discriminantScaleValue.Contains (theta d.discriminantScale).re
  tipRatio : d.tipRatio.Contains (((d.factors theta).numerator.eval (theta d.tip)) /
    (d.factors theta).denominator 0).re

theorem checkDiscCharacteristic_sound {n : ℕ} {d : DiscCharacteristicData n}
    {theta : Fin n → ℂ} (accepted : checkDiscCharacteristic d = true)
    (binding : d.ParameterBinding theta) :
    let f := d.factors theta
    0 < f.tip.im ∧ f.denominatorScale ≠ 0 ∧ f.discriminantScale ≠ 0 ∧
      f.numerator ^ 2 - f.denominatorSquare = f.expectedDiscriminant ∧
      0 < (f.numerator.eval f.tip / f.denominator 0).re := by
  simp only [checkDiscCharacteristic, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨identity, tip⟩, den⟩, disc⟩, ratio⟩ := accepted
  have denScale : (theta d.denominatorScale).re ≠ 0 :=
    RatInterval.ne_zero_of_excludesZero den binding.denominatorScale
  have discScale : (theta d.discriminantScale).re ≠ 0 :=
    RatInterval.ne_zero_of_excludesZero disc binding.discriminantScale
  refine ⟨RatInterval.pos_of_strictPositive tip binding.tipHeight, fun eq => denScale ?_,
    fun eq => discScale ?_, ?_, RatInterval.pos_of_strictPositive ratio binding.tipRatio⟩
  · exact congrArg Complex.re eq
  · exact congrArg Complex.re eq
  have formal := checkClosedFormPolynomialIdentity_sound identity theta binding.equations
  have denominator : closedFormSpecialize theta d.denominatorExpr = (d.factors theta).denominatorSquare := by
    unfold DiscCharacteristicData.denominatorExpr
    rw [show closedFormSpecialize theta (CandidatePolynomial.mul
        (formalSquare (formalVariable (some d.denominatorScale))) (formalRootProduct d.denominatorRoots)) =
      closedFormSpecialize theta (formalSquare (formalVariable (some d.denominatorScale))) *
        closedFormSpecialize theta (formalRootProduct d.denominatorRoots) from CandidatePolynomial.eval_mul _ _ _ _,
      specialize_square, specialize_variable,
      specialize_root_product theta d.denominatorRoots binding.denominatorRootsReal]
    simp [CharacteristicDiscFactors.denominatorSquare, DiscCharacteristicData.factors, ← map_pow]
  have expected : closedFormSpecialize theta d.discriminantExpr = (d.factors theta).expectedDiscriminant := by
    change closedFormSpecialize theta (CandidatePolynomial.product _) = _
    rw [show closedFormSpecialize theta (CandidatePolynomial.product _) =
      (List.map (closedFormSpecialize theta) _).prod from CandidatePolynomial.eval_product _ _ _]
    simp [DiscCharacteristicData.discriminantExpr, specialize_square, specialize_variable, specialize_difference,
      specialize_root_product theta d.discriminantRoots binding.discriminantRootsReal,
      CharacteristicDiscFactors.expectedDiscriminant, DiscCharacteristicData.factors, binding.conjugateTip,
      ← map_pow, mul_assoc]
  rw [specialize_difference, specialize_square, denominator, expected] at formal
  exact formal

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.checkDiscCharacteristic_sound
