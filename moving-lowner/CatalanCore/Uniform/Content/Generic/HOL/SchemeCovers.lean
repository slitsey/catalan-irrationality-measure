module

public import CatalanCore.Uniform.Content.Generic.HOL.Bad

@[expose] public section

/-!
# The guard of the Riemann scheme: Fuchsian and rational exponents (Lemma S1, S2; ledger entry C07)

The paper (`N9-CONTENT-UNIVERSAL-HOLONOMIC-2026-11-24`, Lemma S2) says: HOL raises `NotRational` if a
normalised indicial coefficient is not in `ℚ` or a root is irrational, and `NotFuchsian` at an irregular
point; "no row applies in either case: the weight is not a G-datum".  So `SchemeCovers` *excludes*
irrational exponents and irregular points.  (It is a mathematical `Prop`; the Python algorithm decides it
by exact arithmetic over the orbit fields, there is no computable Lean instance.)
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

/-- All exponents rational: the indicial polynomials at `0`, `∞` split over `ℚ`, and at every finite
singular point the indicial polynomial is a nonzero scalar times the image of a rational polynomial
that splits over `ℚ` (normalised coefficients rational, roots rational). -/
def Recurrence.ExponentsRational (R : Recurrence ℚ) : Prop :=
  R.indicial0.roots.card = R.indicial0.natDegree ∧
  R.indicialInf.roots.card = R.indicialInf.natDegree ∧
  ∀ x0 : AlgebraicClosure ℚ, Polynomial.aeval x0 R.sPoly = 0 →
    ∃ (q : ℚ[X]) (c : AlgebraicClosure ℚ), c ≠ 0 ∧ q.roots.card = q.natDegree ∧
      R.dual.localIndicial x0 = Polynomial.C c * q.map (algebraMap ℚ (AlgebraicClosure ℚ))

/-- Fuchsian: regular singular at `0`, `∞` (`deg Q_jmin = deg Q_jmax = r`) and at every finite singular point. -/
def Recurrence.IsFuchsian (R : Recurrence ℚ) : Prop :=
  R.indicial0.natDegree = R.dual.r ∧ (R.Q R.jmax).natDegree = R.dual.r ∧
  ∀ x0 : AlgebraicClosure ℚ, Polynomial.aeval x0 R.sPoly = 0 → R.dual.IsRegularAt x0

/-- **The scheme guard**: Fuchsian with rational exponents. -/
def Recurrence.SchemeCovers (R : Recurrence ℚ) : Prop := R.IsFuchsian ∧ R.ExponentsRational

section HG

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

theorem ThetaOperator.isRegularAt_map (Op : ThetaOperator K) (x0 : K) (h : Op.IsRegularAt x0) :
    Op.IsRegularAt (algebraMap K L x0) := by
  unfold ThetaOperator.IsRegularAt at *
  rw [ThetaOperator.localTaylor_map, natTrailingDegree_map_inj _ (algebraMap K L).injective,
    ThetaOperator.localShift_map]
  rw [ThetaOperator.localTaylor_id] at h
  exact h

end HG

theorem HGData.indicialInf_eq (D : HGData ℚ) (hZ : D.Z ≠ 0) :
    D.recur.indicialInf = -(Polynomial.C (D.Z * (-1) ^ Multiset.card D.alpha) *
      (D.alpha.map fun a => Polynomial.X - Polynomial.C a).prod) := by
  have hne : D.recur.Q D.recur.d ≠ 0 := by
    show D.recur.Q 1 ≠ 0
    rw [HGData.Q1]
    simpa [Polynomial.C_eq_zero, hZ] using D.A_monic.ne_zero
  unfold Recurrence.indicialInf
  rw [Recurrence.jmax_eq_d _ hne]
  show ((D.recur.Q 1).comp _) = _
  rw [HGData.Q1, Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.C_comp, HGData.A_comp,
    ← mul_assoc, ← Polynomial.C_mul]

/-- **The scheme guard holds for a balanced order-1 term** with `Z ≠ 0`: the dual operator is Fuchsian
with rational exponents at `0`, `∞` and `1/Z`. -/
theorem HGData.schemeCovers (D : HGData ℚ) (hZ : D.Z ≠ 0) (hpos : 0 < Multiset.card D.alpha)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) : D.recur.SchemeCovers := by
  obtain ⟨m, hm⟩ : ∃ m, Multiset.card D.alpha = m + 1 := ⟨Multiset.card D.alpha - 1, by omega⟩
  have hβ : Multiset.card D.beta = m + 1 := by rw [← hc, hm]
  have hr : D.recur.dual.r = m + 1 := by rw [D.dual_r hZ, hm, hβ]; simp
  have hjmax : D.recur.jmax = 1 := by
    have hne : D.recur.Q D.recur.d ≠ 0 := by
      show D.recur.Q 1 ≠ 0
      rw [HGData.Q1]
      simpa [Polynomial.C_eq_zero, hZ] using D.A_monic.ne_zero
    exact D.recur.jmax_eq_d hne
  have hsplit : ∀ s : Multiset ℚ, ((s.map fun a => Polynomial.X - Polynomial.C a).prod).roots.card =
      ((s.map fun a => Polynomial.X - Polynomial.C a).prod).natDegree := by
    intro s
    rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
  have hfin : ∀ x0 : AlgebraicClosure ℚ, Polynomial.aeval x0 D.recur.sPoly = 0 →
      x0 = algebraMap ℚ (AlgebraicClosure ℚ) D.Z⁻¹ := by
    intro x0 hx0
    rw [D.sPoly_eq hZ hc] at hx0
    simp only [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hx0
    have hm1 : algebraMap ℚ (AlgebraicClosure ℚ) D.Z * x0 = 1 := by linear_combination -hx0
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_right hm1
  have hx : D.Z * D.Z⁻¹ = 1 := mul_inv_cancel₀ hZ
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [HGData.indicial0, hr]
    have : (D.beta.map fun b => Polynomial.X - Polynomial.C (1 - b)) =
        (D.beta.map fun b => 1 - b).map fun a => Polynomial.X - Polynomial.C a := by
      rw [Multiset.map_map]; rfl
    rw [this, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; simp [hβ]
  · rw [hjmax]
    show (D.recur.Q 1).natDegree = _
    rw [HGData.Q1, Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hZ, D.natDegree_A, hr, hm]
  · intro x0 hx0
    rw [hfin x0 hx0]
    exact D.recur.dual.isRegularAt_map _ (D.isRegularAt hm hβ hr _ hx)
  · rw [HGData.indicial0]
    have : (D.beta.map fun b => Polynomial.X - Polynomial.C (1 - b)) =
        (D.beta.map fun b => 1 - b).map fun a => Polynomial.X - Polynomial.C a := by
      rw [Multiset.map_map]; rfl
    rw [this]; exact hsplit _
  · rw [D.indicialInf_eq hZ, Polynomial.roots_neg, Polynomial.natDegree_neg,
      Polynomial.roots_C_mul _ (by simp [hZ]), Polynomial.natDegree_C_mul (by simp [hZ]),
      Polynomial.roots_multiset_prod_X_sub_C, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
  · intro x0 hx0
    rw [hfin x0 hx0, ThetaOperator.localIndicial_map]
    have hF := D.localIndicial_factor hZ hm hβ
    refine ⟨descPochhammer ℚ m * (Polynomial.X - Polynomial.C (D.beta.sum - D.alpha.sum - 1)),
      algebraMap ℚ _ (-(D.Z⁻¹ ^ m)), by simp [hZ], ?_, ?_⟩
    · have hne : descPochhammer ℚ m * (Polynomial.X - Polynomial.C (D.beta.sum - D.alpha.sum - 1)) ≠ 0 :=
        mul_ne_zero (monic_descPochhammer ℚ m).ne_zero (Polynomial.X_sub_C_ne_zero _)
      rw [Polynomial.roots_mul hne, roots_descPochhammer, Polynomial.roots_X_sub_C,
        Polynomial.natDegree_mul (monic_descPochhammer ℚ m).ne_zero (Polynomial.X_sub_C_ne_zero _),
        descPochhammer_natDegree, Polynomial.natDegree_X_sub_C]
      simp
    · have : D.recur.dual.localIndicial D.Z⁻¹ = D.recur.dual.localIndicial (D.Z⁻¹ : ℚ) := rfl
      rw [hF, Polynomial.map_mul, Polynomial.map_C]

end

end CatalanCore.Uniform.Content.Generic.HOL
