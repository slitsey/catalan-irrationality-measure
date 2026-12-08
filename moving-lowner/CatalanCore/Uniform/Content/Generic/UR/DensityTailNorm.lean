module

public import CatalanCore.Uniform.Content.Generic.UR.DensityNormalCells
public import CatalanCore.Uniform.Content.Generic.UR.DensityTailPartition

@[expose] public section

/-! The normaliser's coefficients on a reciprocal tail phase. -/

set_option autoImplicit false

open Set

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The five rational coefficients of one of the formulas in `TailData.cov`. -/
structure TailCoefficients where
  aConst : ℚ
  aLin : ℚ
  bConst : ℚ
  bLin : ℚ
  bQuad : ℚ

noncomputable def TailCoefficients.eval (c : TailCoefficients) (k t : ℝ) : ℝ :=
  ((c.aConst : ℝ) + c.aLin * k) +
    ((c.bConst : ℝ) + c.bLin * k + c.bQuad * k ^ 2) / (k + t)

/-- The coefficients of a sum, in terms of the coefficients of its summands. -/
def TailCoefficients.sum (cs : List TailCoefficients) : TailCoefficients :=
  ⟨(cs.map (·.aConst)).sum, (cs.map (·.aLin)).sum, (cs.map (·.bConst)).sum,
    (cs.map (·.bLin)).sum, (cs.map (·.bQuad)).sum⟩

theorem TailCoefficients.eval_sum (cs : List TailCoefficients) (k t : ℝ) :
    (cs.map fun c => c.eval k t).sum = (TailCoefficients.sum cs).eval k t := by
  induction cs with
  | nil => simp [TailCoefficients.eval, TailCoefficients.sum]
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [TailCoefficients.eval, TailCoefficients.sum, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- Convert affine phase terms in the numerator to the form used by the tail integral. -/
theorem TailCoefficients.eval_phase_numerator (a₀ a₁ b₀ d₀ b₁ d₁ b₂ : ℚ)
    {k t : ℝ} (hu : k + t ≠ 0) :
    (a₀ : ℝ) + a₁ * k +
      (((b₀ : ℝ) + d₀ * t) + (b₁ + d₁ * t) * k + b₂ * k ^ 2) / (k + t) =
      (TailCoefficients.mk (a₀ + d₀) (a₁ + d₁) b₀ (b₁ - d₀) (b₂ - d₁)).eval k t := by
  unfold TailCoefficients.eval
  push_cast
  field_simp
  <;> ring

/-- Fixed coefficients obtained by substituting the floor (a k+b) in the
divided normaliser row formula. -/
def normTailBasisCoefficients (w A a b : ℚ) : TailCoefficients :=
  ⟨w * b * A, w * a * A, -(w * b * (b + 1) / 2),
    -(w * a * (2 * b + 1) / 2), -(w * a ^ 2 / 2)⟩

/-- Substitution of a floor that is affine in the integer part of the reciprocal. -/
def normTailCoefficients (H : ℚ) (np : NormPoint) (a b : ℚ) : TailCoefficients :=
  match np.kind with
  | .fact => ⟨np.c * b, np.c * a, 0, 0, 0⟩
  | .basis => normTailBasisCoefficients (np.c / np.N) (normDensityPos H np) a b
  | .basisEndpoint => normTailBasisCoefficients (np.c / 2) (normDensityPos H np) a b

theorem normDensityForm_reciprocal_eval (H : ℚ) (np : NormPoint)
    (a b : ℚ) {m : ℤ} {k t : ℝ} (hm : (m : ℝ) = (a : ℝ) * k + b) :
    (normDensityForm H np m).evalR (1 / (k + t)) =
      (normTailCoefficients H np a b).eval k t := by
  cases hk : np.kind <;>
    simp only [normDensityForm, normTailCoefficients, hk, Form.evalR, normTailBasisCoefficients,
      TailCoefficients.eval] <;>
    push_cast <;> rw [hm] <;> ring

/-- Summing the row coefficients gives the exact normaliser formula on a phase.
The input floor identities are the ones from that phase's structural partition. -/
theorem normDensityReal_reciprocal_eval (P : PointForm) (a b : NormPoint → ℚ)
    {k t : ℝ}
    (hm : ∀ np ∈ P.norm, (⌊(normDensityPos P.H np : ℝ) / (1 / (k + t))⌋ : ℝ) =
      (a np : ℝ) * k + b np) :
    normDensityReal P (1 / (k + t)) =
      (TailCoefficients.sum (P.norm.map fun np => normTailCoefficients P.H np (a np) (b np))).eval k t := by
  rw [← TailCoefficients.eval_sum, List.map_map]
  unfold normDensityReal
  congr 1
  refine List.map_congr_left fun np hnp => ?_
  exact normDensityForm_reciprocal_eval P.H np (a np) (b np) (hm np hnp)

/-- The exact normaliser coefficients on any common structural phase partition. -/
theorem normDensityReciprocal_coefficients (P : PointForm) {period J : ℕ}
    (hperiod : 0 < period)
    (hT : ∀ T ∈ (normCarrier P).thresholdSet, ∃ z : ℤ, T * (period : ℚ) = z)
    (g : ℕ → ℚ) (hg₀ : g 0 = 0) (hg₁ : g J = 1) (hg : ∀ j < J, g j < g (j + 1))
    (hcover : ∀ t ∈ reciprocalPhaseBreaks (normCarrier P) period, ∃ j ≤ J, g j = t) :
    ∃ C : ℕ → ℕ → TailCoefficients, ∀ k : ℕ, period ≤ k → ∀ j < J,
      ∀ t ∈ Ioo (g j : ℝ) (g (j + 1) : ℝ),
        normDensityReal P (1 / ((k : ℝ) + t)) = (C (k % period) j).eval k t := by
  classical
  let G := normCarrier P
  have hgNonneg : ∀ j ≤ J, 0 ≤ g j := by
    intro j
    induction j with
    | zero => intro _; rw [hg₀]
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (hg j (by omega)).le
  have hcol (r j : ℕ) (np : NormPoint) :
      ∃ B : ℚ, j < J → np ∈ P.norm → ∀ k : ℕ, period ≤ k → k % period = r →
        ∀ t ∈ Ioo (g j : ℝ) (g (j + 1) : ℝ),
        (⌊(normDensityPos P.H np : ℝ) / (1 / ((k : ℝ) + t))⌋ : ℝ) =
          (normDensityPos P.H np : ℝ) * k + (B : ℝ) := by
    by_cases h : j < J ∧ np ∈ P.norm
    · obtain ⟨hj, hnp⟩ := h
      let T : G.thresholdSet := ⟨normDensityPos P.H np, normCarrier_mem P hnp⟩
      have hfree := reciprocal_interval_break_free G hperiod hT hg₀ hg₁ hg hcover
        (k := period + r) (by omega) hj
      obtain ⟨b, hb⟩ := reciprocal_floor_affine_on_phase G hperiod T (hT T.1 T.2)
        (hgNonneg j hj.le) (hg j hj) hfree
      exact ⟨b, fun _ _ k hk hr t ht => hb k hk hr t ht⟩
    · exact ⟨0, fun hj hn => (h ⟨hj, hn⟩).elim⟩
  choose b hb using hcol
  refine ⟨fun r j => TailCoefficients.sum
    (P.norm.map fun np => normTailCoefficients P.H np (normDensityPos P.H np) (b r j np)), ?_⟩
  intro k hk j hj t ht
  exact normDensityReal_reciprocal_eval P (normDensityPos P.H)
    (b (k % period) j) (fun np hnp => hb (k % period) j np hj hnp k hk rfl t ht)

end CatalanCore.Uniform.Content.Generic.UR
