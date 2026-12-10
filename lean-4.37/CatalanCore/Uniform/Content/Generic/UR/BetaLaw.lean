module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLawGain
public import CatalanCore.Uniform.Content.Generic.UR.BetaLawPole
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDilation
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildRead
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPole
public import CatalanCore.Uniform.Content.Generic.Covers
public import CatalanCore.Uniform.Content.Machine.ContentLaw

/-! # The Beta-Cauchy content law

`betaLaw : ContentLaw BetaScheme BetaScheme.Covers`, purely arithmetic: the valuation is the
Gauss valuation of the compiled determinant, and the paper law is the lower bound
`betaPureBound`:

* `0` above the pole (`H < p`);
* `-(pole loss)` for the odd primes of the bulk range (`5 ≤ p`, `H ≤ p² - p`, `2g < n`);
* `max (-(pole loss)) (-2n + gain)` in the gain window `p ≤ n · gainCut`, where the gain is
  the maximum over the explicit atom family of `BetaLawGain` at a type `T = (π, σ)`.

Nothing in the import closure is a frozen module, and no list is read from HOL.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric GaussField Filter

noncomputable section

/-- The paper law's lower bound at `(S, n, p)`, at the type `T = (π, σ)` of the residues. -/
def betaPureBound (S : BetaScheme) (n p : ℕ) (T : BetaOrders (betaParametersAt S n) p) : ℤ :=
  if (betaParametersAt S n).H 1 < p then 0
  else if (p : ℚ) ≤ (n : ℚ) * betaGainCut S then
    max (-(betaFinitePoleLoss (betaParametersAt S n) p : ℤ))
      (-2 * ((betaParametersAt S n).n 1 : ℤ) + (T.gain : ℤ))
  else -(betaFinitePoleLoss (betaParametersAt S n) p : ℤ)

/-- The valuation of the compiled determinant at size `n` (the formal pencil at `p`). -/
def betaLawValuation (S : BetaScheme) (n p : ℕ) : WithTop ℤ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    (betaCompiledAt (p := p) S.compile n).elim ⊤ fun M => gaussVal p Unit M.det
  else ⊤

/-- The paper law's bulk range: primality, the design guards, and the odd primes with
`5 ≤ p` and `H ≤ p² - p`. -/
def betaLawBulk (S : BetaScheme) (n p : ℕ) : Prop :=
  p.Prime ∧ S.Covers ∧ betaMatched S ∧ S.ScaleOK n ∧ p ≠ 2 ∧ 5 ≤ p ∧
    (betaParametersAt S n).H 1 ≤ p ^ 2 - p ∧ 2 * S.g < S.n

theorem betaLaw_scale_tendsto (S : BetaScheme) :
    Tendsto (fun k : ℕ => betaDilationStride S * (k + 1)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  have h := Nat.le_mul_of_pos_left (k + 1) (betaDilationStride_pos S)
  exact (Nat.le_succ k).trans h

/-- The scales are on the physical dilation progression. -/
theorem betaLaw_scale_ok (S : BetaScheme) (k : ℕ) : S.ScaleOK (betaDilationStride S * (k + 1)) :=
  (betaScaleOK_iff S _).mpr (betaIntegralDilation_mul S (k + 1))

/-- CB01. The Beta-Cauchy content law. -/
def betaLaw : ContentLaw BetaScheme BetaScheme.Covers where
  compile := BetaScheme.compile
  scale := fun S k => betaDilationStride S * (k + 1)
  scale_tendsto := fun S _ => betaLaw_scale_tendsto S
  valuation := betaLawValuation
  bulk := betaLawBulk

/-- On the bulk range the compiled determinant is the formal pencil at `p`. -/
theorem betaLawValuation_eq (S : BetaScheme) {n p : ℕ} [Fact p.Prime] (hb : betaLawBulk S n p) :
    betaLawValuation S n p = gaussVal p Unit (betaRawGaussMatrix p S n).det := by
  obtain ⟨hpp, hcov, hM, hn, -⟩ := hb
  unfold betaLawValuation
  rw [dif_pos hpp]
  simp [betaCompiledAt_compile p S n hcov hM hn, BetaCompiledPencil.det]

/-- **The pure law.** On the bulk range, at every type `T = (π, σ)`, the paper lower bound is
below the valuation of the compiled determinant. -/
theorem betaPureBound_le_valuation (S : BetaScheme) {n p : ℕ} (hb : betaLawBulk S n p)
    (T : BetaOrders (betaParametersAt S n) p) :
    (betaPureBound S n p T : WithTop ℤ) ≤ betaLawValuation S n p := by
  have hpp : p.Prime := hb.1
  haveI : Fact p.Prime := ⟨hpp⟩
  rw [betaLawValuation_eq S hb]
  obtain ⟨-, hcov, hM, hn, hp₂, hp5, hHp, hg⟩ := hb
  let P := betaParametersAt S n
  change P.H 1 ≤ p ^ 2 - p at hHp
  have hI := (betaScaleOK_iff S n).mp hn
  unfold betaPureBound
  by_cases hout : P.H 1 < p
  · rw [if_pos hout]
    have h := betaLawGaussOdd_log_valuation S n hp₂
    have hz : Nat.log p (P.H 1) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hout)
    change (((P.n 1 : ℤ)*(-6*(Nat.log p (P.H 1) : ℤ)) : ℤ) : WithTop ℤ) ≤ _ at h
    simpa [hz] using h
  · rw [if_neg hout]
    have hH : P.H 1 < p^2 := by omega
    have hpH : p ≤ P.H 1 := le_of_not_gt hout
    have hn' : 0 < n := by
      by_contra! hz
      have he : n=0 := by omega
      have hzero : P.H 1 = 0 := by
        simp [P,he,betaParametersAt,Parameters.H,Parameters.C,Parameters.L,
          Parameters.n,Parameters.b,Parameters.q,Parameters.g,Parameters.h]
      exact hpp.ne_zero (Nat.eq_zero_of_le_zero (hzero ▸ hpH))
    have hdeg := betaParametersAt_degreeGuard S n hcov hI hn' hg
    have hval := betaLawRawGaussMatrix_finitePole S n hp₂ hH hpH hdeg
    by_cases hcut : (p : ℚ) ≤ (n : ℚ)*betaGainCut S
    · rw [if_pos hcut,WithTop.coe_max]
      apply max_le hval
      have hpN : p ≤ P.n 1 := by
        have h' := hcut.trans (mul_le_mul_of_nonneg_left
          (show betaGainCut S ≤ S.n from min_le_right _ _) (Nat.cast_nonneg n))
        have hp' : (P.n 1 : ℚ) = S.n*n := by
          simpa [P,Parameters.n] using (betaParametersAt_exact S n hcov hI).1
        rw [mul_comm (n : ℚ),← hp'] at h'
        exact_mod_cast h'
      exact betaLawGaussGain S n hp₂ hH hdeg hpN T
    · rw [if_neg hcut]
      exact hval

end

end CatalanCore.Uniform.Content.Generic.UR
