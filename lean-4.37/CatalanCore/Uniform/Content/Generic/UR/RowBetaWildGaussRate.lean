module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildGaussExpansion
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildLimit
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDilation

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric CatalanMeasure.GenD.TwoAdic
  GaussField OAI.InternalCatalan
open Filter Matrix
open scoped Topology

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def betaWildErrorConstant (S : BetaScheme) : ℝ :=
  8 * betaWildConstant * (S.Hdeg : ℝ)^2

def betaGaussWildPrice (S : BetaScheme) (N : ℕ) : ℝ :=
  -(betaRawWildCost S : ℝ)*(N : ℝ)^2 -
    (S.n : ℝ)*(N : ℝ)*(3/2 + Real.logb 2 (betaWildErrorConstant S*(N : ℝ)^2))

/-- The integer lower sequence behind the raw prime-2 rate.
The quadratic coefficient is the raw C6′ term in
`g_rational_row.py:chebyshev_wild_cost`. -/
def betaGaussWildLower (S : BetaScheme) (N : ℕ) : ℤ := ⌊betaGaussWildPrice S N⌋

/-- The selector bound on the formal pencil gives an actual finite
lower sequence at every supported integral dilation. -/
theorem betaGaussWildLower_sound (S : BetaScheme) (N : ℕ) (hS : S.Covers) (hg : 2*S.g < S.n)
    (hN : betaIntegralDilation S N) :
    (betaGaussWildLower S N : WithTop ℤ) ≤ gaussVal 2 Unit (betaRawGaussMatrix 2 S N).det := by
  let P := betaParametersAt S N
  let x := (betaRawGaussMatrix 2 S N).det
  by_cases hZ : N=0
  · subst N
    have hn : (betaParametersAt S 0).n 1 = 0 := by simp [betaParametersAt,Parameters.n]
    letI : IsEmpty (Fin ((betaParametersAt S 0).n 1)) := by rw [hn]; infer_instance
    rw [Matrix.det_isEmpty,AddValuation.map_one]
    norm_num [betaGaussWildLower,betaGaussWildPrice]
  have hN' := Nat.pos_of_ne_zero hZ
  have hdegree := betaParametersAt_degreeGuard S N hS hN hN' hg
  have hHp : 0 < P.H 1 := by
    change 2*P.g 1 < P.n 1 at hdegree
    unfold Parameters.H Parameters.C Parameters.L
    omega
  have hH : 0 < (P.H 1 : ℝ) := by exact_mod_cast hHp
  change (betaGaussWildLower S N : WithTop ℤ) ≤ gaussVal 2 Unit x
  by_cases hx : x=0
  · rw [hx,AddValuation.map_zero]
    exact le_top
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (gaussVal_ne_top _ _ hx)
  have hnq : (P.n 1 : ℚ) = S.n*N := by
    simpa [P,Parameters.n] using (betaParametersAt_exact S N hS hN).1
  have hn : (P.n 1 : ℝ) = (S.n : ℝ)*N := by exact_mod_cast hnq
  have hHr : (P.H 1 : ℝ) = (S.Hdeg : ℝ)*N := by exact_mod_cast betaParametersAt_H S N hS hN
  let C := 8 * betaWildConstant * (P.H 1 : ℝ)^2
  let E := A2 (P.n 1) (P.H 1) (P.b 1) + (3/2)*(P.n 1 : ℝ)
  have hC : 0 < C := by
    dsimp [C]
    have := betaWildConstant_pos
    positivity
  have hnorm := betaWildGaussMatrix_norm S N hdegree
  change gaussNormFn 2 Unit x ≤ C^P.n 1 * (2 : ℝ)^E at hnorm
  rw [gaussNormFn_of_val _ _ hv.symm] at hnorm
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hnorm
  rw [← Real.rpow_intCast,Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
    Real.logb_mul (pow_ne_zero _ hC.ne') (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_pow,Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hl
  have hcE : C = betaWildErrorConstant S*(N : ℝ)^2 := by
    unfold C betaWildErrorConstant
    rw [hHr]
    ring
  unfold E at hl
  rw [betaRawWildCost_at S N hS hN,hn,hcE] at hl
  rw [← hv,WithTop.coe_le_coe]
  have hf := Int.floor_le (betaGaussWildPrice S N)
  change ((betaGaussWildLower S N : ℤ) : ℝ) ≤ betaGaussWildPrice S N at hf
  have he : betaGaussWildPrice S N ≤ (v : ℝ) := by
    unfold betaGaussWildPrice
    push_cast at hl
    nlinarith only [hl]
  exact_mod_cast hf.trans he

theorem betaGaussWildLower_limit (S : BetaScheme) (hS : S.Covers) (hg : 2*S.g < S.n) :
    Tendsto (fun N : ℕ => (betaGaussWildLower S N : ℝ)/(N : ℝ)^2)
      atTop (𝓝 (-(betaRawWildCost S : ℝ))) := by
  have hHq : 0 < S.Hdeg := by
    unfold BetaScheme.Hdeg BetaScheme.C BetaScheme.L
    linarith [hS.2.1,hS.2.2.1,hS.2.2.2.1,hS.2.2.2.2.1]
  have hH : 0 < (S.Hdeg : ℝ) := by exact_mod_cast hHq
  have hC : 0 < betaWildErrorConstant S := by
    unfold betaWildErrorConstant
    have := betaWildConstant_pos
    positivity
  have hp : Tendsto (fun N : ℕ => betaGaussWildPrice S N/(N : ℝ)^2)
      atTop (𝓝 (-(betaRawWildCost S : ℝ))) := by
    have hc : Tendsto (fun _ : ℕ => -(betaRawWildCost S : ℝ)) atTop (𝓝 (-(betaRawWildCost S : ℝ))) :=
      tendsto_const_nhds
    have ht := hc.sub ((betaWildLog_linear _ hC).const_mul (S.n : ℝ))
    simp only [mul_zero,sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    unfold betaGaussWildPrice
    field_simp
    <;> ring
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => 1/(N : ℝ)^2) atTop (𝓝 0) := by
    simpa [one_div,inv_pow] using hi.pow 2
  have he : Tendsto (fun N : ℕ =>
      (betaGaussWildPrice S N-(betaGaussWildLower S N : ℝ))/(N : ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ h2
    · exact Eventually.of_forall fun N =>
        div_nonneg (sub_nonneg.mpr (Int.floor_le _)) (sq_nonneg _)
    · apply Eventually.of_forall
      intro N
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hf := Int.lt_floor_add_one (betaGaussWildPrice S N)
      change betaGaussWildPrice S N < (betaGaussWildLower S N : ℝ)+1 at hf
      linarith
  have ht := hp.sub he
  simp only [sub_zero] at ht
  apply ht.congr
  intro N
  rw [← sub_div]
  ring

/-- The lower-sequence form, indexed on the exact physical
dilation progression of the rational shape. -/
theorem betaGaussWildRate (S : BetaScheme) (hS : S.Covers) (hg : 2*S.g < S.n) :
    let scale := fun m => betaDilationStride S*m
    ∃ c : ℕ → ℤ,
      (∀ m, (c m : WithTop ℤ) ≤ gaussVal 2 Unit (betaRawGaussMatrix 2 S (scale m)).det) ∧
      Tendsto (fun m => (c m : ℝ)/(scale m : ℝ)^2) atTop (𝓝 (-(betaRawWildCost S : ℝ))) := by
  let scale := fun m => betaDilationStride S*m
  have hs : Tendsto scale atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b] with m hm
    have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (betaDilationStride_pos S))
    exact hm.trans (by simpa [scale] using h)
  refine ⟨fun m => betaGaussWildLower S (scale m),fun m => ?_,?_⟩
  · exact betaGaussWildLower_sound S (scale m) hS hg (betaIntegralDilation_mul S m)
  · exact (betaGaussWildLower_limit S hS hg).comp hs

end

end CatalanCore.Uniform.Content.Generic.UR
