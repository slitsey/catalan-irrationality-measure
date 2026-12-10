module

public import CatalanCore.Uniform.Content.Generic.UR.RowCTTentIntegral
public import CatalanCore.Uniform.Content.Generic.Eval.PsiTaylor
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationTail
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationPrimes
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! The exact digamma lower endpoint in the audited Cauchy-frame (B28). -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Set Finset MeasureTheory
open CatalanCore.Uniform.Content.Generic.Eval (psiR psiR_hasSum)

noncomputable section

/-- The bracket in the lower endpoint of (B28). -/
def lownerLambdaTailDigamma (K : ℕ) : ℝ :=
  psiR ((K : ℝ)+1/2) - (psiR (K : ℝ)+psiR ((K : ℝ)+1))/2

private theorem lownerLambdaTail_integrable (K : ℕ) (hK : 0 < K) :
    IntegrableOn (fun s => rowCtTent s * s^(-3 : ℤ)) (Ioi (K : ℝ)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h := (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hK').const_mul (1/2 : ℝ)
  have hm : Measurable (fun s : ℝ => s^(-3 : ℤ)) := by fun_prop
  refine h.mono' (rowCtTent_continuous.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' := hK'.trans hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rowCtTent_nonneg s) (zpow_nonneg hs'.le _)),
    ← Real.rpow_intCast, show ((-3 : ℤ) : ℝ) = (-3 : ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_right (rowCtTent_le_half s) (Real.rpow_nonneg hs'.le _)

private theorem lownerLambdaTail_digamma_series (K : ℕ) (hK : 0 < K) :
    HasSum (fun j : ℕ => 1/(2*((K : ℝ)+j))+1/(2*((K : ℝ)+j)+2)-2/(2*((K : ℝ)+j)+1))
      (lownerLambdaTailDigamma K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hhalf := psiR_hasSum (x := (K : ℝ)+1/2) (by positivity)
  have hleft := (hhalf.sub (psiR_hasSum hK')).mul_left (1/2 : ℝ)
  have hright := (hhalf.sub (psiR_hasSum (x := (K : ℝ)+1) (by positivity))).mul_left (1/2 : ℝ)
  convert hleft.add hright using 1
  · funext j
    have hbase : (0 : ℝ) < (K : ℝ)+j := by positivity
    field_simp <;> ring
  · unfold lownerLambdaTailDigamma
    ring

/-- The reciprocal tent integral is exactly the digamma bracket in (B28). -/
theorem lownerLambda_tail_reciprocal (K : ℕ) (hK : 0 < K) :
    (∫ s in Ioi (K : ℝ), rowCtTent s * s^(-3 : ℤ)) = lownerLambdaTailDigamma K := by
  let E (j : ℕ) := Ioc (((K+j : ℕ) : ℝ)) (((K+j : ℕ) : ℝ)+1)
  let F (s : ℝ) := rowCtTent s * s^(-3 : ℤ)
  have he : ⋃ j, E j = Ioi (K : ℝ) := iUnion_Ioc_nat K
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hi hj
    change ((K+i : ℕ) : ℝ) < u ∧ u ≤ ((K+i : ℕ) : ℝ)+1 at hi
    change ((K+j : ℕ) : ℝ) < u ∧ u ≤ ((K+j : ℕ) : ℝ)+1 at hj
    rcases lt_or_gt_of_ne hij with hij | hij
    · have hle : ((K+i : ℕ) : ℝ)+1 ≤ ((K+j : ℕ) : ℝ) := by
        exact_mod_cast (show K+i+1 ≤ K+j by omega)
      exact (hle.trans_lt hj.1).not_ge hi.2
    · have hle : ((K+j : ℕ) : ℝ)+1 ≤ ((K+i : ℕ) : ℝ) := by
        exact_mod_cast (show K+j+1 ≤ K+i by omega)
      exact (hle.trans_lt hi.1).not_ge hj.2
  have H := hasSum_integral_iUnion (μ := volume) (f := F) (fun j => measurableSet_Ioc (a :=
    (((K+j : ℕ) : ℝ))) (b := (((K+j : ℕ) : ℝ)+1))) hdis
    (by rw [he]; exact lownerLambdaTail_integrable K hK)
  rw [he] at H
  apply H.unique
  convert lownerLambdaTail_digamma_series K hK using 1
  funext j
  have hj : 0 < K+j := by omega
  have e := rowCtTent_periodIntegral hj
  rw [intervalIntegral.integral_of_le (by linarith)] at e
  change (∫ s in E j, rowCtTent s * s^(-3 : ℤ)) = _
  simpa only [E,Nat.cast_add] using e

private theorem lownerLambda_tail_unit (K : ℕ) (hK : 0 < K) :
    (∫ x in (0 : ℝ)..1/(K : ℝ), x*rowCtTent (1/x)) = lownerLambdaTailDigamma K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hchange := integral_Ioi_comp_inv hK' (fun x : ℝ => x*rowCtTent (1/x))
  rw [intervalIntegral.integral_of_le (by positivity),integral_Ioc_eq_integral_Ioo,← hchange,
    ← lownerLambda_tail_reciprocal K hK]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have h₀ : s ≠ 0 := (hK'.trans hs).ne'
  simp only [one_div_div,div_one,zpow_neg,zpow_natCast]
  field_simp

/-- The tent contribution on (0,a/K) equals the closed correction in (B28). -/
theorem lownerLambda_tail_tent (a : ℝ) (K : ℕ) (ha : 0 < a) (hK : 0 < K) :
    (∫ x in (0 : ℝ)..a/(K : ℝ), x*rowCtTent (a/x)) =
      a^2*lownerLambdaTailDigamma K := by
  let G (x : ℝ) := x*rowCtTent (a/x)
  have hchange := intervalIntegral.smul_integral_comp_mul_left (f := G)
    (a := 0) (b := 1/(K : ℝ)) a
  simp only [smul_eq_mul,mul_zero,mul_one_div] at hchange
  change (∫ x in 0..a/(K : ℝ), G x) = _
  rw [← hchange]
  have hG (x : ℝ) : G (a*x) = a*(x*rowCtTent (1/x)) := by
    unfold G
    rw [div_mul_eq_div_div,div_self ha.ne',mul_assoc]
  simp_rw [hG]
  rw [intervalIntegral.integral_const_mul,lownerLambda_tail_unit K hK]
  ring

/-- The audited lower endpoint of (B28), including the constant base rung. -/
theorem lownerLambda_tail_lower (a : ℝ) (K d : ℕ) (ha : 0 < a) (hK : 0 < K) :
    (∫ x in (0 : ℝ)..a/(K : ℝ), -((d : ℝ)+1)+x*rowCtTent (a/x)) =
      -((d : ℝ)+1)*(a/(K : ℝ))+a^2*lownerLambdaTailDigamma K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hupper : 0 ≤ a/(K : ℝ) := (div_pos ha hK').le
  have hf : IntervalIntegrable (fun x : ℝ => x*rowCtTent (a/x)) volume 0 (a/(K : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hupper).mpr
    have hg : IntegrableOn (fun x : ℝ => x/2) (Ioc 0 (a/(K : ℝ))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hupper).mp
        ((continuous_id.div_const (2 : ℝ)).intervalIntegrable _ _)
    have hm : Measurable (fun x : ℝ => x*rowCtTent (a/x)) :=
      measurable_id.mul (rowCtTent_continuous.measurable.comp (measurable_const.div measurable_id))
    refine hg.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx₀ : 0 < x := (mem_Ioc.mp hx).1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx₀.le (rowCtTent_nonneg _))]
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      mul_le_mul_of_nonneg_left (rowCtTent_le_half (a/x)) hx₀.le
  rw [intervalIntegral.integral_add intervalIntegrable_const hf,intervalIntegral.integral_const,
    lownerLambda_tail_tent a K ha hK]
  simp only [sub_zero, smul_eq_mul]
  ring

end

end CatalanCore.Uniform.Content.Generic.UR
