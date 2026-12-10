module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.JumpAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.AnalyticFactors

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem raw_jump_unit (p : Beta.Tuple) (t k : ℂ) (x : ℝ) (z : ℂ) :
    IsUnit (Beta.jump p t k x z) := by
  unfold Beta.jump
  split_ifs
  · exact rowShears_unit _ _
  · exact freeColumn_unit 0
  · exact freeColumn_unit _
  · exact rowShears_unit _ _

theorem exterior_row_jump_analytic (p : Beta.Tuple) (w₁ w₂ : ℂ) {e : ℝ}
    (hext : e < -1 ∨ 1 < e) :
    AnalyticAt ℂ (fun z =>
      let d := 2 * Real.pi * I * ((1 - 1 / z) ^ p.h * z ^ (-p.C) / Beta.sq z)
      rowShears (d * w₂ * Beta.z₂ z ^ (-p.g)) (d * w₁ * Beta.z₁ z ^ (-p.g))) (e : ℂ) := by
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast (by rcases hext with h | h <;> linarith : e ≠ 0)
  have he1 : (e : ℂ) ≠ 1 := by exact_mod_cast (by rcases hext with h | h <;> linarith : e ≠ 1)
  have hem : (e : ℂ) ≠ -1 := by exact_mod_cast (by rcases hext with h | h <;> linarith : e ≠ -1)
  have hS := Weights.sq_analyticAt_real e hext
  have hh0 : AnalyticAt ℂ (fun z : ℂ => 1 - 1 / z) (e : ℂ) :=
    analyticAt_const.sub (analyticAt_const.div analyticAt_id he0)
  have hh := hh0.zpow
    (Weights.one_sub_inv_ne_zero he0 he1) (n := p.h)
  have hC := (analyticAt_id (𝕜 := ℂ) (z := (e : ℂ))).zpow he0 (n := -p.C)
  have hd : AnalyticAt ℂ (fun z => 2 * Real.pi * I *
      ((1 - 1 / z) ^ p.h * z ^ (-p.C) / Beta.sq z)) (e : ℂ) :=
    analyticAt_const.mul ((hh.mul hC).div hS (Weights.sq_ne_zero he1 hem))
  have h₂ : AnalyticAt ℂ Beta.z₂ (e : ℂ) := by
    change AnalyticAt ℂ (fun z : ℂ => z + Beta.sq z) (e : ℂ)
    simpa only [Beta.z₂, Pi.add_def, id_eq] using analyticAt_id.add hS
  have h₁ : AnalyticAt ℂ Beta.z₁ (e : ℂ) := by
    change AnalyticAt ℂ (fun z : ℂ => z - Beta.sq z) (e : ℂ)
    simpa only [Beta.z₁, Pi.sub_def, id_eq] using analyticAt_id.sub hS
  exact rowShears_analytic
    ((hd.mul analyticAt_const).mul (h₂.zpow (Beta.z₂_ne_zero _) (n := -p.g)))
    ((hd.mul analyticAt_const).mul (h₁.zpow (Beta.z₁_ne_zero _) (n := -p.g)))

theorem raw_jump_analytic (p : Beta.Tuple) (t k : ℂ) {e : ℝ}
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    AnalyticAt ℂ (Beta.jump p t k e) (e : ℂ) := by
  change AnalyticAt ℂ (fun z : ℂ => Beta.jump p t k e z) (e : ℂ)
  by_cases hleft : e < -1
  · simp only [Beta.jump, if_pos hleft]
    exact exterior_row_jump_analytic p (-1/2) (-1/2) (Or.inl hleft)
  by_cases hzero : e < 0
  · simp only [Beta.jump, if_neg hleft, if_pos hzero]
    exact freeColumn_analytic (x := (e : ℂ)) (w := fun _ => 0) analyticAt_const
  by_cases hone : e < 1
  · have he0C : (e : ℂ) ≠ 0 := by exact_mod_cast he0
    have he1C : (1 : ℂ) - e ≠ 0 := by
      apply sub_ne_zero.mpr
      exact Ne.symm (by exact_mod_cast he1)
    have hb := (analyticAt_id (𝕜 := ℂ) (z := (e : ℂ))).zpow he0C (n := p.b)
    have hq0 : AnalyticAt ℂ (fun z : ℂ => 1 - z) (e : ℂ) := analyticAt_const.sub analyticAt_id
    have hq := hq0.zpow he1C (n := p.q)
    simp only [Beta.jump, if_neg hleft, if_neg hzero, if_pos hone]
    exact freeColumn_analytic (hb.mul hq)
  · have hex : 1 < e := lt_of_le_of_ne (le_of_not_gt hone) (Ne.symm he1)
    simp only [Beta.jump, if_neg hleft, if_neg hzero, if_neg hone]
    exact exterior_row_jump_analytic p (-(t*k)/4) (-t/4) (Or.inr hex)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
