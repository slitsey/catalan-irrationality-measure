module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.JumpNeighborhood

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix Metric
open scoped Matrix.Norms.Operator

theorem raw_jump_analytic_at (p : Beta.Tuple) (t k : ℂ) (e : ℝ) {z : ℂ}
    (h0 : z ≠ 0) (h1 : z ≠ 1)
    (hS : e < -1 ∨ 1 ≤ e → AnalyticAt ℂ Beta.sq z ∧ Beta.sq z ≠ 0) :
    AnalyticAt ℂ (Beta.jump p t k e) z := by
  change AnalyticAt ℂ (fun w => Beta.jump p t k e w) z
  have hz : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have hw : AnalyticAt ℂ (fun w : ℂ => w ^ p.b*(1-w)^p.q) z :=
    (hz.zpow h0).mul ((analyticAt_const.sub hz).zpow (sub_ne_zero.mpr (Ne.symm h1)))
  by_cases hl : e < -1
  · have hs := hS (Or.inl hl)
    have hd : AnalyticAt ℂ (fun w : ℂ => 2*Real.pi*I*((1-1/w)^p.h*w^(-p.C)/Beta.sq w)) z :=
      analyticAt_const.mul
        ((((analyticAt_const.sub (analyticAt_const.div hz h0)).zpow
          (Weights.one_sub_inv_ne_zero h0 h1)).mul (hz.zpow h0)).div hs.1 hs.2)
    have h₂ : AnalyticAt ℂ Beta.z₂ z := by
      change AnalyticAt ℂ (fun w => w+Beta.sq w) z
      simpa only [Pi.add_def] using hz.add hs.1
    have h₁ : AnalyticAt ℂ Beta.z₁ z := by
      change AnalyticAt ℂ (fun w => w-Beta.sq w) z
      simpa only [Pi.sub_def] using hz.sub hs.1
    simp only [Beta.jump,if_pos hl]
    exact rowShears_analytic
      ((hd.mul analyticAt_const).mul (h₂.zpow (Beta.z₂_ne_zero _) (n := -p.g)))
      ((hd.mul analyticAt_const).mul (h₁.zpow (Beta.z₁_ne_zero _) (n := -p.g)))
  by_cases he0 : e < 0
  · simp only [Beta.jump,if_neg hl,if_pos he0]
    exact freeColumn_analytic analyticAt_const
  by_cases he1 : e < 1
  · simp only [Beta.jump,if_neg hl,if_neg he0,if_pos he1]
    exact freeColumn_analytic hw
  · have hs := hS (Or.inr (le_of_not_gt he1))
    have hd : AnalyticAt ℂ (fun w : ℂ => 2*Real.pi*I*((1-1/w)^p.h*w^(-p.C)/Beta.sq w)) z :=
      analyticAt_const.mul
        ((((analyticAt_const.sub (analyticAt_const.div hz h0)).zpow
          (Weights.one_sub_inv_ne_zero h0 h1)).mul (hz.zpow h0)).div hs.1 hs.2)
    have h₂ : AnalyticAt ℂ Beta.z₂ z := by
      change AnalyticAt ℂ (fun w => w+Beta.sq w) z
      simpa only [Pi.add_def] using hz.add hs.1
    have h₁ : AnalyticAt ℂ Beta.z₁ z := by
      change AnalyticAt ℂ (fun w => w-Beta.sq w) z
      simpa only [Pi.sub_def] using hz.sub hs.1
    simp only [Beta.jump,if_neg hl,if_neg he0,if_neg he1]
    exact rowShears_analytic
      ((hd.mul analyticAt_const).mul (h₂.zpow (Beta.z₂_ne_zero _) (n := -p.g)))
      ((hd.mul analyticAt_const).mul (h₁.zpow (Beta.z₁_ne_zero _) (n := -p.g)))

theorem common_raw_jump_disc {e : ℝ} (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ∃ r > (0 : ℝ),
      ((-1 : ℂ) ∉ ball (e : ℂ) r ∧ (0 : ℂ) ∉ ball (e : ℂ) r ∧ (1 : ℂ) ∉ ball (e : ℂ) r) ∧
      ∀ p : Beta.Tuple, ∀ t k : ℂ, AnalyticOnNhd ℂ (Beta.jump p t k e) (ball (e : ℂ) r) ∧
        ∀ x : ℝ, (x : ℂ) ∈ ball (e : ℂ) r → ∀ w : ℂ, Beta.jump p t k x w = Beta.jump p t k e w := by
  have hm : (e : ℂ) ≠ -1 := by exact_mod_cast hem
  have h0 : (e : ℂ) ≠ 0 := by exact_mod_cast he0
  have h1 : (e : ℂ) ≠ 1 := by exact_mod_cast he1
  have hSq : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), e < -1 ∨ 1 ≤ e →
      AnalyticAt ℂ Beta.sq z ∧ Beta.sq z ≠ 0 := by
    by_cases hext : e < -1 ∨ 1 ≤ e
    · have hext' : e < -1 ∨ 1 < e := hext.imp id (fun h => lt_of_le_of_ne h (Ne.symm he1))
      have ha := Weights.sq_analyticAt_real e hext'
      filter_upwards [ha.eventually_analyticAt,
        ha.continuousAt.eventually (isOpen_ne.mem_nhds (Weights.sq_ne_zero h1 hm))] with z hz hn _
      exact ⟨hz,hn⟩
    · exact Eventually.of_forall (fun _ h => False.elim (hext h))
  have hN : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1 ∧
      (e < -1 ∨ 1 ≤ e → AnalyticAt ℂ Beta.sq z ∧ Beta.sq z ≠ 0) ∧
      (z.re < -1 ↔ e < -1) ∧ (z.re < 0 ↔ e < 0) ∧ (z.re < 1 ↔ e < 1) := by
    have ht := Complex.continuous_re.tendsto (e : ℂ)
    filter_upwards [isOpen_ne.mem_nhds hm,isOpen_ne.mem_nhds h0,isOpen_ne.mem_nhds h1,hSq,
      ht.eventually (eventual_side hem),ht.eventually (eventual_side he0),
      ht.eventually (eventual_side he1)] with z hzM hz0 hz1 hzS hzLm hzL0 hzL1
    exact ⟨hzM,hz0,hz1,hzS,hzLm,hzL0,hzL1⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨r,hr,⟨fun h => (hs h).1 rfl,fun h => (hs h).2.1 rfl,fun h => (hs h).2.2.1 rfl⟩,?_⟩
  intro p t k
  constructor
  · intro z hz
    exact raw_jump_analytic_at p t k e (hs hz).2.1 (hs hz).2.2.1 (hs hz).2.2.2.1
  · intro x hx w
    have hh := hs hx
    have hm : x < -1 ↔ e < -1 := by simpa only [Complex.ofReal_re] using hh.2.2.2.2.1
    have h0 : x < 0 ↔ e < 0 := by simpa only [Complex.ofReal_re] using hh.2.2.2.2.2.1
    have h1 : x < 1 ↔ e < 1 := by simpa only [Complex.ofReal_re] using hh.2.2.2.2.2.2
    simp only [Beta.jump,hm,h0,h1]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

