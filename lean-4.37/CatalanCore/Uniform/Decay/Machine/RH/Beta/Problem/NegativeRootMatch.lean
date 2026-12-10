module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootMatch
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.NegativeBranch

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology

theorem negativeSq_ofReal {x : ℝ} (hx : x < -1) :
    negativeSq (x : ℂ) = -(realRoot (-x) : ℂ) := by
  have h₁ : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  have h₂ : (-1 : ℂ) - (x : ℂ) = ((-1 - x : ℝ) : ℂ) := by push_cast; rfl
  have ha : 0 ≤ 1 - x := by linarith
  have hb : 0 ≤ -1 - x := by linarith
  unfold negativeSq
  rw [h₁, h₂, sqrt_ofReal_nonneg ha, sqrt_ofReal_nonneg hb, neg_mul,
    ← Complex.ofReal_mul, ← Real.sqrt_mul ha,
    show (1 - x) * (-1 - x) = (-x) ^ 2 - 1 by ring]
  rfl

theorem complexRoot_neg_eq_near {x : ℝ} (hx : x < -1) :
    (fun z : ℂ => complexRoot (-z)) =ᶠ[𝓝 (x : ℂ)] (fun z => -negativeSq z) := by
  have hx' : 1 < -x := by linarith
  have hf : AnalyticAt ℂ (fun z : ℂ => complexRoot (-z)) (x : ℂ) := by
    have hh := analyticAt_complexRoot hx'
    rw [Complex.ofReal_neg] at hh
    exact hh.comp (f := fun z : ℂ => -z) analyticAt_id.neg
  have hg : AnalyticAt ℂ (fun z : ℂ => -negativeSq z) (x : ℂ) := (analyticAt_negativeSq hx).neg
  have he : complexRoot (-(x : ℂ)) = -negativeSq (x : ℂ) := by
    rw [← Complex.ofReal_neg, complexRoot_ofReal hx', negativeSq_ofReal hx, neg_neg]
  have hne : -negativeSq (x : ℂ) ≠ 0 := by
    rw [negativeSq_ofReal hx, neg_neg]
    exact_mod_cast (realRoot_pos hx').ne'
  have hn : complexRoot (-(x : ℂ)) + -negativeSq (x : ℂ) ≠ 0 := by
    rw [he, ← two_mul]
    exact mul_ne_zero (by norm_num) hne
  filter_upwards [(hf.continuousAt.add hg.continuousAt).eventually_ne hn] with z hz
  have hp : (complexRoot (-z) - -negativeSq z) * (complexRoot (-z) + -negativeSq z) = 0 := by
    have h₁ := complexRoot_squared (-z)
    have h₂ := negativeSq_squared z
    linear_combination h₁ - h₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hz)

#print axioms complexRoot_neg_eq_near

end CatalanCore.Uniform.Decay.Machine.RH.Beta
