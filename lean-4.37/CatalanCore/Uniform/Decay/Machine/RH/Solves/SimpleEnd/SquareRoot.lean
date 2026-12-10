module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Analytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set

theorem analytic_sq_germ {e : ℝ} (hm : e ≠ -1) (hp : e ≠ 1) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q (e : ℂ) ∧ q e = Beta.sq e ∧ q e ≠ 0 ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 ≤ z.im → q z = Beta.sq z := by
  have hF0 : (e : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (e : ℂ) ^ 2 - 1 = ((e : ℂ) - 1) * ((e : ℂ) + 1) by ring]
    apply mul_ne_zero
    · apply sub_ne_zero.mpr
      exact_mod_cast hp
    · intro h
      have he : (e : ℂ) = -1 := by linear_combination h
      exact hm (by exact_mod_cast he)
  have hsq0 : Beta.sq (e : ℂ) ≠ 0 := by
    intro h
    have hh := Solves.sq_sq (e : ℂ)
    rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
    exact hF0 hh.symm
  obtain ⟨q, hq, hqe, hqp⟩ := analytic_root_germ
    (F := fun z : ℂ => z ^ 2 - 1) (n := 2) (by fun_prop) (by norm_num)
    hF0 (Solves.sq_sq (e : ℂ))
  have hq0 : q e ≠ 0 := by rw [hqe]; exact hsq0
  have hge : ContinuousWithinAt Beta.sq {z : ℂ | 0 ≤ z.im} (e : ℂ) :=
    Solves.continuousOn_sq_upper (e : ℂ) (by simp)
  have heq : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (e : ℂ), Beta.sq z = q z := by
    apply square_roots_agree_near hge hq.continuousAt.continuousWithinAt hqe.symm hq0
    filter_upwards [hqp.filter_mono nhdsWithin_le_nhds] with z hz
    rw [hz, Solves.sq_sq]
  refine ⟨q, hq, hqe, hq0, ?_⟩
  have hh := eventually_nhdsWithin_iff.mp heq
  filter_upwards [hh] with z hz
  intro hzim
  exact (hz hzim).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
