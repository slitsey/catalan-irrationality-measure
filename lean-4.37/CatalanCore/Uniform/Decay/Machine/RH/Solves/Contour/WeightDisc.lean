module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Neighborhood
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem weight_germs_neighborhood {P : Parameters} (C : Curve P) {I : Fin 9} {x : ℝ}
    (hx : x ∈ C.interval I) :
    ∃ U : Set ℂ, (x : ℂ) ∈ U ∧ IsOpen U ∧ U ∉ cobounded ℂ ∧
      ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity a z, z ∈ U →
        AnalyticAt ℂ (weights P o parity κ t I a) z ∧ weights P o parity κ t I a z ≠ 0 := by
  let f : (Offset P × Fin 2 × Fin 4) → ℂ → ℂ :=
    fun i => weights P i.1 i.2.1 1 1 I i.2.2
  have ha (i : Offset P × Fin 2 × Fin 4) : AnalyticAt ℂ (f i) x ∧ f i x ≠ 0 :=
    weights_analytic C i.1 i.2.1 1 1 (by simp) (by simp) I x hx i.2.2
  have he : ∀ᶠ z in 𝓝 (x : ℂ), ∀ i, AnalyticAt ℂ (f i) z ∧ f i z ≠ 0 :=
    Filter.eventually_all.mpr (fun i => (ha i).1.eventually_analyticAt.and
      ((ha i).1.continuousAt.eventually_ne (ha i).2))
  obtain ⟨U,hxU,hU,hs,hUi⟩ := bounded_ball_subset he
  refine ⟨U,hxU,hU,hUi,?_⟩
  intro κ t hκ ht o parity a z hz
  have hκ0 := Weights.ne_zero_of_norm_eq_one hκ
  have ht0 := Weights.ne_zero_of_norm_eq_one ht
  let u := Weights.relativePhases 1 κ 1 t I a
  have heq : weights P o parity κ t I a = fun w => u*f (o,parity,a) w := by
    funext w
    exact Weights.weights_relative_eq P o parity 1 κ 1 t one_ne_zero hκ0 one_ne_zero I a w
  have hu : u ≠ 0 := Weights.ne_zero_of_norm_eq_one
    (Weights.relativePhases_norm 1 κ 1 t (by simp) hκ (by simp) ht I a)
  rw [heq]
  exact ⟨by simpa only [Pi.mul_def] using analyticAt_const.mul (hs hz (o,parity,a)).1,
    mul_ne_zero hu (hs hz (o,parity,a)).2⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
