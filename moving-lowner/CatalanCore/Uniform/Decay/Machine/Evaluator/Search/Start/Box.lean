module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Arithmetic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux
open Filter Topology

/-- Any neighborhood condition on midpoint and half-width holds on sufficiently small boxes about x. -/
theorem box_neighborhood {n : ℕ} (x : Fin n → ℝ)
    {P : ((Fin n → ℝ) × (Fin n → ℝ)) → Prop}
    (hP : ∀ᶠ u in 𝓝 (x, 0), P u) :
    ∃ δ > (0 : ℝ), ∀ lo hi : Fin n → ℚ,
      (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δ) →
      P ((fun k => (midpoint lo hi k : ℝ)), (fun k => (halfwidth lo hi k : ℝ))) := by
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun b => ((fun k => (b.1 k + b.2 k) / 2), (fun k => (b.2 k - b.1 k) / 2))
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hFx : F (x, x) = (x, 0) := by
    apply Prod.ext <;> funext k <;> dsimp [F] <;> simp
  have hp : ∀ᶠ b in 𝓝 (x, x), P (F b) := by
    have ht : Tendsto F (𝓝 (x, x)) (𝓝 (F (x, x))) := hF.continuousAt
    rw [hFx] at ht
    exact ht.eventually hP
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨ε / 2, by positivity, ?_⟩
  intro lo hi hbox
  have hlo : dist (fun k => (lo k : ℝ)) x ≤ ε / 2 := by
    apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ ε / 2)).mpr
    intro k
    obtain ⟨hl, hh, hw⟩ := hbox k
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  have hhi : dist (fun k => (hi k : ℝ)) x ≤ ε / 2 := by
    apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ ε / 2)).mpr
    intro k
    obtain ⟨hl, hh, hw⟩ := hbox k
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith
  have hb : ((fun k => (lo k : ℝ)), (fun k => (hi k : ℝ))) ∈ Metric.ball (x, x) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have he := hsub hb
  change P (F ((fun k => (lo k : ℝ)), (fun k => (hi k : ℝ)))) at he
  simpa only [F, midpoint, halfwidth, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using he

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
