module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Subpole
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Transitions

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

structure OneFrame (U : Set ℂ) (p : Beta.Tuple) (t k : ℂ) (F : ℂ → Mat) : Prop where
  open_set : IsOpen U
  regular : (-1 : ℂ) ∉ U ∧ (0 : ℂ) ∉ U
  unit : ∀ z ∈ U, z.im ≠ 0 → IsUnit (F z)
  holo : DifferentiableOn ℂ F {z | z ∈ U ∧ z.im ≠ 0}
  germ : ∀ x : ℝ, (x : ℂ) ∈ U → x ≠ 1 → ∃ G : ℂ → Mat,
    AnalyticAt ℂ G x ∧ IsUnit (G x) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → F z = G z) ∧ (z.im < 0 → F z * Beta.jump p t k x z = G z)
  bound : (1 : ℂ) ∈ U → ∃ A : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 → ‖F z‖ ≤ A
  inverse_subpole : (1 : ℂ) ∈ U → ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 →
    ‖(z - 1) • (F z)⁻¹‖ ≤ ε

theorem OneFrame.punctured {U : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : OneFrame U p t k F) : SimpleEnd.ExactFrame (U \ {1}) p t k F where
  open_set := hF.open_set.sdiff isClosed_singleton
  regular := ⟨fun h => hF.regular.1 h.1, fun h => hF.regular.2 h.1, fun h => h.2 rfl⟩
  unit := fun z hz => hF.unit z hz.1
  holo := hF.holo.mono (fun _ hz => ⟨hz.1.1, hz.2⟩)
  germ := by
    intro x hx
    apply hF.germ x hx.1
    intro h
    exact hx.2 (by simpa [h])

theorem OneFrame.quotient {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : OneFrame U p t k F) (hV : IsOpen V) (hVU : V ⊆ U)
    {v : ℂ → Fin 4 → ℂ} (hv : RowOn V p t k v) :
    ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V ∧
      ∀ z ∈ V, z.im ≠ 0 → h z = v z ᵥ* (F z)⁻¹ := by
  have hVo : IsOpen (V \ {1}) := hV.sdiff isClosed_singleton
  have hsub : V \ {1} ⊆ U \ {1} := fun _ hz => ⟨hVU hz.1, hz.2⟩
  obtain ⟨q, hq, heq⟩ := hF.punctured.quotient hVo hsub (hv.mono sdiff_subset)
  by_cases h1 : (1 : ℂ) ∈ V
  · obtain ⟨A, hA⟩ := hv.one h1
    have hqb : ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 → ‖(z - 1) • q z‖ ≤ ε := by
      intro ε hε
      let B := 4 * max A 1
      have hB : 0 < B := by dsimp [B]; positivity
      have hεB : 0 < ε / B := div_pos hε hB
      filter_upwards [hA, hF.inverse_subpole (hVU h1) (ε / B) hεB, hV.mem_nhds h1]
        with z hzA hzF hzV him
      have hz1 : z ≠ 1 := by intro h; simpa [h] using him
      rw [heq z ⟨hzV, hz1⟩ him, ← Matrix.vecMul_smul]
      calc
        _ ≤ 4 * ‖v z‖ * ‖(z - 1) • (F z)⁻¹‖ := LimitProof.norm_vecMul_le _ _
        _ ≤ B * (ε / B) := by
          apply mul_le_mul
          · dsimp [B]; exact mul_le_mul_of_nonneg_left ((hzA him).trans (le_max_left _ _)) (by norm_num)
          · exact hzF him
          · exact norm_nonneg _
          · exact hB.le
        _ = ε := mul_div_cancel₀ ε hB.ne'
    obtain ⟨h, hh, hheq⟩ := subpole_off_real_extension hV h1 hq hqb
    refine ⟨h, hh, ?_⟩
    intro z hz him
    have hz1 : z ≠ 1 := by intro h; simpa [h] using him
    rw [hheq z hz1]
    exact heq z ⟨hz, hz1⟩ him
  · refine ⟨q, ?_, ?_⟩
    · exact hq.mono (fun z hz => ⟨hz, fun h => h1 (h ▸ hz)⟩)
    · intro z hz him
      exact heq z ⟨hz, fun h => h1 (h ▸ hz)⟩ him

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
