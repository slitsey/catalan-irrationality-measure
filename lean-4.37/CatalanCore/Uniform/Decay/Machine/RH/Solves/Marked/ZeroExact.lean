module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Puncture
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Transitions

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric
open scoped Matrix.Norms.Operator

/-- Exact raw zero frames, before comparing their common exponential normalization. -/
structure ZeroFrame (U : Set ℂ) (p : Beta.Tuple) (t k : ℂ) (F : ℂ → Mat) : Prop where
  open_set : IsOpen U
  regular : (-1 : ℂ) ∉ U ∧ (1 : ℂ) ∉ U
  unit : ∀ z ∈ U, z.im ≠ 0 → IsUnit (F z)
  holo : DifferentiableOn ℂ F {z | z ∈ U ∧ z.im ≠ 0}
  germ : ∀ x : ℝ, (x : ℂ) ∈ U → x ≠ 0 → ∃ G : ℂ → Mat,
    AnalyticAt ℂ G x ∧ IsUnit (G x) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → F z = G z) ∧ (z.im < 0 → F z * Beta.jump p t k x z = G z)
  bound : (0 : ℂ) ∈ U → ∃ A : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 →
    ‖F z‖ ≤ A ∧ ‖(F z)⁻¹‖ ≤ A

theorem ZeroFrame.punctured {U : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : ZeroFrame U p t k F) : SimpleEnd.ExactFrame (U \ {0}) p t k F where
  open_set := hF.open_set.sdiff isClosed_singleton
  regular := ⟨fun h => hF.regular.1 h.1, fun h => h.2 rfl, fun h => hF.regular.2 h.1⟩
  unit := fun z hz => hF.unit z hz.1
  holo := hF.holo.mono (fun _ hz => ⟨hz.1.1, hz.2⟩)
  germ := by
    intro x hx
    apply hF.germ x hx.1
    intro h
    exact hx.2 (by simpa [h])

/-- Exactness at zero follows from the common jump and the two raw bounds. -/
theorem ZeroFrame.quotient {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : ZeroFrame U p t k F) (hV : IsOpen V) (hVU : V ⊆ U)
    {v : ℂ → Fin 4 → ℂ} (hv : RowOn V p t k v) :
    ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V ∧
      ∀ z ∈ V, z.im ≠ 0 → h z = v z ᵥ* (F z)⁻¹ := by
  have hVo : IsOpen (V \ {0}) := hV.sdiff isClosed_singleton
  have hsub : V \ {0} ⊆ U \ {0} := fun _ hz => ⟨hVU hz.1, hz.2⟩
  obtain ⟨q, hq, heq⟩ := hF.punctured.quotient hVo hsub (hv.mono sdiff_subset)
  by_cases h0 : (0 : ℂ) ∈ V
  · obtain ⟨A, hA⟩ := hv.zero h0
    obtain ⟨B, hB⟩ := hF.bound (hVU h0)
    have hqb : ∃ D : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 → ‖q z‖ ≤ D := by
      refine ⟨4 * max A 0 * max B 0, ?_⟩
      filter_upwards [hA, hB, hV.mem_nhds h0] with z hzA hzB hzV him
      have hz0 : z ≠ 0 := by intro h; simpa [h] using him
      rw [heq z ⟨hzV, hz0⟩ him]
      calc
        _ ≤ (4 : ℝ) * ‖v z‖ * ‖(F z)⁻¹‖ := LimitProof.norm_vecMul_le _ _
        _ ≤ 4 * max A 0 * max B 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ((hzA him).trans (le_max_left _ _)) (by norm_num))
            ((hzB him).2.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    obtain ⟨h, hh, hheq⟩ := bounded_off_real_extension hV h0 hq hqb
    refine ⟨h, hh, ?_⟩
    intro z hz him
    have hz0 : z ≠ 0 := by intro h; simpa [h] using him
    rw [hheq z hz0]
    exact heq z ⟨hz, hz0⟩ him
  · refine ⟨q, hq.mono (fun z hz => ⟨hz, fun he => h0 (he ▸ hz)⟩), ?_⟩
    intro z hz him
    exact heq z ⟨hz, fun he => h0 (he ▸ hz)⟩ him

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
