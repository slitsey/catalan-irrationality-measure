module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Export
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.Order.WithTop

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

/-- The local model at a regular finite end includes injectivity and its finite height. -/
theorem analytic_regular_end {W : ℂ → ℂ} {j : ℂ} (ha : AnalyticAt ℂ W j)
    (hd : deriv W j ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ j ∈ U ∧ InjOn W U ∧
      Tendsto (fun z => ((W z).im : WithTop ℝ)) (𝓝 j) (𝓝 ((W j).im : WithTop ℝ)) := by
  let hf := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := hf.toOpenPartialHomeomorph W
  refine ⟨e.source, e.open_source, hf.mem_toOpenPartialHomeomorph_source, e.injOn, ?_⟩
  exact WithTop.continuous_coe.continuousAt.tendsto.comp (Complex.continuous_im.continuousAt.tendsto.comp ha.continuousAt.tendsto)

/-- The positive zero-real-part locus in a reciprocal coordinate near a simple pole. -/
def polePositive (G : ℂ → ℂ) : Set ℂ :=
  {ζ | ζ ≠ 0 ∧ (G ζ / ζ).re = 0 ∧ 0 < (G ζ / ζ).im}

private theorem reciprocal_deriv {G : ℂ → ℂ} (ha : AnalyticAt ℂ G 0) (hg : G 0 ≠ 0) :
    HasDerivAt (fun ζ => ζ / G ζ) (G 0)⁻¹ 0 := by
  convert (hasDerivAt_id (0 : ℂ)).div ha.differentiableAt.hasDerivAt hg using 1
  · funext ζ; rfl
  · simp only [id_eq, mul_zero, zero_mul, sub_zero, one_mul]
    field_simp
    <;> ring

/-- A genuine simple pole is injective in a deleted neighborhood, and every positive
zero-real-part approach to it has height tending to positive infinity. -/
theorem simple_pole_end {G : ℂ → ℂ} (ha : AnalyticAt ℂ G 0) (hg : G 0 ≠ 0) :
    (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ InjOn (fun ζ => G ζ / ζ) (U \ {0})) ∧
      Tendsto (fun ζ => ((G ζ / ζ).im : WithTop ℝ))
        (𝓝[polePositive G] 0) (𝓝 ⊤) := by
  let q : ℂ → ℂ := fun ζ => ζ / G ζ
  have hqa : AnalyticAt ℂ q 0 := analyticAt_id.div ha hg
  have hqd : deriv q 0 ≠ 0 := by
    rw [(reciprocal_deriv ha hg).deriv]
    exact inv_ne_zero hg
  obtain ⟨U, hUo, hU0, hUinj, hUlim⟩ := analytic_regular_end hqa hqd
  constructor
  · refine ⟨U, hUo, hU0, ?_⟩
    intro ζ hζ ν hν he
    apply hUinj hζ.1 hν.1
    change ζ / G ζ = ν / G ν
    simpa only [inv_div] using congrArg Inv.inv he
  · have hqzero : Tendsto q (𝓝[polePositive G] 0) (𝓝 (0 : ℂ)) := by
      simpa only [q, zero_div] using hqa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hGn : ∀ᶠ ζ in 𝓝[polePositive G] (0 : ℂ), G ζ ≠ 0 :=
      (ha.continuousAt.eventually_ne hg).filter_mono nhdsWithin_le_nhds
    have hqne : ∀ᶠ ζ in 𝓝[polePositive G] (0 : ℂ), q ζ ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, hGn] with ζ hζ hG
      exact div_ne_zero hζ.1 hG
    have hqt : Tendsto q (𝓝[polePositive G] 0) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hqzero, hqne⟩
    have hn := tendsto_norm_inv_nhdsNE_zero_atTop.comp hqt
    have hh : Tendsto (fun ζ => (G ζ / ζ).im) (𝓝[polePositive G] 0) atTop := by
      apply hn.congr'
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      change ‖(ζ / G ζ)⁻¹‖ = (G ζ / ζ).im
      rw [inv_div, ← (Complex.abs_im_eq_norm.mpr hζ.2.1), abs_of_pos hζ.2.2]
    exact WithTop.tendsto_coe_atTop.comp hh

#print axioms analytic_regular_end
#print axioms simple_pole_end

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

