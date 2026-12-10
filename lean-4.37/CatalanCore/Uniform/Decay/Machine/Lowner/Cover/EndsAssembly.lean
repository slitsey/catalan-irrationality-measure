module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.InfiniteEnd

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

/-- The complete three-end object from the explicit logarithmic representation and the
real trace supplied by Trace. The finite point is the selected positive-height deck lift. -/
theorem exists_sphere_ends_of_trace (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {W K : ℂ → ℂ} {j : ℝ} (hj : j ≠ 0)
    (hrep : ∀ w ∈ upper, W w = Trace.potential ξ η charges w)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hK : AnalyticAt ℂ K (j : ℂ)) (hKd : deriv K (j : ℂ) ≠ 0)
    (hKe : K =ᶠ[𝓝[upper] (j : ℂ)] W)
    {boundary : ℝ → ℂ}
    (htrace : ∀ r : ℝ, r ≠ 0 → Tendsto W (𝓝[upper] (r : ℂ)) (𝓝 (boundary r)))
    (hzero : ∀ r : ℝ, r ≠ 0 → (boundary r).re = 0 → 0 ≤ (boundary r).im → r = j) :
    ∃ E : Arc.Ends W (OnePoint ℂ), E.embed = sphereEmbed ∧ E.point = spherePoints j ∧
      E.height 0 = ((K (j : ℂ)).im : WithTop ℝ) ∧ E.height 1 = ⊤ ∧ E.height 2 = ⊤ := by
  let G := infinityNumerator ξ η charges
  have hG : AnalyticAt ℂ G 0 := infinityNumerator_analyticAt ξ η charges
  have hGn : G 0 ≠ 0 := infinityNumerator_zero_ne ξ η charges hη
  have heinf : (fun w => W (deck w)) =ᶠ[𝓝[upper] (0 : ℂ)] (fun w => G w/w) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hrep (deck w) (deck_mem_upper hw)).trans (trace_infinity_pole ξ η charges hη hw)
  have hezero : W =ᶠ[𝓝[upper] (0 : ℂ)] (fun w => (-G w)/w) := by
    filter_upwards [heinf, self_mem_nhdsWithin] with w hwi hw
    have ho := hodd w hw
    rw [hwi] at ho
    rw [neg_div]
    linear_combination ho
  have hf := finite_sphere_end j hK hKd hKe
  have hi := infinity_sphere_end hG hGn heinf
  have hz := zero_sphere_end hG.neg (neg_ne_zero.mpr hGn) hezero
  let heights : Fin 3 → WithTop ℝ := ![((K (j : ℂ)).im : WithTop ℝ), ⊤, ⊤]
  let E : Arc.Ends W (OnePoint ℂ) := {
    embed := sphereEmbed
    continuous_embed := sphereEmbed_continuous
    point := spherePoints j
    point_injective := spherePoints_injective hj
    exhaustion := by
      rw [← positiveUpper_eq_arc]
      exact sphere_exhaustion_of_trace htrace hzero
    height := heights
    height_limit := by
      intro e
      fin_cases e
      · simpa [spherePoints, heights, endFilter, positiveUpper_eq_arc] using hf.1
      · simpa [spherePoints, heights, endFilter, positiveUpper_eq_arc] using hi.1
      · simpa [spherePoints, heights, endFilter, positiveUpper_eq_arc] using hz.1
    local_injective := by
      intro e
      fin_cases e
      · simpa [spherePoints] using hf.2
      · simpa [spherePoints] using hi.2
      · simpa [spherePoints] using hz.2 }
  exact ⟨E, rfl, rfl, rfl, rfl, rfl⟩

#print axioms exists_sphere_ends_of_trace

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

