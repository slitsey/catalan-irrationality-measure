module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Transitions
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModuleEstimates
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Removable

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Set Matrix Metric
open scoped Matrix.Norms.Operator

/-- The ordinary exact-frame module extends across minus one using the complementary inverse-row orders. -/
theorem quotient_at_hard_edge {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : SimpleEnd.ExactFrame (U \ {(-1 : ℂ)}) p t k F)
    (hV : IsOpen V) (hVU : V ⊆ U) (B : ℝ) (hB : 0 ≤ B)
    (hInv : ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 → ∀ r a,
      ‖(F z)⁻¹ r a‖ ≤ if r = 2 then B else B * ‖z + 1‖ ^ (-1 / 2 : ℝ))
    {v : ℂ → Fin 4 → ℂ} (hv : RowOn V p t k v) :
    ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V ∧
      ∀ z ∈ V, z.im ≠ 0 → h z = v z ᵥ* (F z)⁻¹ := by
  classical
  by_cases heV : (-1 : ℂ) ∈ V
  · let V' := V \ {(-1 : ℂ)}
    have hV' : IsOpen V' := hV.sdiff isClosed_singleton
    have hsub : V' ⊆ U \ {(-1 : ℂ)} := fun z hz => ⟨hVU hz.1, hz.2⟩
    obtain ⟨H, hH, heH⟩ := hF.quotient hV' hsub (hv.mono sdiff_subset)
    obtain ⟨A₀, hA₀⟩ := hv.neg_one heV
    let A := |A₀| + 1
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hAA : A₀ ≤ A := (le_abs_self _).trans (by dsimp [A]; linarith)
    let C := 4 * A * B
    have hbound : ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 → ‖H z‖ ≤ C * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
      filter_upwards [hA₀, hInv, hV.mem_nhds heV] with z hzv hzi hzV
      intro him
      have hne : z ≠ -1 := by intro he; simpa [he] using him
      rw [heH z ⟨hzV, hne⟩ him]
      have ht : 0 ≤ ‖z + 1‖ ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      apply mixed_row_product_bound (v z) ((F z)⁻¹) A B _ hA hB ht
      · intro r
        obtain ⟨h0, h1, h2, h3⟩ := hzv him
        fin_cases r
        · simpa using h0.trans hAA
        · simpa using h1.trans hAA
        · simpa using h2.trans (mul_le_mul_of_nonneg_right hAA ht)
        · simpa using h3.trans hAA
      · exact hzi him
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hbound
    let O := V' ∩ ball (-1 : ℂ) r
    have hO : IsOpen O := hV'.inter isOpen_ball
    have hright : ContinuousOn (fun z : ℂ => C * ‖z + 1‖ ^ (-1 / 2 : ℝ)) O := by
      intro z hz
      have hn : z + 1 ≠ 0 := by
        intro he
        have hze : z = -1 := by linear_combination he
        exact hz.1.2 hze
      have ht : ContinuousAt (fun w : ℂ => ‖w + 1‖) z := by fun_prop
      have hp : ContinuousAt (fun w : ℂ => ‖w + 1‖ ^ (-1 / 2 : ℝ)) z :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (norm_ne_zero_iff.mpr hn))).comp
          (f := fun w : ℂ => ‖w + 1‖) ht
      exact (continuousAt_const.mul hp).continuousWithinAt
    have hall := norm_le_continuous_of_nonreal hO
      (hH.continuousOn.mono inter_subset_left) hright
      (fun z hz him => hball hz.2 him)
    have hfull : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), ‖H z‖ ≤ C * ‖z - (-1 : ℂ)‖ ^ (-1 / 2 : ℝ) := by
      have hnearV : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), z ∈ V := nhdsWithin_le_nhds (hV.mem_nhds heV)
      have hnearR : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), z ∈ ball (-1 : ℂ) r := nhdsWithin_le_nhds (ball_mem_nhds (-1 : ℂ) hr)
      filter_upwards [hnearV, hnearR, self_mem_nhdsWithin] with z hzV hzR hzne
      simpa only [sub_neg_eq_add] using hall z ⟨⟨hzV, hzne⟩, hzR⟩
    obtain ⟨G, hG, heG⟩ := removable_half_power (hV.mem_nhds heV) hH hfull
    refine ⟨G, hG, ?_⟩
    intro z hz him
    have hne : z ≠ -1 := by intro he; simpa [he] using him
    rw [heG z hne]
    exact heH z ⟨hz, hne⟩ him
  · have hsub : V ⊆ U \ {(-1 : ℂ)} := by
      intro z hz
      refine ⟨hVU hz, ?_⟩
      intro he
      have hze : z = -1 := he
      exact heV (hze ▸ hz)
    exact hF.quotient hV hsub hv

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

