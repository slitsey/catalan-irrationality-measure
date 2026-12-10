module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FirstGermDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FirstFactor
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem BandDisc.first_factor_bound {P : Parameters} (hP : Admissible P) {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) (d : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ ball (x : ℂ) B.radius)
    (hneg : ∀ z ∈ ball (x : ℂ) B.radius, firstGermExponent X z-d < 0) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ o : Offset P, ∀ z ∈ K, z.im ≠ 0 →
      Real.exp (-d*j)*‖firstFactor C j o z‖ ≤ A*Real.exp (-c*j) := by
  let L := K ∪ star '' K
  have hL : IsCompact L := hK.union (hK.image continuous_star)
  have hLU : L ⊆ ball (x : ℂ) B.radius := by
    intro z hz
    rcases hz with hz | ⟨w,hw,rfl⟩
    · exact hKU hz
    · exact star_mem_ball_real (hKU hw)
  obtain ⟨c,hc,A,hA,hbound⟩ := B.first_germ_bound hP d hL hLU (fun z hz => hneg z (hLU hz))
  refine ⟨c,hc,A,hA,?_⟩
  intro j o z hz him
  rcases lt_or_gt_of_ne him with hn | hp
  · have hs : 0 < (star z).im := by simpa using neg_pos.mpr hn
    rw [firstFactor_norm_reflection C j o him,X.upper_firstFactor_norm j o (B.subset_primitives (star_mem_ball_real (hKU hz))) hs]
    exact hbound j o (star z) (Or.inr ⟨z,hz,rfl⟩)
  · rw [X.upper_firstFactor_norm j o (B.subset_primitives (hKU hz)) hp]
    exact hbound j o z (Or.inl hz)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
