module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperFacts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Bounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class Set
open scoped BigOperators
export CatalanCore.Uniform.Decay.Machine.Lowner.Grouped (exists_center_left helper_contour_gap)
theorem allowed_cone {D : ClassDRationalDesign} {pt : ℕ → ℝ} {Γ : Contour}
    (hΓ : AllowedContour D pt Γ) :
    ∃ B ≥ (0 : ℝ), ∀ s ∈ Γ.support, |s.1.re - pt 0| ≤ B * |s.1.im| := by
  obtain ⟨_, _, γ, _, _, _, ⟨B, hB, hcone⟩, _, rfl⟩ := hΓ
  refine ⟨B, hB, fun s hs => ?_⟩
  obtain ⟨p, hp, t, ht, rfl⟩ := hs
  simp only [reflectedContour, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hcone t (le_of_lt ht)
  · simpa only [ContourPath.site, Complex.star_def, Complex.conj_re, Complex.conj_im, abs_neg] using
      hcone t (le_of_lt ht)

end CatalanCore.Uniform.Decay.Machine.Lowner
