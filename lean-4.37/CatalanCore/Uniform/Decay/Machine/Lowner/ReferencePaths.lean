module
public import CatalanCore.Uniform.Decay.Machine.Lowner.AllowedEntry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Configuration
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set Filter MeasureTheory CatalanCore.Uniform.Decay.Class

theorem reflectedContour_injective : Function.Injective reflectedContour := by
  intro γ η he
  have hp : ({ γ := γ, J := Ioi 0, bank := 0 } : ContourPath) =
      { γ := η, J := Ioi 0, bank := 0 } := (List.cons.inj he).1
  exact congrArg ContourPath.γ hp

theorem allowed_path_data {D : ClassDRationalDesign} {pt : ℕ → ℝ} {γ : ℝ → ℂ}
    (hΓ : AllowedContour D pt (reflectedContour γ)) :
    LocallyLipschitzOn (Ici 0) γ ∧ γ 0 = (pt 0 : ℂ) ∧
    (∀ t > (0 : ℝ), 0 < (γ t).im) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ (0 : ℝ), |(γ t).re - pt 0| ≤ B * |(γ t).im|) := by
  obtain ⟨_, _, η, hLip, hzero, hpos, hcone, _, he⟩ := hΓ
  have he' := reflectedContour_injective he
  subst η
  exact ⟨hLip, hzero, hpos, hcone⟩

def referencePaths (D : ClassDRationalDesign) {x : ℝ} (U : OrientedArc x 1) (hx : x < 0)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) : ClassDPhysicalPaths D where
  crossing := x
  crossing_neg := hx
  crossing_clear := hclear
  upper := [U.p]
  lower := [star U.p]
  upper_dir := U.d
  lower_dir := star U.d
  upper_pos := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    simpa using U.p_pos
  lower_neg := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    simpa [Complex.star_def] using U.p_pos
  upper_dir_pos := by simpa using U.d_pos
  lower_dir_neg := by simpa [Complex.star_def] using U.d_pos

theorem source_ae_arcActive {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D) (x : ℝ)
    (n r k : ℕ) (hP : P.crossing = (n : ℝ) * x) :
    ∀ᵐ q : Fin k → ArcLabel D ∂(Measure.pi fun _ => groupedSourceMeasure D P r),
      ∀ l, arcActive D x n r (q l) := by
  simpa only [arcActive, groupedArcActive, FiniteSource.active] using
    groupedSource_ae_active D P x n r k hP

end CatalanCore.Uniform.Decay.Machine.Lowner

