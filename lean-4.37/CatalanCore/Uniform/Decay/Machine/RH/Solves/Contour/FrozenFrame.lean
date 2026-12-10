module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Conjugation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.NonrealElementary
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def frozenFrame {P : Parameters} (C : Curve P) (ρ : ℂ → ℂ)
    (j : ℕ) (_t k : ℂ) (o : Offset P) : ℂ → Mat :=
  firstFrame C j (fun z => Beta.z₂ z^(2*(Beta.tuple P j o).g)*ρ k)

/-- An off-real chart with its frozen first-lens coefficient recorded for reflection. -/
structure FrozenLocal (P : Parameters) (C : Curve P) (δ : ℝ) (D : Lenses) (U : Set ℂ) where
  coupling : ℂ → ℂ
  chart : Local P C δ D U
  frame_eq : chart.F = frozenFrame C coupling
  model_eq : chart.M = fun _ _ _ _ _ => 1

theorem frozenFrame_unit {P : Parameters} (C : Curve P) (ρ : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) : IsUnit (frozenFrame C ρ j t k o z) :=
  firstFrame_unit C j _ z

theorem frozenFrame_analyticAt {P : Parameters} (C : Curve P) (ρ : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : z.im ≠ 0) :
    AnalyticAt ℂ (frozenFrame C ρ j t k o) z :=
  firstFrame_analyticAt C j hz (((z₂_analyticAt_nonreal hz).zpow (Beta.z₂_ne_zero z)).mul analyticAt_const)

/-- A frozen first lens with one small remaining opening gives a complete off-real chart. -/
noncomputable def local_with_opening {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (U : Set ℂ) (hU : IsOpen U) (hUnr : U ⊆ {z : ℂ | z.im ≠ 0}) (hUi : U ∉ cobounded ℂ)
    (ρ : ℂ → ℂ) (a b : Fin 4) (hab : a ≠ b) (v : ℕ → ℂ → ℂ → Offset P → ℂ → ℂ)
    (hL : ∀ j t k o z, z ∈ U → lensMatrix P D j t k o z =
      (1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*ρ k))*(1+single a b (v j t k o z)))
    (hsmall : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖outer C j z a a*v j t k o z*(outer C j z b b)⁻¹‖ ≤ ε) :
    Local P C δ D U := by
  apply local_nonreal_elementary C δ D U hU hUnr hUi (frozenFrame C ρ)
    (fun j t k o z _ => frozenFrame_unit C ρ j t k o z)
    (fun j t k o z hz => (frozenFrame_analyticAt C ρ j t k o (hUnr hz)).differentiableAt.differentiableWithinAt)
    a b hab (fun j t k o z => outer C j z a a*v j t k o z*(outer C j z b b)⁻¹) _ hsmall
  intro j t k o z hz
  dsimp only [normalizedFrame,frozenFrame,firstFrame]
  rw [hL j t k o z hz,remove_firstLens,outer_elementary_conjugation]

noncomputable def frozen_local_with_opening {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (U : Set ℂ) (hU : IsOpen U) (hUnr : U ⊆ {z : ℂ | z.im ≠ 0}) (hUi : U ∉ cobounded ℂ)
    (ρ : ℂ → ℂ) (a b : Fin 4) (hab : a ≠ b) (v : ℕ → ℂ → ℂ → Offset P → ℂ → ℂ)
    (hL : ∀ j t k o z, z ∈ U → lensMatrix P D j t k o z =
      (1+single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*ρ k))*(1+single a b (v j t k o z)))
    (hsmall : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖outer C j z a a*v j t k o z*(outer C j z b b)⁻¹‖ ≤ ε) :
    FrozenLocal P C δ D U :=
  ⟨ρ,local_with_opening C δ D U hU hUnr hUi ρ a b hab v hL hsmall,rfl,rfl⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
