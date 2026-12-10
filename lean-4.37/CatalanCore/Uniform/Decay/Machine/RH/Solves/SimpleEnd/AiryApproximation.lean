module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerCore
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PlacedMoving
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.GaugeParameters

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def airyApproximation (P : Parameters) (D : Lenses) (k : Fin 6) (f : ℂ → ℂ)
    (j : ℕ) (κ t : ℂ) (o : Offset P) (parity : Fin 2) (z : ℂ) : Mat :=
  let w := physicalBandWeight P o parity t z k
  let d₀ := endpointD k P o 0 z
  let d₁ := endpointD k P o 1 z
  if 0 ≤ z.im then
    place (sheetPlacement k) (scaledOpeningCore D k f j z*upperGauge k κ w d₀ d₁) (spectatorUpper κ k)
  else
    place (sheetPlacement k) (scaledLowerOpeningCore D k f j z*lowerGauge k κ w d₀ d₁) (spectatorLower κ k)

theorem EndDisc.airy_approximation_limit {P : Parameters} {C : Curve P} {k : Fin 6}
    (hP : Admissible P) {E : EndpointPhases C k} (B : EndDisc E)
    {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ K : Set ℂ, IsCompact K →
      K ⊆ ball (endpointCentre C k : ℂ) r \ marked C → ∀ ε > (0 : ℝ),
      ∀ᶠ j : ℕ in atTop, ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity z,
        z ∈ K → z.im ≠ 0 →
        ‖airyApproximation P D k E.f j κ t o parity z-physicalModel P k E.f κ t o parity z‖ ≤ ε := by
  obtain ⟨rU,hrU,hrUB,hUcore⟩ := B.upper_core_limit hP hD
  obtain ⟨rL,hrL,hrLB,hLcore⟩ := B.lower_core_limit hP hD
  let r := min rU rL
  have hr : 0 < r := lt_min hrU hrL
  have hrB : r ≤ B.radius := (min_le_left _ _).trans hrUB
  refine ⟨r,hr,hrB,?_⟩
  intro K hK hKU ε hε
  have hKUu : K ⊆ ball (endpointCentre C k : ℂ) rU \ marked C :=
    fun z hz => ⟨ball_subset_ball (min_le_left _ _) (hKU hz).1,(hKU hz).2⟩
  have hKUl : K ⊆ ball (endpointCentre C k : ℂ) rL \ marked C :=
    fun z hz => ⟨ball_subset_ball (min_le_right _ _) (hKU hz).1,(hKU hz).2⟩
  have hs : ∀ z ∈ K, ScalarPoint P k z := fun z hz =>
    B.scalars z (ball_subset_ball hrB (hKU hz).1)
  obtain ⟨S,hS,hgauges⟩ := physicalGauge_bounds hK hs
  let Valid (_j : ℕ) (p : (ℂ × ℂ) × Offset P × Fin 2) := p.1 ∈ circleParameters
  have hU := uniform_moving_placed
    (D := fun _j (p : (ℂ × ℂ) × Offset P × Fin 2) z => physicalGauge P k p.2.1 p.2.2 0 (p.1,z))
    (V := fun _j (p : (ℂ × ℂ) × Offset P × Fin 2) z => physicalGauge P k p.2.1 p.2.2 2 (p.1,z))
    (Valid := Valid) (sheetPlacement k) (hUcore K hK hKUu) hS.le
    (fun _j p hp z hz => (hgauges p.2.1 p.2.2 0 p.1 hp z hz.1).1) hε
  have hL := uniform_moving_placed
    (D := fun _j (p : (ℂ × ℂ) × Offset P × Fin 2) z => physicalGauge P k p.2.1 p.2.2 1 (p.1,z))
    (V := fun _j (p : (ℂ × ℂ) × Offset P × Fin 2) z => physicalGauge P k p.2.1 p.2.2 3 (p.1,z))
    (Valid := Valid) (sheetPlacement k) (hLcore K hK hKUl) hS.le
    (fun _j p hp z hz => (hgauges p.2.1 p.2.2 1 p.1 hp z hz.1).1) hε
  filter_upwards [hU,hL] with j hjU hjL κ t hκ ht o parity z hz him
  have hp : Valid j ((κ,t),o,parity) := ⟨hκ,ht⟩
  by_cases hu : 0 ≤ z.im
  · have hh := hjU ((κ,t),o,parity) hp z ⟨hz,lt_of_le_of_ne hu (Ne.symm him)⟩
    simp only [airyApproximation,physicalModel,modelAt,hu,ite_true]
    convert hh using 1 <;> rfl
  · have hn : z.im < 0 := lt_of_not_ge hu
    have hh := hjL ((κ,t),o,parity) hp z ⟨hz,hn⟩
    simp only [airyApproximation,physicalModel,modelAt,hu,ite_false]
    convert hh using 1 <;> rfl

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
