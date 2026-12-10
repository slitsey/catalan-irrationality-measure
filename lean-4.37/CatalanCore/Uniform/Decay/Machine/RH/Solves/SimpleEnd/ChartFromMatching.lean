module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.AssembleMatching
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem simple_end_chart_from_matching {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ : ℝ} (D : Lenses) (hD : D.Adapted C δ)
    (hLower : ∀ (k : Fin 6) (E : EndpointPhases C k) (B : EndDisc E),
      ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ∀ o : Offset P,
        ∀ z ∈ ball (endpointCentre C k : ℂ) r, z.im < 0 →
          expectedLowerRaw E j t χ o z*lensMatrix P D j t χ o z*(outer C j z)⁻¹ =
            airyApproximation P D k E.f j (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z)
    (e : ℝ) (a b : Fin 4)
    (he : ∃ i : Fin 6, simplePoint C i = e ∧ simplePair i = (a,b)) :
    ∃ U : Set ℂ, (e : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨k,hke,_⟩ := he
  obtain ⟨E⟩ := endpoint_phase_data hP C k
  obtain ⟨B⟩ := end_disc_exists E
  obtain ⟨U,hU,hLocal⟩ := B.local_from_lower_matching hP hD (hLower k E B)
  have hc : endpointCentre C k = e := hke
  exact ⟨U,by simpa only [hc] using hU,hLocal⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
