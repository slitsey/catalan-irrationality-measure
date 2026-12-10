module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelGerms

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Filter Topology Matrix
open scoped Matrix.Norms.Operator

theorem model_row_germs {M J : ℂ → Mat} {w : Fin 9 → Fin 4 → ℂ → ℂ} {I : Fin 9} {x : ℝ}
    (hJ : ∀ z, J z = monomial w I z)
    (hg : ∃ G : ℂ → Mat, AnalyticAt ℂ G x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → M z = G z) ∧ (z.im < 0 → M z * J z = G z)) (r a : Fin 4) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → M z r a = F z) ∧
      (z.im < 0 → M z r (Ends.sheet I a) * w I a z = F z) := by
  obtain ⟨G,hG,he⟩ := hg
  refine ⟨fun z => G z r a, frame_entry_analytic hG r a, ?_⟩
  filter_upwards [he] with z hz
  constructor
  · intro him
    exact congrArg (fun A : Mat => A r a) (hz.1 him)
  · intro him
    have hh := congrArg (fun A : Mat => A r a) (hz.2 him)
    rw [hJ z, mul_monomial] at hh
    exact hh

theorem physical_gap_placement (P : CatalanMeasure.Parametric.Parameters) (o : Offset P)
    (parity : Fin 2) (κ t z : ℂ) (k : Fin 6) :
    place (sheetPlacement k) (activeGapMatrix κ (endpointD k P o 0 z) (endpointD k P o 1 z) k)
      (spectatorJump κ k) = monomial (weights P o parity κ t) (gapInterval k) z := by
  have he : activeGapMatrix κ (endpointD k P o 0 z) (endpointD k P o 1 z) k =
      activeGapMatrix κ (intervalOffsetRow P o 2 0 z) (intervalOffsetRow P o 2 1 z) k := by
    fin_cases k <;> rfl
  rw [he, placed_gap_jump]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
