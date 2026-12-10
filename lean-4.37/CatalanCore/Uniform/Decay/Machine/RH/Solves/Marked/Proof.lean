module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroConstruction
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneConstruction
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Proof

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Bornology Metric CatalanMeasure.Parametric

theorem all_charts {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (a : Option (Fin 2)) :
    ∃ U : Set ℂ, (match a with | none => U ∈ cobounded ℂ | some b => (b.val : ℂ) ∈ U) ∧
      Nonempty (Local P C δ D U) := by
  cases a with
  | none => exact infinity_chart hP C hδ D hD
  | some b =>
    fin_cases b
    · obtain ⟨ρ, hρ, hlocal⟩ := zero_chart hP C δ D hD
      exact ⟨ball 0 ρ, by simpa using hρ, hlocal⟩
    · obtain ⟨ρ, hρ, hlocal⟩ := one_chart hP C hδ D hD
      exact ⟨ball 1 ρ, by simpa using hρ, hlocal⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
