module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawModule

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

/-- Analytic nonzero hard-edge data gives the exact physical row module across minus one. -/
theorem physicalFrame_module (p : Beta.Tuple) (t k : ℂ) {m : ℂ} (hm : m ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (heU : (-1 : ℂ) ∈ U) (hleft : ∀ z ∈ U, z.re < 0)
    {H : ℂ → ℂ} {E : ℂ → Mat} (hH : AnalyticOnNhd ℂ H U) (hH0 : ∀ z ∈ U, H z ≠ 0)
    (hE : AnalyticOnNhd ℂ E U) (hE0 : ∀ z ∈ U, IsUnit (E z)) :
    ∀ V : Set ℂ, IsOpen V → V ⊆ U →
      (∀ v : ℂ → Fin 4 → ℂ, RowOn V p t k v →
        ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V ∧
          ∀ z ∈ V, z.im ≠ 0 → h z = v z ᵥ* (physicalFrame p m H E z)⁻¹) ∧
      (∀ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V →
        RowOn V p t k (fun z => h z ᵥ* physicalFrame p m H E z)) := by
  let d := rowCoefficient p H rootCoefficient
  have hF := physicalFrame_exact p t k hm hU hleft hH hH0 hE hE0
  obtain ⟨hd, hd0⟩ := rowCoefficient_germ p (hH (-1) heU) rootCoefficient_analyticAt
    (by norm_num : (-1 : ℂ) ≠ 0) (by norm_num : (-1 : ℂ) ≠ 1)
    (hH0 (-1) heU) rootCoefficient_ne
  intro V hV hVU
  constructor
  · intro v hv
    exact rawFrame_quotient p t k hm (hH (-1) heU) (hH0 (-1) heU) hd hd0
      (hE (-1) heU) (hE0 (-1) heU) hF hV hVU hv
  · intro h hh
    exact rawFrame_multiply p t k hm (hH (-1) heU) (hH0 (-1) heU) hd.continuousAt
      (hE (-1) heU).continuousAt hF hV hVU hh

#print axioms physicalFrame_module

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
