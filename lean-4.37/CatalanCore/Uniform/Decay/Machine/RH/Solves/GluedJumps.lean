module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.GluedRows

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- A chart row multiplied by its model frame has the actual four-sheet monomial jumps. -/
theorem modelRow_jump {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (T : Transition X.cover 4)
    (hT : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹)
    {a : Fin 4 → ℂ} {h : Fin X.count → ℂ → Fin 4 → ℂ} (hh : T.IsRow a h) :
    ∀ I, ∀ x ∈ C.interval I, ∀ r,
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
        (0 < z.im → modelRow X κ t o parity h r z = F z) ∧
        (z.im < 0 → modelRow X κ t o parity h (Ends.sheet I r) z * weights P o parity κ t I r z = F z) := by
  classical
  intro I x hx r
  obtain ⟨i, hxi⟩ := X.cover.covers (x : ℂ)
  have hhA := (hh.holo i).analyticAt ((X.cover.isOpen i).mem_nhds hxi)
  have hg : ∀ s : Fin 4, ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → (X.chart i).M κ t o parity z s r = G z) ∧
      (z.im < 0 → (X.chart i).M κ t o parity z s (Ends.sheet I r) * weights P o parity κ t I r z = G z) := by
    intro s
    exact ((X.chart i).model_type κ t hκ ht o parity s).jump I x hx (X.U_subset_large i hxi) r
  choose G hGA hGE using hg
  have he : ∀ᶠ z in 𝓝 (x : ℂ), ∀ s : Fin 4,
      (0 < z.im → (X.chart i).M κ t o parity z s r = G s z) ∧
      (z.im < 0 → (X.chart i).M κ t o parity z s (Ends.sheet I r) * weights P o parity κ t I r z = G s z) := by
    rw [Filter.eventually_all]
    exact hGE
  refine ⟨fun z => ∑ s : Fin 4, h i z s * G s z,
    Finset.analyticAt_fun_sum Finset.univ (fun s _ => (analyticAt_pi_iff.mp hhA s).mul (hGA s)), ?_⟩
  filter_upwards [he, (X.cover.isOpen i).mem_nhds hxi] with z hz hzi
  constructor
  · intro him
    rw [congrFun (modelRow_eq X hκ ht o parity T hT hh i hzi him.ne') r]
    change (∑ s : Fin 4, h i z s * (X.chart i).M κ t o parity z s r) = _
    apply Finset.sum_congr rfl
    intro s _
    rw [(hz s).1 him]
  · intro him
    rw [congrFun (modelRow_eq X hκ ht o parity T hT hh i hzi him.ne) (Ends.sheet I r)]
    change (∑ s : Fin 4, h i z s * (X.chart i).M κ t o parity z s (Ends.sheet I r)) *
      weights P o parity κ t I r z = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_assoc, (hz s).2 him]

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
