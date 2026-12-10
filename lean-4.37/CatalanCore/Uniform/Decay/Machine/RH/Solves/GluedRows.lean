module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelSystem

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

noncomputable def chartIndex {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (z : ℂ) : Fin X.count := Classical.choose (X.cover.covers z)

theorem chartIndex_mem {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (z : ℂ) : z ∈ X.cover.U (chartIndex X z) :=
  Classical.choose_spec (X.cover.covers z)

noncomputable def modelRow {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (κ t : ℂ) (o : Offset P) (parity : Fin 2)
    (h : Fin X.count → ℂ → Fin 4 → ℂ) (a : Fin 4) (z : ℂ) : ℂ :=
  (h (chartIndex X z) z ᵥ* (X.chart (chartIndex X z)).M κ t o parity z) a

/-- The row recovered in physical model coordinates is independent of the chosen chart. -/
theorem modelRow_eq {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (T : Transition X.cover 4)
    (hT : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹)
    {a : Fin 4 → ℂ} {h : Fin X.count → ℂ → Fin 4 → ℂ} (hh : T.IsRow a h)
    (i : Fin X.count) {z : ℂ} (hz : z ∈ X.cover.U i) (him : z.im ≠ 0) :
    (fun r => modelRow X κ t o parity h r z) = h i z ᵥ* (X.chart i).M κ t o parity z := by
  have hs := chartIndex_mem X z
  have hu := (X.chart (chartIndex X z)).model_unit κ t hκ ht o parity z
    (X.U_subset_large _ hs) him
  have hcancel := Matrix.nonsing_inv_mul ((X.chart (chartIndex X z)).M κ t o parity z)
    ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  change h (chartIndex X z) z ᵥ* (X.chart (chartIndex X z)).M κ t o parity z = _
  calc
    _ = (h i z ᵥ* T.Q i (chartIndex X z) z) ᵥ* (X.chart (chartIndex X z)).M κ t o parity z := by
      rw [hh.rel i (chartIndex X z) z ⟨hz, hs⟩]
    _ = _ := by
      rw [hT i (chartIndex X z) z ⟨hz, hs⟩ him]
      simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, hcancel, Matrix.mul_one]

/-- Holomorphic local chart rows give four holomorphic sheet functions off the real line. -/
theorem modelRow_holo {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (T : Transition X.cover 4)
    (hT : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹)
    {a : Fin 4 → ℂ} {h : Fin X.count → ℂ → Fin 4 → ℂ} (hh : T.IsRow a h) :
    ∀ r, DifferentiableOn ℂ (modelRow X κ t o parity h r) {z : ℂ | z.im ≠ 0} := by
  intro r z him
  obtain ⟨i, hz⟩ := X.cover.covers z
  have hhA := (hh.holo i).analyticAt ((X.cover.isOpen i).mem_nhds hz)
  have ho : IsOpen {w : ℂ | w ∈ X.large i ∧ w.im ≠ 0} :=
    (X.chart i).open_set.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hmA := ((X.chart i).model_holo κ t hκ ht o parity).analyticAt
    (ho.mem_nhds ⟨X.U_subset_large i hz, him⟩)
  have hp : AnalyticAt ℂ (fun w => (h i w ᵥ* (X.chart i).M κ t o parity w) r) z := by
    dsimp only [Matrix.vecMul, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun s _ =>
      (analyticAt_pi_iff.mp hhA s).mul (analyticAt_matrix_entry hmA s r)
  have he : (fun w => (h i w ᵥ* (X.chart i).M κ t o parity w) r) =ᶠ[𝓝 z]
      modelRow X κ t o parity h r := by
    filter_upwards [(X.cover.isOpen i).mem_nhds hz,
      (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds him] with w hw hwim
    exact (congrFun (modelRow_eq X hκ ht o parity T hT hh i hw hwim) r).symm
  exact (hp.congr he).differentiableAt.differentiableWithinAt

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
