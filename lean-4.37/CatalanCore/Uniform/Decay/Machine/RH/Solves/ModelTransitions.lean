module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelQuotient
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Geometry

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric Metric
open scoped Matrix.Norms.Operator
namespace Solves

noncomputable def entryCLM (r a : Fin 4) : Mat →L[ℂ] ℂ :=
  ({toFun := fun M => M r a, map_add' := by intros; rfl,
    map_smul' := by intros; rfl} : Mat →ₗ[ℂ] ℂ).mkContinuous 1
    (fun M => by simpa using Matrix.norm_apply_le_linfty_opNorm M r a)

theorem analyticAt_matrix_entry {G : ℂ → Mat} {x : ℂ} (hG : AnalyticAt ℂ G x) (r a : Fin 4) :
    AnalyticAt ℂ (fun z => G z r a) x :=
  ((entryCLM r a).analyticAt _).comp hG

theorem endSet_subset_marked {P : Parameters} (C : Curve P) {z : ℂ}
    (hz : z ∈ LimitZero.endSet C.toEnds) : z ∈ marked C := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  fin_cases i <;> simp [LimitZero.allEnds, marked]

theorem Local.model_quotient_analyticAt {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    {U V : Set ℂ} (A : Local P C δ D U) (B : Local P C δ D V)
    {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    {z : ℂ} (hzU : z ∈ U) (hzV : z ∈ V) (him : z.im ≠ 0) :
    AnalyticAt ℂ (fun w => A.M κ t o parity w * (B.M κ t o parity w)⁻¹) z := by
  have hoA : IsOpen {w : ℂ | w ∈ U ∧ w.im ≠ 0} :=
    A.open_set.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hoB : IsOpen {w : ℂ | w ∈ V ∧ w.im ≠ 0} :=
    B.open_set.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hA := (A.model_holo κ t hκ ht o parity).analyticAt (hoA.mem_nhds ⟨hzU, him⟩)
  have hB := (B.model_holo κ t hκ ht o parity).analyticAt (hoB.mem_nhds ⟨hzV, him⟩)
  exact hA.mul (analyticAt_matrix_inv hB (B.model_unit κ t hκ ht o parity z hzV him))

/-- Every point of an overlap without marked points has an analytic quotient germ. -/
theorem Local.model_quotient_germs {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    {U V : Set ℂ} (A : Local P C δ D U) (B : Local P C δ D V)
    {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    (hmarked : ∀ z ∈ U ∩ V, z ∉ marked C) : ∀ z ∈ U ∩ V,
      ∃ G : ℂ → Mat, AnalyticAt ℂ G z ∧ ∀ᶠ w in 𝓝 z, w.im ≠ 0 →
        A.M κ t o parity w * (B.M κ t o parity w)⁻¹ = G w := by
  intro z hz
  by_cases him : z.im ≠ 0
  · exact ⟨_, A.model_quotient_analyticAt B hκ ht o parity hz.1 hz.2 him,
      Eventually.of_forall fun _ _ => rfl⟩
  · have him0 : z.im = 0 := not_ne_iff.mp him
    have hreal : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him0]
    have hne : (z.re : ℂ) ∉ LimitZero.endSet C.toEnds := by
      intro h
      apply hmarked z hz
      simpa only [hreal] using endSet_subset_marked C h
    obtain ⟨I, hI⟩ := LimitZero.exists_interval_of_not_mem_endSet C.toEnds z.re hne
    have h := A.model_quotient_germ B hκ ht o parity I z.re hI
      (by simpa only [hreal] using hz.1) (by simpa only [hreal] using hz.2)
      (by simpa only [hreal] using hmarked z hz)
    simpa only [hreal] using h

/-- Canonical model transitions, with real values filled in by their analytic limits. -/
noncomputable def modelRatio {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    {U V : Set ℂ} (A : Local P C δ D U) (B : Local P C δ D V)
    (κ t : ℂ) (o : Offset P) (parity : Fin 2) (z : ℂ) : Mat := fun r a =>
  extendFrom {w : ℂ | w.im ≠ 0}
    (fun w => (A.M κ t o parity w * (B.M κ t o parity w)⁻¹) r a) z

theorem Local.modelRatio_holo {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    {U V : Set ℂ} (A : Local P C δ D U) (B : Local P C δ D V)
    {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    (hmarked : ∀ z ∈ U ∩ V, z ∉ marked C) :
    DifferentiableOn ℂ (modelRatio A B κ t o parity) (U ∩ V) := by
  intro z hz
  apply (analyticAt_matrix_of_entries ?_).differentiableAt.differentiableWithinAt
  intro r a
  apply analytic_extend_off_real _ _ z hz
  intro x hx
  obtain ⟨G, hG, he⟩ := A.model_quotient_germs B hκ ht o parity hmarked x hx
  refine ⟨fun w => G w r a, analyticAt_matrix_entry hG r a, ?_⟩
  filter_upwards [he] with w hw
  intro him
  exact congrFun (congrFun (hw him) r) a

theorem Local.modelRatio_eq {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    {U V : Set ℂ} (A : Local P C δ D U) (B : Local P C δ D V)
    {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2)
    {z : ℂ} (hzU : z ∈ U) (hzV : z ∈ V) (him : z.im ≠ 0) :
    modelRatio A B κ t o parity z = A.M κ t o parity z * (B.M κ t o parity z)⁻¹ := by
  ext r a
  apply extendFrom_eq (dense_nonreal z)
  exact (analyticAt_matrix_entry (A.model_quotient_analyticAt B hκ ht o parity hzU hzV him) r a).continuousAt.continuousWithinAt

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
