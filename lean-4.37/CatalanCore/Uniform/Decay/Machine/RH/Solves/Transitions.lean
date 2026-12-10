module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Bounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Restrict the local physical row conditions to a smaller open set. -/
theorem RowOn.mono {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (h : RowOn U p t k v) (hVU : V ⊆ U) : RowOn V p t k v where
  holo := h.holo.mono (fun _ hz => ⟨hVU hz.1, hz.2⟩)
  jump := fun x hx => h.jump x (hVU hx)
  zero := fun hz => h.zero (hVU hz)
  one := fun hz => h.one (hVU hz)
  neg_one := fun hz => h.neg_one (hVU hz)

/-- A global Beta row has the local conditions on every open chart. -/
theorem rowOn_of_isRow {U : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {a : Fin 4 → ℂ}
    {v : ℂ → Fin 4 → ℂ} (h : Beta.IsRow p t k a v) : RowOn U p t k v where
  holo := h.holo.mono (fun _ hz => hz.2)
  jump := fun x _ => h.jump x
  zero := fun _ => h.zero
  one := fun _ => h.one
  neg_one := fun _ => h.neg_one

/-- Every row of an exact frame is itself a local physical row. -/
theorem Local.frame_row {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses} {U : Set ℂ}
    (A : Local P C δ D U) {j : ℕ} (hj : A.start ≤ j) {t k : ℂ} (ht : ‖t‖ = 1)
    (hk : ‖k‖ ≤ Real.exp (-δ * j)) (o : Offset P) (r : Fin 4) :
    RowOn U (Beta.tuple P j o) t k (fun z => A.F j t k o z r) := by
  have h := A.converse j hj t ht k hk U A.open_set (Subset.refl U) o
    (fun _ => Pi.single r 1) (differentiableOn_const _)
  simpa only [Matrix.single_one_vecMul, Matrix.row] using h

/-- Exact chart ratios extend holomorphically across every real point of an overlap. -/
theorem Local.transition_extension {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    {U V : Set ℂ} (A : Local P C δ D U) (B : Local P C δ D V)
    {j : ℕ} (hjA : A.start ≤ j) (hjB : B.start ≤ j) {t k : ℂ} (ht : ‖t‖ = 1)
    (hk : ‖k‖ ≤ Real.exp (-δ * j)) (o : Offset P) :
    ∃ Q : ℂ → Mat, DifferentiableOn ℂ Q (U ∩ V) ∧
      ∀ z ∈ U ∩ V, z.im ≠ 0 → Q z = A.F j t k o z * (B.F j t k o z)⁻¹ := by
  classical
  have hex : ∀ r : Fin 4, ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h (U ∩ V) ∧
      ∀ z ∈ U ∩ V, z.im ≠ 0 → h z = A.F j t k o z r ᵥ* (B.F j t k o z)⁻¹ := by
    intro r
    apply B.exact j hjB t ht k hk (U ∩ V) (A.open_set.inter B.open_set) inter_subset_right o
    exact (A.frame_row hjA ht hk o r).mono inter_subset_left
  choose h hholo heq using hex
  refine ⟨fun z r => h r z, differentiableOn_pi.mpr hholo, ?_⟩
  intro z hz him
  ext r a
  exact congrFun (heq r z hz him) a

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
