module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeGapBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RightExteriorBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExactRows
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExactColumn
@[expose] public section
set_option autoImplicit false
open Filter Topology Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem jump_estimate_proof {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ : ℝ} (hδ : 0 < δ) (D : Lenses) (hD : D.Adapted C δ)
    (I : Fin 9) (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ C.interval I \ {0}) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o : Offset P, ∀ x ∈ K,
      ‖jump C D j t k o I x-model P C j t o I x‖ ≤ A*Real.exp (-c*j) ∧
      (I = 1 ∨ I = 4 ∨ I = 7 → jump C D j t k o I x = model P C j t o I x) := by
  let E : Fin 9 → Prop := fun I =>
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o : Offset P, ∀ x ∈ K,
      ‖jump C D j t k o I x-model P C j t o I x‖ ≤ A*Real.exp (-c*j) ∧
      (I = 1 ∨ I = 4 ∨ I = 7 → jump C D j t k o I x = model P C j t o I x)
  have of_bound (I : Fin 9) (hne : ¬(I = 1 ∨ I = 4 ∨ I = 7))
      (hb : ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 →
        ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) → ∀ o : Offset P, ∀ x ∈ K,
        ‖jump C D j t k o I x-model P C j t o I x‖ ≤ A*Real.exp (-c*j)) : E I := by
    obtain ⟨c,hc,A,hA,hb⟩ := hb
    refine ⟨c,hc,A,hA,Filter.Eventually.of_forall ?_⟩
    intro j t ht k hk o x hx
    exact ⟨hb j t ht k hk o x hx,fun hh => (hne hh).elim⟩
  have of_exact (I : Fin 9)
      (he : ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
        ∀ o : Offset P, ∀ x ∈ K, jump C D j t k o I x = model P C j t o I x) : E I := by
    refine ⟨1,by norm_num,1,by norm_num,Filter.Eventually.of_forall ?_⟩
    intro j t ht k hk o x hx
    have hh := he j t ht k hk o x hx
    refine ⟨?_,fun _ => hh⟩
    rw [hh,sub_self,norm_zero]
    positivity
  change E I
  fin_cases I
  · exact of_bound 0 (by norm_num) (left_exterior_bound hP C hδ D hD K hK (fun x hx => (hKI hx).1))
  · apply of_exact 1
    intro j t ht k hk o x hx
    exact left_band_jump_eq hP C D hD j t k ht o (hKI hx).1
  · apply of_bound 2 (by norm_num)
    obtain ⟨c,hc,A,hA,hb⟩ := saturated_bound hP C D hD K hK (fun x hx => (hKI hx).1)
    exact ⟨c,hc,A,hA,fun j t ht k hk o x hx => hb j t k o x hx⟩
  · apply of_bound 3 (by norm_num)
    obtain ⟨c,hc,A,hA,hb⟩ := free_gap_bound hP C D hD 3 (Or.inl rfl) K hK hKI
    exact ⟨c,hc,A,hA,fun j t ht k hk o x hx => hb j t k o x hx⟩
  · apply of_exact 4
    intro j t ht k hk o x hx
    exact column_band_jump_eq hP C D hD j t k o (hKI hx).1
  · apply of_bound 5 (by norm_num)
    obtain ⟨c,hc,A,hA,hb⟩ := free_gap_bound hP C D hD 5 (Or.inr rfl) K hK hKI
    exact ⟨c,hc,A,hA,fun j t ht k hk o x hx => hb j t k o x hx⟩
  · exact of_bound 6 (by norm_num) (right_exterior_bound hP C hδ D hD 6 (Or.inl rfl) K hK (fun x hx => (hKI hx).1))
  · apply of_exact 7
    intro j t ht k hk o x hx
    exact right_band_jump_eq hP C D hD j t k ht o (hKI hx).1
  · exact of_bound 8 (by norm_num) (right_exterior_bound hP C hδ D hD 8 (Or.inr rfl) K hK (fun x hx => (hKI hx).1))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
