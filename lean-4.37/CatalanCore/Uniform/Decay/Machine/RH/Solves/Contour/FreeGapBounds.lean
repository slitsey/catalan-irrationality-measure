module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeError
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ColumnBounds
@[expose] public section
set_option autoImplicit false
open Filter Topology Matrix Complex Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem free_gap_bound {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) (I : Fin 9) (hI : I = 3 ∨ I = 5)
    (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ C.interval I \ {0}) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P, ∀ x ∈ K,
      ‖jump C D j t k o I x-model P C j t o I x‖ ≤ A*Real.exp (-c*j) := by
  let L : Set ℝ := K ∩ Ici 0
  have hL : IsCompact L := hK.inter_right isClosed_Ici
  have hLI : L ⊆ Ioo (0 : ℝ) C.s₁ ∪ C.interval 5 := by
    intro x hx
    have hxx := (hKI hx.1).1
    have hx0 : x ≠ 0 := by simpa using (hKI hx.1).2
    rcases hI with rfl | rfl
    · exact Or.inl ⟨lt_of_le_of_ne hx.2 hx0.symm,hxx.2⟩
    · exact Or.inr hxx
  obtain ⟨c,hc,A,hA,hbound⟩ := column_gap_bound hP C L hL hLI
  refine ⟨c,hc,4*A,by positivity,?_⟩
  intro j t k o x hx
  rw [free_gap_error C D hD j t k o I hI (hKI hx).1]
  by_cases h0 : 0 ≤ x
  · rw [if_pos h0]
    calc
      _ ≤ 4*‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 3 x))*columnProduct (Beta.tuple P j o) x‖ := norm_single_le _ _ _
      _ ≤ 4*(A*Real.exp (-c*j)) := mul_le_mul_of_nonneg_left (hbound j o x ⟨hx,h0⟩) (by norm_num)
      _ = _ := by ring
  · rw [if_neg h0,norm_zero]
    positivity

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
