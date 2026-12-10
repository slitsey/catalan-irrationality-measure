module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorError
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorLensBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GapBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExponentialBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowNormalization
@[expose] public section
set_option autoImplicit false
open Filter Topology Matrix Complex Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

theorem left_exterior_bound {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ C.interval 0) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 →
      ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) → ∀ o : Offset P, ∀ x ∈ K,
      ‖jump C D j t k o 0 x-model P C j t o 0 x‖ ≤ A*Real.exp (-c*j) := by
  obtain ⟨c,hc,A,hA,hrow⟩ := row_gap_bound hP C 0 (Or.inl rfl) K hK hKI
  obtain ⟨B,hB,hfirst⟩ := left_gap_lens_bound hP C D hD K hK hKI
  refine ⟨c,hc,4*(A+2*A*B),by positivity,?_⟩
  intro j t ht k hk o x hx
  have hxx : x < -1 := lt_trans (hKI hx) C.order.1
  have hk1 : ‖k‖ ≤ 1 := hk.trans (Real.exp_le_one_iff.mpr (by have hj := Nat.cast_nonneg (α := ℝ) j; nlinarith))
  let a := rawRowWeight (Beta.tuple P j o) t false x
  let q := Beta.z₂ x^(2*(Beta.tuple P j o).g)
  let v := q*a-(q*(if (x : ℂ) ∈ D.left then 1 else if (x : ℂ) ∈ D.right then k else 0))*a
  have h0 : ‖outerSide C j false x 0 0*a*(outerSide C j true x 2 2)⁻¹‖ ≤ A*Real.exp (-c*j) := by
    rw [outer_row_entry]
    exact hrow j t ht false o x hx
  have h1 : ‖outerSide C j false x 1 1*v*(outerSide C j true x 2 2)⁻¹‖ ≤ (2*A*B)*Real.exp (-c*j) := by
    by_cases hl : (x : ℂ) ∈ D.left
    · have hv : v = 0 := by simp [v,hl]
      rw [hv,mul_zero,zero_mul,norm_zero]
      positivity
    · let α : ℂ := if (x : ℂ) ∈ D.right then 1-k else 1
      have hv : v = q*a*α := by
        dsimp only [v,α]
        by_cases hr : (x : ℂ) ∈ D.right <;> simp [hl,hr] <;> ring
      have hα : ‖α‖ ≤ 2 := by
        dsimp only [α]
        split_ifs
        · exact (norm_sub_le 1 k).trans (by simp only [norm_one]; linarith)
        · norm_num
      rw [hv,exterior_second_norm]
      have hr := hrow j t ht false o x hx
      have hf := hfirst j o x hx hl
      calc
        _ ≤ (A*Real.exp (-c*j))*B*2 := by gcongr
        _ = _ := by ring
  have he := exterior_error C D j t k o 0 (Or.inl rfl) (hKI hx) (Or.inl hxx) a (q*a) (raw_jump_left _ _ _ hxx x)
  rw [he]
  have hb := two_single_bound j 0 2 1 2
    (outerSide C j false x 0 0*a*(outerSide C j true x 2 2)⁻¹)
    (outerSide C j false x 1 1*v*(outerSide C j true x 2 2)⁻¹)
    A (2*A*B) c c hA.le (by positivity) h0 h1
  simpa only [min_self] using hb

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

