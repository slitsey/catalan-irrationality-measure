module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LeftExteriorBound
@[expose] public section
set_option autoImplicit false
open Filter Topology Matrix Complex Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

theorem right_exterior_bound {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (I : Fin 9) (hI : I = 6 ∨ I = 8)
    (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ C.interval I) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 →
      ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) → ∀ o : Offset P, ∀ x ∈ K,
      ‖jump C D j t k o I x-model P C j t o I x‖ ≤ A*Real.exp (-c*j) := by
  have hIall : I = 0 ∨ I = 6 ∨ I = 8 := Or.inr hI
  have hpos : ∀ x ∈ K, 1 < x := by
    intro x hx
    have hh := hKI hx
    rcases hI with rfl | rfl
    · exact hh.1
    · exact lt_trans C.order.2.2.2.2.2.2.1 (lt_trans C.order.2.2.2.2.2.2.2 hh)
  obtain ⟨c,hc,A,hA,hrow⟩ := row_gap_bound hP C I hIall K hK hKI
  obtain ⟨B,hB,hfirst⟩ := right_gap_lens_bound hP C hδ D hD K hK hpos
  obtain ⟨xL,hLu,htrace,hnegative,hclosed⟩ := hD.left_trace
  refine ⟨c,hc,4*(A+A*B),by positivity,?_⟩
  intro j t ht k hk o x hx
  have hxx := hpos x hx
  have hxl : (x : ℂ) ∉ D.left := by
    intro hh
    have hxcb := ((htrace x).mp hh).2
    linarith [C.order.2.2.1]
  let a := rawRowWeight (Beta.tuple P j o) t true x
  let q := Beta.z₂ x^(2*(Beta.tuple P j o).g)
  let v := k*q*a-(q*(if (x : ℂ) ∈ D.left then 1 else if (x : ℂ) ∈ D.right then k else 0))*a
  have h0 : ‖outerSide C j false x 0 0*a*(outerSide C j true x 2 2)⁻¹‖ ≤ A*Real.exp (-c*j) := by
    rw [outer_row_entry]
    exact hrow j t ht true o x hx
  have h1 : ‖outerSide C j false x 1 1*v*(outerSide C j true x 2 2)⁻¹‖ ≤ (A*B)*Real.exp (-c*j) := by
    by_cases hr : (x : ℂ) ∈ D.right
    · have hv : v = 0 := by simp [v,hxl,hr]; ring
      rw [hv,mul_zero,zero_mul,norm_zero]
      positivity
    · have hv : v = q*a*k := by simp [v,hxl,hr]; ring
      rw [hv,exterior_second_norm]
      have hrowx := hrow j t ht true o x hx
      have hf := hfirst j k hk o x hx hr
      have hfactor : ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 0 x))*q‖*‖k‖ ≤ B := by
        simpa only [norm_mul,mul_comm,mul_left_comm,mul_assoc,q] using hf
      calc
        _ = ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x))*a‖ *
          (‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 0 x))*q‖*‖k‖) := by ring
        _ ≤ (A*Real.exp (-c*j))*B := by gcongr
        _ = _ := by ring
  have he := exterior_error C D j t k o I hIall (hKI hx) (Or.inr hxx) a (k*q*a) (raw_jump_right _ _ _ hxx x)
  rw [he]
  have hb := two_single_bound j 0 2 1 2
    (outerSide C j false x 0 0*a*(outerSide C j true x 2 2)⁻¹)
    (outerSide C j false x 1 1*v*(outerSide C j true x 2 2)⁻¹)
    A (A*B) c c hA.le (by positivity) h0 h1
  simpa only [min_self] using hb

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
