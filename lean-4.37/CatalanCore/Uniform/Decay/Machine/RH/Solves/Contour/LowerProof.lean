module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.InverseReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperProof
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def local_reflected {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (hD : D.Adapted C δ) (U : Set ℂ) (A : FrozenLocal P C δ D U)
    (W : Set ℂ) (hW : IsOpen W) (hWl : W ⊆ {z : ℂ | z.im < 0})
    (hWU : ∀ z ∈ W, star z ∈ U) (hWi : W ∉ cobounded ℂ) : Local P C δ D W := by
  let ρ := A.coupling
  apply local_nonreal_limit C δ D W hW (fun z hz => (hWl hz).ne) hWi
    (frozenFrame C (reflectedCoupling ρ))
    (fun j t k o z _ => frozenFrame_unit C _ j t k o z)
    (fun j t k o z hz => (frozenFrame_analyticAt C _ j t k o (hWl hz).ne).differentiableAt.differentiableWithinAt)
  · intro K hK hKW ε hε
    have hKs : IsCompact (star '' K) := hK.image continuous_star
    have hKU : star '' K ⊆ U \ marked C := by
      rintro w ⟨z,hz,rfl⟩
      have hi : 0 < (star z).im := by simpa using neg_pos.mpr (hWl (hKW hz).1)
      exact ⟨hWU z (hKW hz).1,nonreal_not_marked C hi.ne'⟩
    have he := A.chart.limit (star '' K) hKs hKU (ε/64) (by positivity)
    filter_upwards [he] with j hj
    intro t ht k hk o z hz him
    have hi : 0 < (star z).im := by simpa using neg_pos.mpr (hWl (hKW hz).1)
    have hh := hj (star t) (by simpa using ht) (star k) (by simpa using hk) o (star z) (mem_image_of_mem _ hz) hi.ne'
    rw [A.frame_eq,A.model_eq] at hh
    have hr := normalizedFrame_reflection C δ D hD ρ j (star t) (star k) o hi
    simp only [star_star] at hr
    rw [hr]
    exact (reflected_error_bound C j _).trans (by change 64*‖normalizedFrame P C D (frozenFrame C ρ) j (star t) (star k) o (star z)-1‖ ≤ ε; dsimp only [ρ,normalizedFrame]; nlinarith [hh])
  · intro K hK hKW ε hε
    have hKs : IsCompact (star '' K) := hK.image continuous_star
    have hKU : star '' K ⊆ U \ marked C := by
      rintro w ⟨z,hz,rfl⟩
      have hi : 0 < (star z).im := by simpa using neg_pos.mpr (hWl (hKW hz).1)
      exact ⟨hWU z (hKW hz).1,nonreal_not_marked C hi.ne'⟩
    have he := A.chart.inverse_limit (star '' K) hKs hKU (ε/64) (by positivity)
    filter_upwards [he] with j hj
    intro t ht k hk o z hz him
    have hi : 0 < (star z).im := by simpa using neg_pos.mpr (hWl (hKW hz).1)
    have hh := hj (star t) (by simpa using ht) (star k) (by simpa using hk) o (star z) (mem_image_of_mem _ hz) hi.ne'
    rw [A.frame_eq,A.model_eq] at hh
    simp only [inv_one] at hh
    have hr := normalizedFrame_inverse_reflection C δ D hD ρ j (star t) (star k) o hi
    simp only [star_star] at hr
    rw [hr]
    exact (reflected_error_bound C j _).trans (by change 64*‖(normalizedFrame P C D (frozenFrame C ρ) j (star t) (star k) o (star z))⁻¹-1‖ ≤ ε; dsimp only [ρ,normalizedFrame]; nlinarith [hh])

theorem lower_contour_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : z.im < 0) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (Local P C δ D U) := by
  have hs : 0 < (star z).im := by simpa using neg_pos.mpr hz
  obtain ⟨U,hzU,⟨A⟩⟩ := upper_frozen_contour_chart hP C hδ D hD (star z) hs
  have hn : {w : ℂ | w.im < 0 ∧ star w ∈ U} ∈ 𝓝 z := by
    exact inter_mem ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz)
      ((A.chart.open_set.preimage continuous_star).mem_nhds hzU)
  obtain ⟨W,hzW,hW,hsub,hWi⟩ := bounded_ball_subset hn
  exact ⟨W,hzW,⟨local_reflected C δ D hD U A W hW (fun w hw => (hsub hw).1)
    (fun w hw => (hsub hw).2) hWi⟩⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
