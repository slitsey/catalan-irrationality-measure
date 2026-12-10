module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Constancy
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.AnalyticFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem row_gap_exterior {P : Parameters} (C : Curve P) {I : Fin 9}
    (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ} (hx : x ∈ C.interval I) : x < -1 ∨ 1 < x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
  rcases hI with rfl | rfl | rfl
  · left; change x < C.uL at hx; linarith
  · right; exact hx.1
  · right; change C.m₂ < x at hx; linarith

/-- The first row residual decays uniformly on every compact real row gap. -/
theorem row_gap_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    (I : Fin 9) (hI : I = 0 ∨ I = 6 ∨ I = 8) (K : Set ℝ) (hK : IsCompact K)
    (hKI : K ⊆ C.interval I) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 →
      ∀ right : Bool, ∀ o : Offset P, ∀ x ∈ K,
      ‖Complex.exp ((P.n0*j : ℝ) * (star (C.g 0 x)-C.g 2 x)) *
        rawRowWeight (Beta.tuple P j o) t right x‖ ≤ A * Real.exp (-c*j) := by
  classical
  have hordinary (x : ℝ) (hx : x ∈ K) : x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 :=
    ordinary_of_exterior (row_gap_exterior C hI (hKI hx))
  have hcont : ContinuousOn C.rowPhase K := fun x hx =>
    (C.continuousAt_rowPhase (hordinary x hx).1 (hordinary x hx).2.1 (hordinary x hx).2.2).continuousWithinAt
  have hneg : ∀ x ∈ K, C.rowPhase x < 0 := by
    intro x hx
    apply (C.real_signs hP).2.1 x
    rcases hI with rfl | rfl | rfl
    · exact Or.inl (Or.inl (hKI hx))
    · exact Or.inl (Or.inr (hKI hx))
    · exact Or.inr (hKI hx)
  obtain ⟨d,hd,hmargin⟩ := uniform_negative hK hcont hneg
  have hfactor : ∀ o : Offset P, ContinuousOn (fun x : ℝ => offsetRow P o 0 x / Beta.sq x) K := by
    intro o x hx
    obtain ⟨hm,h0,h1⟩ := hordinary x hx
    have h0C : (x : ℂ) ≠ 0 := by exact_mod_cast h0
    have h1C : (x : ℂ) ≠ 1 := by exact_mod_cast h1
    have hs0 : Beta.sq (x : ℂ) ≠ 0 := by
      rw [← Beta.sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp)]
      exact Beta.sqUpper_ne_zero (by exact_mod_cast hm) h1C
    have hF := (Weights.offsetRow_analytic_ne P o 0 x (row_gap_exterior C hI (hKI hx)) h0C h1C).1.div
      (Weights.sq_analyticAt_real x (row_gap_exterior C hI (hKI hx))) hs0
    exact (hF.continuousAt.comp (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B,hB,hBb⟩ := finite_bound hK (fun o x => offsetRow P o 0 x / Beta.sq x) hfactor
  have hn0 : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  refine ⟨P.n0*d,mul_pos hn0 hd,Real.pi*B,mul_pos Real.pi_pos hB,?_⟩
  intro j t ht right o x hx
  obtain ⟨hm,h0,h1⟩ := hordinary x hx
  rw [normalized_row_weight_norm hP C j t right o h0 h1]
  have htB : ‖(if right then t/2 else 1 : ℂ)‖ ≤ 1 := by cases right <;> simp [norm_div,ht] <;> norm_num
  have hM : ‖-(Real.pi*Complex.I) * (if right then t/2 else 1) / Beta.sq x * offsetRow P o 0 x‖ ≤ Real.pi*B := by
    have he : ‖-(Real.pi*Complex.I) * (if right then t/2 else 1) / Beta.sq x * offsetRow P o 0 x‖ =
        Real.pi * ‖(if right then t/2 else 1 : ℂ)‖ * ‖offsetRow P o 0 x / Beta.sq x‖ := by
      cases right <;> simp [norm_mul,norm_div,ht,Real.norm_eq_abs,abs_of_pos Real.pi_pos] <;> ring
    rw [he]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left htB Real.pi_pos.le) (hBb o x hx)
      (norm_nonneg _) (by positivity : 0 ≤ Real.pi * 1)
    simpa using hh
  have hE : Real.exp ((P.n0*j : ℝ)*C.rowPhase x) ≤ Real.exp (-(P.n0*d)*j) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hmargin x hx) (show (0 : ℝ) ≤ P.n0*j by positivity)
    convert hh using 1 <;> push_cast <;> ring
  exact mul_le_mul hM hE (Real.exp_pos _).le (mul_pos Real.pi_pos hB).le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

