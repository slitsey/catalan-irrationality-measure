module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.AnalyticFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- The column residual decays uniformly on every compact piece of its two gaps. -/
theorem column_gap_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ Ioo (0 : ℝ) C.s₁ ∪ C.interval 5) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ o : Offset P, ∀ x ∈ K,
      ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 3 x)) *
        columnProduct (Beta.tuple P j o) x‖ ≤ A * Real.exp (-c*j) := by
  have hinner (x : ℝ) (hx : x ∈ K) : x ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
    rcases hKI hx with hx | hx
    · exact ⟨hx.1,by linarith [hx.2]⟩
    · change C.s₂ < x ∧ x < 1 at hx
      exact ⟨by linarith [hx.1],hx.2⟩
  have hcont : ContinuousOn C.colPhase K := fun x hx => (C.continuousAt_colPhase (hinner x hx)).continuousWithinAt
  obtain ⟨d,hd,hmargin⟩ := uniform_negative hK hcont (fun x hx => (C.real_signs hP).2.2.2.1 x (hKI hx))
  have hfactor : ∀ o : Offset P, ContinuousOn (fun x : ℝ => offsetColumn P o x) K := by
    intro o x hx
    obtain ⟨hx0,hx1⟩ := hinner x hx
    have h0C : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
    have h1C : (x : ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt hx1)
    exact ((Weights.offsetColumn_analytic_ne P o h0C h1C).1.continuousAt.comp
      (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨A,hA,hAb⟩ := finite_bound hK (fun o x => offsetColumn P o x) hfactor
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  refine ⟨P.n0*d,mul_pos hn hd,A,hA,?_⟩
  intro j o x hx
  rw [normalized_column_weight_norm hP C j o (hinner x hx).1 (hinner x hx).2]
  apply mul_le_mul (hAb o x hx) _ (Real.exp_pos _).le hA.le
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left (hmargin x hx) (show (0 : ℝ) ≤ P.n0*j by positivity)
  convert hh using 1 <;> push_cast <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

