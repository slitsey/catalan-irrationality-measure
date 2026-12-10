module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Harmonic
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem first_lens_offset_bound (P : Parameters) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ {z : ℂ | 0 ≤ z.im}) :
    ∃ A > (0 : ℝ), ∀ o : Offset P, ∀ z ∈ K, ‖Beta.z₂ z ^ (2*(offset P o).g)‖ ≤ A := by
  apply finite_bound hK
  intro o
  exact (Solves.continuousOn_z₂_upper.mono hKU).zpow₀ _ (fun z _ => Or.inl (Beta.z₂_ne_zero z))

/-- A negative first-lens phase gives one uniform rate on every upper compact set. -/
theorem first_lens_negative_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {z : ℂ | 0 ≤ z.im})
    (hneg : ∀ z ∈ K, C.lensPhase z < 0) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ o : Offset P, ∀ z ∈ K,
      ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 z)-C.g 0 z)) *
        Beta.z₂ z ^ (2*(Beta.tuple P j o).g)‖ ≤ A * Real.exp (-c*j) := by
  obtain ⟨d,hd,hmargin⟩ := uniform_negative hK (C.continuousOn_lensPhase.mono hKU) hneg
  obtain ⟨A,hA,hAb⟩ := first_lens_offset_bound P hK hKU
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  refine ⟨P.n0*d,mul_pos hn hd,A,hA,?_⟩
  intro j o z hz
  rw [normalized_first_lens_norm hP C j o z]
  apply mul_le_mul (hAb o z hz) _ (Real.exp_pos _).le hA.le
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left (hmargin z hz) (show (0 : ℝ) ≤ P.n0*j by positivity)
  convert hh using 1 <;> push_cast <;> ring

/-- The suppressed right coupling pays for every first-lens phase below delta/(2 n0). -/
theorem first_lens_suppressed_bound {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ : ℝ} (hδ : 0 < δ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {z : ℂ | 0 ≤ z.im})
    (hphase : ∀ z ∈ K, C.lensPhase z ≤ δ/(2*P.n0)) :
    ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o : Offset P, ∀ z ∈ K,
      ‖k * (Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 z)-C.g 0 z)) *
        Beta.z₂ z ^ (2*(Beta.tuple P j o).g))‖ ≤ A * Real.exp (-(δ/2)*j) := by
  obtain ⟨A,hA,hAb⟩ := first_lens_offset_bound P hK hKU
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hP.1)
  refine ⟨A,hA,?_⟩
  intro j k hk o z hz
  rw [norm_mul,normalized_first_lens_norm hP C j o z]
  have he : Real.exp ((P.n0*j : ℝ)*C.lensPhase z) ≤ Real.exp ((δ/2)*j) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hphase z hz) (show (0 : ℝ) ≤ P.n0*j by positivity)
    convert hh using 1 <;> push_cast <;> field_simp [hn] <;> ring
  calc
    _ ≤ Real.exp (-δ*j) * (A * Real.exp ((δ/2)*j)) :=
      mul_le_mul hk (mul_le_mul (hAb o z hz) he (Real.exp_pos _).le hA.le)
        (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 1; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

