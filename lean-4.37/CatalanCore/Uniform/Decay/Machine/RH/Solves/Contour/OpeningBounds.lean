module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OpeningContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Bounds
@[expose] public section
set_option autoImplicit false
open Filter Topology Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
open Seams

theorem row_opening_bound {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hmeet : MeetAt (1/2) e (C.y 0) (C.y 2))
    (hbase : C.rowPhase e = 0) (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, 0 < z.im)
    (hpos : ∀ z ∈ K, 0 < bandPhase C 0 2 e z) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 →
      ∀ right : Bool, ∀ o : Offset P, ∀ z ∈ K,
      ‖Complex.exp ((P.n0*j : ℝ)*(C.g 2 z-C.g 0 z))*(rawRowWeight (Beta.tuple P j o) t right z)⁻¹‖ ≤ A*Real.exp (-c*j) := by
  have hcont : ContinuousOn (fun z => -bandPhase C 0 2 e z) K := by
    intro z hz
    exact (row_band_phase_continuousAt hP C e he0 he1 hmeet hbase (hKU z hz)).neg.continuousWithinAt
  obtain ⟨d,hd,hmargin⟩ := uniform_negative hK hcont (fun z hz => neg_neg_of_pos (hpos z hz))
  obtain ⟨A,hA,hAb⟩ := finite_bound hK
    (fun p : Offset P × Bool => fun z => (rowPrefactor P p.1 p.2 1 z)⁻¹)
    (fun p z hz => (inverse_rowPrefactor_continuousAt P p.1 p.2 (ne_of_gt (hKU z hz))).continuousWithinAt)
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  refine ⟨P.n0*d,mul_pos hn hd,A,hA,?_⟩
  intro j t ht right o z hz
  rw [opening_row_norm hP C e he0 he1 hmeet hbase j o right t (hKU z hz),rowPrefactor_norm P o right t z ht]
  apply mul_le_mul (hAb (o,right) z hz) _ (Real.exp_pos _).le hA.le
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left (hmargin z hz) (show (0 : ℝ) ≤ P.n0*j by positivity)
  convert hm using 1 <;> ring

theorem column_opening_bound {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he : e ∈ Ioo (0 : ℝ) 1) (hmeet : MeetAt (1/2) e (C.y 2) (C.y 3))
    (hbase : C.colPhase e = 0) (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, 0 < z.im)
    (hpos : ∀ z ∈ K, 0 < bandPhase C 2 3 e z) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ o : Offset P, ∀ z ∈ K,
      ‖Complex.exp ((P.n0*j : ℝ)*(C.g 3 z-C.g 2 z))*(columnProduct (Beta.tuple P j o) z)⁻¹‖ ≤ A*Real.exp (-c*j) := by
  have hcont : ContinuousOn (fun z => -bandPhase C 2 3 e z) K := by
    intro z hz
    exact (column_band_phase_continuousAt hP C e he hmeet hbase (hKU z hz)).neg.continuousWithinAt
  obtain ⟨d,hd,hmargin⟩ := uniform_negative hK hcont (fun z hz => neg_neg_of_pos (hpos z hz))
  obtain ⟨A,hA,hAb⟩ := finite_bound hK
    (fun o : Offset P => fun z => (offsetColumn P o z)⁻¹)
    (fun o z hz => (inverse_offsetColumn_continuousAt P o (ne_of_gt (hKU z hz))).continuousWithinAt)
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  refine ⟨P.n0*d,mul_pos hn hd,A,hA,?_⟩
  intro j o z hz
  rw [opening_column_norm hP C e he hmeet hbase j o (hKU z hz)]
  apply mul_le_mul (hAb o z hz) _ (Real.exp_pos _).le hA.le
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left (hmargin z hz) (show (0 : ℝ) ≤ P.n0*j by positivity)
  convert hm using 1 <;> ring

theorem exponential_eventually_small {c A ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, A*Real.exp (-c*j) ≤ ε := by
  have hlin : Tendsto (fun j : ℕ => c*(j : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_natCast_atTop_atTop
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hA : Tendsto (fun j : ℕ => A*Real.exp (-c*j)) atTop (𝓝 0) := by
    simpa only [neg_mul,mul_zero,Function.comp_def] using tendsto_const_nhds.mul he
  exact (hA.eventually (Iio_mem_nhds hε)).mono (fun _ h => h.le)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

