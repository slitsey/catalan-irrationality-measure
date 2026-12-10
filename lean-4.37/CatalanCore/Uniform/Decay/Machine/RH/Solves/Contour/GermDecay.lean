module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OpeningBounds
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

/-- A strict real-part margin controls analytic exponential powers uniformly on a compact set. -/
theorem compact_exp_power_bound {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {K : Set α} (hK : IsCompact K) (n : ℝ) (u r : α → ℂ) (a : ι → α → ℂ)
    (hu : ContinuousOn u K) (hr : ContinuousOn r K) (hr0 : ∀ z ∈ K, r z ≠ 0)
    (ha : ∀ i, ContinuousOn (a i) K)
    (hneg : ∀ z ∈ K, n*(u z).re+Real.log ‖r z‖ < 0) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ i z, z ∈ K →
      ‖Complex.exp (((n*j : ℝ) : ℂ)*u z)*(r z)^j*a i z‖ ≤ A*Real.exp (-c*j) := by
  have hc : ContinuousOn (fun z => n*(u z).re+Real.log ‖r z‖) K :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hu)).add
      (hr.norm.log (fun z hz => norm_ne_zero_iff.mpr (hr0 z hz)))
  obtain ⟨c,hc,hmargin⟩ := Seams.uniform_negative hK hc hneg
  obtain ⟨A,hA,hbound⟩ := Seams.finite_bound hK a ha
  refine ⟨c,hc,A,hA,?_⟩
  intro j i z hz
  have he : ‖Complex.exp (((n*j : ℝ) : ℂ)*u z)‖*‖r z‖^j =
      Real.exp ((j : ℝ)*(n*(u z).re+Real.log ‖r z‖)) := by
    rw [Complex.norm_exp]
    calc
      _ = Real.exp ((((n*j : ℝ) : ℂ)*u z).re)*(Real.exp (Real.log ‖r z‖))^j := by rw [Real.exp_log (norm_pos_iff.mpr (hr0 z hz))]
      _ = Real.exp ((((n*j : ℝ) : ℂ)*u z).re)*Real.exp ((j : ℝ)*Real.log ‖r z‖) := by rw [Real.exp_natCast_mul]
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        ring
  rw [norm_mul,norm_mul,norm_pow,he]
  calc
    _ ≤ Real.exp ((j : ℝ)*(n*(u z).re+Real.log ‖r z‖))*A :=
      mul_le_mul_of_nonneg_left (hbound i z hz) (Real.exp_nonneg _)
    _ ≤ Real.exp (-c*j)*A := by
      apply mul_le_mul_of_nonneg_right _ hA.le
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hmargin z hz) (Nat.cast_nonneg (α := ℝ) j)]
    _ = _ := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
