module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Vertical
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Fields

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Complex CatalanMeasure.Parametric

/-- Cancellation of the prescribed poles makes every g differential regular at zero. -/
theorem zero_phase_differential {P : Parameters} (C : Curve P) :
    ∃ A : Fin 4 → ℂ → ℂ, (∀ k, AnalyticAt ℂ (A k) 0) ∧
      ∀ k, ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → HasDerivAt (C.g k) (A k z) z := by
  obtain ⟨a₀, ha₀, he₀⟩ := C.end_zero.1
  obtain ⟨a₁, ha₁, he₁⟩ := C.end_zero.2.1
  obtain ⟨a₂, ha₂, he₂⟩ := C.end_zero.2.2.1
  obtain ⟨a₃, ha₃, he₃⟩ := C.end_zero.2.2.2
  let N : ℝ := (P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0
  let A : Fin 4 → ℂ → ℂ := fun k z =>
    ![a₀ z + (P.g0 / P.n0 : ℝ) / Beta.sqUpper z - (P.h0 / P.n0 : ℝ) / (z - 1),
      a₁ z - (P.g0 / P.n0 : ℝ) / Beta.sqUpper z - (P.h0 / P.n0 : ℝ) / (z - 1),
      a₂ z, a₃ z + (P.q0 / P.n0 : ℝ) / (z - 1)] k
  have hs : AnalyticAt ℂ Beta.sqUpper 0 := Beta.analyticAt_sqUpper_real (by norm_num) (by norm_num)
  have hsn : Beta.sqUpper 0 ≠ 0 := Beta.sqUpper_ne_zero (by norm_num) (by norm_num)
  have hg : AnalyticAt ℂ (fun z : ℂ => (P.g0 / P.n0 : ℝ) / Beta.sqUpper z) 0 :=
    analyticAt_const.mul (hs.inv hsn)
  have hh (c : ℝ) : AnalyticAt ℂ (fun z : ℂ => (c : ℂ) / (z - 1)) 0 :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (by norm_num))
  refine ⟨A, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact (ha₀.add hg).sub (hh _)
    · exact (ha₁.sub hg).sub (hh _)
    · exact ha₂
    · exact ha₃.add (hh _)
  · have he₀' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → 0 ≤ z.im →
        C.y 0 z = (-N : ℝ) / z + a₀ z := by
      simpa only [nhdsWithin, Filter.eventually_inf_principal, mem_compl_iff, mem_singleton_iff,
        ofReal_zero, sub_zero, N, neg_div] using he₀
    have he₁' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → 0 ≤ z.im →
        C.y 1 z = (-N : ℝ) / z + a₁ z := by
      simpa only [nhdsWithin, Filter.eventually_inf_principal, mem_compl_iff, mem_singleton_iff,
        ofReal_zero, sub_zero, N, neg_div] using he₁
    have he₂' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → 0 ≤ z.im → C.y 2 z = a₂ z := by
      simpa only [nhdsWithin, Filter.eventually_inf_principal, mem_compl_iff, mem_singleton_iff,
        ofReal_zero, sub_zero, zero_div, zero_add] using he₂
    have he₃' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → 0 ≤ z.im →
        C.y 3 z = ((-P.b0 / P.n0 : ℝ) : ℂ) / z + a₃ z := by
      simpa only [nhdsWithin, Filter.eventually_inf_principal, mem_compl_iff, mem_singleton_iff,
        ofReal_zero, sub_zero] using he₃
    intro k
    filter_upwards [he₀', he₁', he₂', he₃'] with z hz₀ hz₁ hz₂ hz₃ him
    have hzne : z ≠ 0 := by intro h; simpa [h] using him
    have hsq := Beta.sqUpper_eq_sq him.le
    fin_cases k
    · have hd := C.g_deriv 0 z him
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hd
      rw [hz₀ hzne him.le, ← hsq] at hd
      convert hd using 1 <;> dsimp [A, N, Matrix.vecHead, Matrix.vecTail] <;> push_cast <;> ring
    · have hd := C.g_deriv 1 z him
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hd
      rw [hz₁ hzne him.le, ← hsq] at hd
      convert hd using 1 <;> dsimp [A, N, Matrix.vecHead, Matrix.vecTail] <;> push_cast <;> ring
    · have hd := C.g_deriv 2 z him
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hd
      rw [hz₂ hzne him.le] at hd
      convert hd using 1 <;> dsimp [A, N, Matrix.vecHead, Matrix.vecTail] <;> simp
    · have hd := C.g_deriv 3 z him
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hd
      rw [hz₃ hzne him.le] at hd
      convert hd using 1 <;> dsimp [A, N, Matrix.vecHead, Matrix.vecTail] <;> push_cast <;> ring

/-- Each phase has an analytic germ through zero with its given continuous upper trace. -/
theorem zero_phase_extension {P : Parameters} (C : Curve P) (k : Fin 4) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → C.g k z = G z := by
  obtain ⟨A, hA, hD⟩ := zero_phase_differential C
  have hfc : ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im →
      ContinuousWithinAt (C.g k) {v | 0 ≤ v.im} z :=
    Eventually.of_forall fun z hz => C.g_cont k z hz
  obtain ⟨G, hG, _, heq⟩ := exists_analytic_upper_extension (e := 0) (hA k) hfc (hD k)
  exact ⟨G, hG, heq⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
