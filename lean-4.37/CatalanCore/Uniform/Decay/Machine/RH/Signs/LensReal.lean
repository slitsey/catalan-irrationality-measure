module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Fields
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Slit
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Column
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Real

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex
open CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

theorem lensPhase_eq_real_diff {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    C.lensPhase x = (C.g 1 x - C.g 0 x).re := by
  simp only [lensPhase, Beta.log_norm_z₂_eq_zero hx, mul_zero, add_zero]

theorem continuousOn_real_lensPhase :
    ContinuousOn (fun x : ℝ => C.lensPhase x) (Icc (-1 : ℝ) 1) := by
  have hc : Continuous (fun x : ℝ => (C.g 1 x - C.g 0 x).re) :=
    Complex.continuous_re.comp ((C.continuous_real_g 1).sub (C.continuous_real_g 0))
  exact hc.continuousOn.congr (fun x hx => C.lensPhase_eq_real_diff hx)

/-- The real lens derivative has no logarithmic field inside the slit. -/
theorem hasDerivAt_real_lensPhase {I : Fin 9} {x : ℝ} (hI : x ∈ C.interval I)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    HasDerivAt (fun t : ℝ => C.lensPhase t) ((C.y 1 x).re - (C.y 0 x).re) x := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((C.hasDerivAt_real_g hI (ne_of_gt hx.1) hx0 (ne_of_lt hx.2) 1).sub
      (C.hasDerivAt_real_g hI (ne_of_gt hx.1) hx0 (ne_of_lt hx.2) 0))
  have hcorr (a : ℝ) : ((a : ℂ) / Beta.sq x).re = 0 := by
    simp [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Beta.sq_re_eq_zero hx]
  have hg : HasDerivAt (fun t : ℝ => (C.g 1 t - C.g 0 t).re)
      ((C.y 1 x).re - (C.y 0 x).re) x := by
    convert hd using 1
    · rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.reCLM_apply,
        Complex.add_re, Complex.sub_re, Complex.neg_re, hcorr]
      ring
  apply hg.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact C.lensPhase_eq_real_diff ⟨le_of_lt ht.1, le_of_lt ht.2⟩

/-- A segment of the free slit has constant lens phase. -/
theorem lensPhase_eq_on_Icc {a b : ℝ}
    (hslit : Icc a b ⊆ Icc (-1 : ℝ) 1)
    (hseg : ∀ t ∈ Ioo a b, t ≠ 0 ∧ ∃ I : Fin 9, t ∈ C.interval I ∧
      (I = 3 ∨ I = 4 ∨ I = 5)) :
    ∀ t ∈ Icc a b, C.lensPhase t = C.lensPhase a := by
  apply eq_on_Icc_of_hasDerivAt_zero (C.continuousOn_real_lensPhase.mono hslit)
  intro t ht
  obtain ⟨ht0, I, hI, hswap⟩ := hseg t ht
  have hsl : t ∈ Ioo (-1 : ℝ) 1 := by
    have ha := hslit (left_mem_Icc.mpr (le_of_lt (lt_trans ht.1 ht.2)))
    have hb := hslit (right_mem_Icc.mpr (le_of_lt (lt_trans ht.1 ht.2)))
    exact ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
  have hy := congrArg Complex.re (C.y_real I t hI ht0 0).2
  have he : (C.y 0 t).re = (C.y 1 t).re := by
    rcases hswap with rfl | rfl | rfl <;> simpa [Ends.sheet, Equiv.swap_apply_def] using hy
  simpa only [he, sub_self] using C.hasDerivAt_real_lensPhase hI hsl ht0

/-- The free slit, including all its ends, has zero lens phase. -/
theorem lensPhase_eq_zero_on_free : ∀ x ∈ Icc C.cb 1, C.lensPhase x = 0 := by
  have ho := C.order
  have hcb : C.lensPhase C.cb = 0 := by
    rw [C.lensPhase_eq_real_diff ⟨le_of_lt ho.2.1, by linarith [ho.2.2.1]⟩]
    have h := C.g_cb
    simp only [Complex.sub_re] at h ⊢
    linarith
  have hc₀ := C.lensPhase_eq_on_Icc (a := C.cb) (b := 0)
    (by intro t ht; constructor <;> linarith [ht.1, ht.2, ho.2.1]) (by
      intro t ht
      refine ⟨ne_of_lt ht.2, 3, ?_, Or.inl rfl⟩
      simpa [Ends.interval] using And.intro ht.1 (lt_trans ht.2 ho.2.2.2.1))
  have hz₀ : C.lensPhase (0 : ℝ) = 0 := (hc₀ 0 ⟨le_of_lt ho.2.2.1, le_rfl⟩).trans hcb
  have hc₁ := C.lensPhase_eq_on_Icc (a := 0) (b := C.s₁)
    (by intro t ht; constructor <;> linarith [ht.1, ht.2, ho.2.2.2.2.1, ho.2.2.2.2.2.1]) (by
      intro t ht
      refine ⟨ne_of_gt ht.1, 3, ?_, Or.inl rfl⟩
      simpa [Ends.interval] using And.intro (lt_trans ho.2.2.1 ht.1) ht.2)
  have hz₁ : C.lensPhase C.s₁ = 0 := (hc₁ C.s₁ ⟨le_of_lt ho.2.2.2.1, le_rfl⟩).trans hz₀
  have hc₂ := C.lensPhase_eq_on_Icc (a := C.s₁) (b := C.s₂)
    (by intro t ht; constructor <;> linarith [ht.1, ht.2, ho.2.2.2.1, ho.2.2.2.2.2.1]) (by
      intro t ht
      refine ⟨ne_of_gt (lt_trans ho.2.2.2.1 ht.1), 4, ?_, Or.inr (Or.inl rfl)⟩
      simpa [Ends.interval] using ht)
  have hz₂ : C.lensPhase C.s₂ = 0 := (hc₂ C.s₂ ⟨le_of_lt ho.2.2.2.2.1, le_rfl⟩).trans hz₁
  have hc₃ := C.lensPhase_eq_on_Icc (a := C.s₂) (b := 1)
    (by intro t ht; constructor <;> linarith [ht.1, ht.2, ho.2.2.2.1, ho.2.2.2.2.1]) (by
      intro t ht
      refine ⟨ne_of_gt (lt_trans (lt_trans ho.2.2.2.1 ho.2.2.2.2.1) ht.1), 5, ?_, Or.inr (Or.inr rfl)⟩
      simpa [Ends.interval] using ht)
  intro x hx
  by_cases hx₀ : x ≤ 0
  · exact (hc₀ x ⟨hx.1, hx₀⟩).trans hcb
  by_cases hx₁ : x ≤ C.s₁
  · exact (hc₁ x ⟨le_of_not_ge hx₀, hx₁⟩).trans hz₀
  by_cases hx₂ : x ≤ C.s₂
  · exact (hc₂ x ⟨le_of_not_ge hx₁, hx₂⟩).trans hz₁
  · exact (hc₃ x ⟨le_of_not_ge hx₂, hx.2⟩).trans hz₂

/-- The saturated slit has strictly positive lens phase, including its hard end. -/
theorem lensPhase_pos_on_saturated : ∀ x ∈ Ico (-1 : ℝ) C.cb, 0 < C.lensPhase x := by
  have ho := C.order
  have hz : C.lensPhase C.cb = 0 := C.lensPhase_eq_zero_on_free C.cb ⟨le_rfl, by linarith [ho.2.2.1]⟩
  have hmono : StrictAntiOn (fun x : ℝ => C.lensPhase x) (Icc (-1 : ℝ) C.cb) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (-1) C.cb)
    · exact C.continuousOn_real_lensPhase.mono (by intro t ht; exact ⟨ht.1, by linarith [ht.2, ho.2.2.1]⟩)
    · intro t ht
      rw [interior_Icc] at ht
      have hti : t ∈ C.interval 2 := by simpa [Ends.interval] using ht
      rw [(C.hasDerivAt_real_lensPhase hti ⟨ht.1, by linarith [ht.2, ho.2.2.1]⟩
        (ne_of_lt (lt_trans ht.2 ho.2.2.1))).deriv]
      exact sub_neg.mpr (C.saturated t hti)
  intro x hx
  have hlt := hmono ⟨hx.1, le_of_lt hx.2⟩ ⟨le_of_lt ho.2.1, le_rfl⟩ hx.2
  simpa only [hz] using hlt

end Curve
end CatalanCore.Uniform.Decay.Machine.RH

