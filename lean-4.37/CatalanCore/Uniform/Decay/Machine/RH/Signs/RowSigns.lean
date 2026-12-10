module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Row

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex
open CatalanMeasure.Parametric

theorem ordinary_of_exterior {x : ℝ} (hx : x < -1 ∨ 1 < x) :
    x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 := by
  rcases hx with hx | hx <;> exact ⟨by linarith, by linarith, by linarith⟩

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- Constancy of a row phase on a segment whose interior is a row band. -/
theorem rowPhase_eq_on_Icc (hP : Admissible P) {I : Fin 9} (hband : I = 1 ∨ I = 7)
    {a b : ℝ} (hext : ∀ t ∈ Icc a b, t < -1 ∨ 1 < t)
    (hseg : Ioo a b ⊆ C.interval I) : ∀ t ∈ Icc a b, C.rowPhase t = C.rowPhase a := by
  apply eq_on_Icc_of_hasDerivAt_zero
  · intro t ht
    obtain ⟨hm, hzero, hp⟩ := ordinary_of_exterior (hext t ht)
    exact (C.continuousAt_rowPhase hm hzero hp).continuousWithinAt
  · intro t ht
    obtain ⟨hm, hzero, hp⟩ := ordinary_of_exterior (hext t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have hy := congrArg Complex.re (C.y_real I t (hseg ht) hzero 0).2
    have he : (C.y 0 t).re = (C.y 2 t).re := by
      rcases hband with rfl | rfl <;> simpa [Ends.sheet, Equiv.swap_apply_def] using hy
    simpa only [he, sub_self] using C.hasDerivAt_rowPhase hP (hseg ht) hm hzero hp

/-- Ordered sheets give strict monotonicity with either orientation. -/
theorem rowPhase_strictMonoOn_mul (hP : Admissible P) {a b σ : ℝ}
    (hext : ∀ t ∈ Icc a b, t < -1 ∨ 1 < t)
    (hseg : ∀ t ∈ Ioo a b, ∃ I : Fin 9, t ∈ C.interval I ∧
      0 < σ * ((C.y 0 t).re - (C.y 2 t).re)) :
    StrictMonoOn (fun t => σ * C.rowPhase t) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro t ht
    obtain ⟨hm, hzero, hp⟩ := ordinary_of_exterior (hext t ht)
    exact ((C.continuousAt_rowPhase hm hzero hp).const_mul σ).continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨I, hI, hsign⟩ := hseg t ht
    obtain ⟨hm, hzero, hp⟩ := ordinary_of_exterior (hext t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    rw [((C.hasDerivAt_rowPhase hP hI hm hzero hp).const_mul σ).deriv]
    exact hsign

/-- The right row band includes zero values at both finite ends. -/
theorem rowPhase_eq_zero_right_closed (hP : Admissible P) :
    ∀ x ∈ Icc C.m₁ C.m₂, C.rowPhase x = 0 := by
  have ho := C.order
  intro x hx
  have he := C.rowPhase_eq_on_Icc hP (I := 7) (Or.inr rfl) (a := x) (b := C.m₂)
    (by intro t ht; right; linarith [ho.2.2.2.2.2.2.1, hx.1, ht.1])
    (by intro t ht; simpa [Ends.interval] using And.intro (lt_of_le_of_lt hx.1 ht.1) ht.2)
    C.m₂ ⟨hx.2, le_rfl⟩
  have hz : C.rowPhase C.m₂ = 0 := C.g_row C.m₂ (Or.inr rfl)
  exact he.symm.trans hz

/-- Both open row bands have zero phase. -/
theorem rowPhase_eq_zero_on_bands (hP : Admissible P) :
    ∀ x ∈ C.interval 1 ∪ C.interval 7, C.rowPhase x = 0 := by
  have ho := C.order
  intro x hx
  rcases hx with hx | hx
  · have hxx : x ∈ Ioo C.uL (-1) := by simpa [Ends.interval] using hx
    have he := C.rowPhase_eq_on_Icc hP (I := 1) (Or.inl rfl) (a := C.uL) (b := x)
      (by intro t ht; left; linarith [ht.2, hxx.2])
      (by intro t ht; simpa [Ends.interval] using And.intro ht.1 (lt_trans ht.2 hxx.2))
      x ⟨le_of_lt hxx.1, le_rfl⟩
    exact he.trans (C.g_row C.uL (Or.inl rfl))
  · apply C.rowPhase_eq_zero_right_closed hP x
    exact ⟨le_of_lt (show C.m₁ < x from hx.1), le_of_lt (show x < C.m₂ from hx.2)⟩

/-- The three exterior row gaps have strictly negative phase. -/
theorem rowPhase_neg_on_gaps (hP : Admissible P) :
    ∀ x ∈ C.interval 0 ∪ C.interval 6 ∪ C.interval 8, C.rowPhase x < 0 := by
  have ho := C.order
  have hzeroL : C.rowPhase C.uL = 0 := C.g_row C.uL (Or.inl rfl)
  have hzeroR : C.rowPhase C.m₂ = 0 := C.g_row C.m₂ (Or.inr rfl)
  have hzeroM : C.rowPhase C.m₁ = 0 :=
    C.rowPhase_eq_zero_right_closed hP C.m₁ ⟨le_rfl, le_of_lt ho.2.2.2.2.2.2.2⟩
  intro x hx
  rcases hx with (hx | hx) | hx
  · have hxx : x < C.uL := hx
    have hm := C.rowPhase_strictMonoOn_mul hP (a := x) (b := C.uL) (σ := 1)
      (by intro t ht; left; linarith [ht.2, ho.1]) (by
        intro t ht
        have hti : t ∈ C.interval 0 := by simpa [Ends.interval] using ht.2
        refine ⟨0, hti, ?_⟩
        simpa using sub_pos.mpr (C.gap_left t hti))
    simpa only [one_mul, hzeroL] using hm ⟨le_rfl, le_of_lt hxx⟩ ⟨le_of_lt hxx, le_rfl⟩ hxx
  · have hxx : x ∈ Ioo 1 C.m₁ := by simpa [Ends.interval] using hx
    have hm := C.rowPhase_strictMonoOn_mul hP (a := x) (b := C.m₁) (σ := 1)
      (by intro t ht; right; linarith [ht.1, hxx.1]) (by
        intro t ht
        have hti : t ∈ C.interval 6 := by simpa [Ends.interval] using And.intro (lt_trans hxx.1 ht.1) ht.2
        refine ⟨6, hti, ?_⟩
        simpa using sub_pos.mpr (C.gap_one t hti))
    simpa only [one_mul, hzeroM] using hm ⟨le_rfl, le_of_lt hxx.2⟩ ⟨le_of_lt hxx.2, le_rfl⟩ hxx.2
  · have hxx : C.m₂ < x := hx
    have hm := C.rowPhase_strictMonoOn_mul hP (a := C.m₂) (b := x) (σ := -1)
      (by intro t ht; right; linarith [ht.1, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2]) (by
        intro t ht
        have hti : t ∈ C.interval 8 := by simpa [Ends.interval] using ht.1
        refine ⟨8, hti, ?_⟩
        have hy := C.gap_right t hti
        linarith)
    have hlt := hm ⟨le_rfl, le_of_lt hxx⟩ ⟨le_of_lt hxx, le_rfl⟩ hxx
    simpa only [neg_one_mul, hzeroR, neg_zero, neg_pos] using hlt

end Curve
end CatalanCore.Uniform.Decay.Machine.RH
