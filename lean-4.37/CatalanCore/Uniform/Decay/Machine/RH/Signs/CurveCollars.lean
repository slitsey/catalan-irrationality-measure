module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.BandCollar
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.BandPotential
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Metric Complex Bornology
open CatalanMeasure.Parametric
namespace Curve
variable {P : Parameters} (C : Curve P)

theorem sheet_difference_extension {J : Fin 9} {x : ℝ} (hx : x ∈ C.interval J) (hx0 : x ≠ 0)
    (a b : Fin 4) : ∃ A : ℂ → ℂ, AnalyticAt ℂ A (x : ℂ) ∧
      ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 0 ≤ w.im → C.y a w - C.y b w = A w := by
  obtain ⟨F, hF, heF⟩ := (C.y_real J x hx hx0 a).1
  obtain ⟨G, hG, heG⟩ := (C.y_real J x hx hx0 b).1
  refine ⟨fun w => F w - G w, hF.sub hG, ?_⟩
  filter_upwards [heF, heG] with w hwF hwG hwi
  rw [hwF hwi, hwG hwi]

theorem real_ne_zero_one_of_separated {η x : ℝ} (hη : 0 < η)
    (hx : η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ) - 1‖) : x ≠ 0 ∧ x ≠ 1 := by
  have h0 : (x : ℂ) ≠ 0 := norm_pos_iff.mp (hη.trans hx.1)
  have h1 : (x : ℂ) ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (hη.trans hx.2))
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- One row collar theorem covers both row bands. -/
theorem exists_row_band_collar (hP : Admissible P) {η a b : ℝ} (hη : 0 < η) (hab : a < b)
    {J : Fin 9} (hJ : J = 1 ∨ J = 7) (hI : Ioo a b ⊆ C.interval J)
    (hmeet : MeetAt (1 / 2) a (C.y 0) (C.y 2)) (hbase : C.rowPhase a = 0)
    (hsep : ∀ x ∈ Icc a b, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ) - 1‖)
    {V : Set ℂ} (hV : IsOpen V) (hKV : Complex.ofReal '' Icc a b ⊆ V) :
    ∃ U : Set ℂ, IsOpen U ∧ IsBounded U ∧ U ⊆ {z | 0 < z.im} ∧ closure U ⊆ V ∧
      (∀ x : ℝ, (x : ℂ) ∈ closure U ↔ x ∈ Icc a b) ∧
      (∀ x ∈ Ioo a b, ∃ r > (0 : ℝ), ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ U) ∧
      ∀ z ∈ closure U, 0 < z.im → 0 < Solves.bandPhase C 0 2 a z := by
  have hband (x : ℝ) (hx : x ∈ Ioo a b) : x ∈ C.interval 1 ∪ C.interval 7 := by
    rcases hJ with rfl | rfl
    · exact Or.inl (hI hx)
    · exact Or.inr (hI hx)
  have ha := real_ne_zero_one_of_separated hη (hsep a ⟨le_rfl, hab.le⟩)
  have htrace : ∀ x ∈ Ioo a b, C.rowBandPotential η x - C.rowBandPotential η a = 0 := by
    intro x hx
    have hxsep := hsep x ⟨hx.1.le, hx.2.le⟩
    have hxne := real_ne_zero_one_of_separated hη hxsep
    rw [C.rowBandPotential_real hxne.1 hxne.2 hxsep.1.le hxsep.2.le,
      C.rowBandPotential_real ha.1 ha.2 (hsep a ⟨le_rfl, hab.le⟩).1.le (hsep a ⟨le_rfl, hab.le⟩).2.le,
      hbase, C.rowPhase_eq_zero_on_bands hP x (hband x hx), sub_self]
  have hext : ∀ x ∈ Ioo a b, ∃ A : ℂ → ℂ, AnalyticAt ℂ A (x : ℂ) ∧
      ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 0 ≤ w.im → C.y 0 w - C.y 2 w = A w := by
    intro x hx
    exact C.sheet_difference_extension (hI hx)
      (real_ne_zero_one_of_separated hη (hsep x ⟨hx.1.le, hx.2.le⟩)).1 0 2
  have hsign : ∀ x ∈ Ioo a b, 0 < -(C.y 0 x - C.y 2 x).im := by
    intro x hx
    have hx0 := (real_ne_zero_one_of_separated hη (hsep x ⟨hx.1.le, hx.2.le⟩)).1
    have hy := congrArg Complex.im (C.y_real J x (hI hx) hx0 0).2
    have hp := C.row_band x (hband x hx)
    rcases hJ with rfl | rfl <;> simp [Ends.sheet, Equiv.swap_apply_def] at hy <;> simp only [Complex.sub_im] <;> linarith
  simpa only [Solves.bandPhase] using
    exists_sheet_band_collar (f := fun w => C.g 0 w - C.g 2 w) (y₀ := C.y 0) (y₁ := C.y 2)
      (α := -(P.g0 / P.n0 : ℝ)) (β := P.h0 / P.n0)
      (κ := -((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ))
      ((C.g_cont 0).sub (C.g_cont 2)) hη hab hmeet (C.y_holo 0) (C.y_holo 2)
      (fun z hz => by convert C.hasDerivAt_row_difference hz using 1 <;> simp only [Complex.ofReal_neg]) hsep htrace hext hsign hV hKV

/-- The same primitive collar construction for the column band. -/
theorem exists_column_band_collar {η : ℝ} (hη : 0 < η)
    (hsep : ∀ x ∈ Icc C.s₁ C.s₂, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ) - 1‖)
    {V : Set ℂ} (hV : IsOpen V) (hKV : Complex.ofReal '' Icc C.s₁ C.s₂ ⊆ V) :
    ∃ U : Set ℂ, IsOpen U ∧ IsBounded U ∧ U ⊆ {z | 0 < z.im} ∧ closure U ⊆ V ∧
      (∀ x : ℝ, (x : ℂ) ∈ closure U ↔ x ∈ Icc C.s₁ C.s₂) ∧
      (∀ x ∈ Ioo C.s₁ C.s₂, ∃ r > (0 : ℝ), ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ U) ∧
      ∀ z ∈ closure U, 0 < z.im → 0 < Solves.bandPhase C 2 3 C.s₁ z := by
  have hS : C.s₁ < C.s₂ := C.order.2.2.2.2.1
  have hreal (x : ℝ) (hx : x ∈ Icc C.s₁ C.s₂) : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨C.order.2.2.2.1.trans_le hx.1, hx.2.trans_lt C.order.2.2.2.2.2.1⟩
  have htrace : ∀ x ∈ Ioo C.s₁ C.s₂, C.columnBandPotential η x - C.columnBandPotential η C.s₁ = 0 := by
    intro x hx
    have hx' : x ∈ Icc C.s₁ C.s₂ := ⟨hx.1.le, hx.2.le⟩
    rw [C.columnBandPotential_real (hreal x hx') (hsep x hx').1.le (hsep x hx').2.le,
      C.columnBandPotential_real (hreal C.s₁ ⟨le_rfl, hS.le⟩)
        (hsep C.s₁ ⟨le_rfl, hS.le⟩).1.le (hsep C.s₁ ⟨le_rfl, hS.le⟩).2.le,
      C.colPhase_eq_zero_on_band x hx', C.colPhase_eq_zero_on_band C.s₁ ⟨le_rfl, hS.le⟩, sub_self]
  have hext : ∀ x ∈ Ioo C.s₁ C.s₂, ∃ A : ℂ → ℂ, AnalyticAt ℂ A (x : ℂ) ∧
      ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 0 ≤ w.im → C.y 2 w - C.y 3 w = A w := by
    intro x hx
    exact C.sheet_difference_extension (J := 4) (by simpa [Ends.interval] using hx)
      (ne_of_gt (hreal x ⟨hx.1.le, hx.2.le⟩).1) 2 3
  have hsign : ∀ x ∈ Ioo C.s₁ C.s₂, 0 < -(C.y 2 x - C.y 3 x).im := by
    intro x hx
    have hxi : x ∈ C.interval 4 := by simpa [Ends.interval] using hx
    have hy := congrArg Complex.im (C.y_real 4 x hxi (ne_of_gt (hreal x ⟨hx.1.le, hx.2.le⟩).1) 2).2
    have hp := C.col_band x hxi
    simp [Ends.sheet, Equiv.swap_apply_def] at hy
    simp only [Complex.sub_im]
    linarith
  simpa only [Solves.bandPhase] using
    exists_sheet_band_collar (f := fun w => C.g 2 w - C.g 3 w) (y₀ := C.y 2) (y₁ := C.y 3)
      (α := 0) (β := P.q0 / P.n0) (κ := P.b0 / P.n0)
      ((C.g_cont 2).sub (C.g_cont 3)) hη hS C.end_s₁.1 (C.y_holo 2) (C.y_holo 3)
      (fun z hz => C.hasDerivAt_column_difference hz) hsep htrace hext hsign hV hKV

end Curve
end CatalanCore.Uniform.Decay.Machine.RH


