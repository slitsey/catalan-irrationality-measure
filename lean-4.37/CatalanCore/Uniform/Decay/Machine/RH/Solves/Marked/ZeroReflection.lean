module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Reflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensReal

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Complex CatalanMeasure.Parametric

noncomputable def zeroReflection {P : Parameters} (C : Curve P) (a : Fin 4) : ℂ :=
  let B := (C.g 2 ((1 + C.m₁) / 2)).im
  (![-(B : ℂ) * I, -(B : ℂ) * I, ((2 * (B + Real.pi) : ℝ) : ℂ) * I,
    ((-2 * Real.pi : ℝ) : ℂ) * I] : Fin 4 → ℂ) a

/-- Read the zero-chart reflection constants from the shared seam theorem. -/
theorem zero_phase_real_reflection {P : Parameters} (C : Curve P) (a : Fin 4)
    {x : ℝ} (hx : x ∈ C.interval 3) :
    C.g a x = star (C.g (Ends.sheet 3 a) x) + zeroReflection C a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  change C.cb < x ∧ x < C.s₁ at hx
  have hxi : x ∈ C.interval 3 := hx
  have hs0 := Seams.imaginary_sums C 3 x hxi 0
  have hs2 := Seams.imaginary_sums C 3 x hxi 2
  have hs3 := Seams.imaginary_sums C 3 x hxi 3
  simp [Seams.imaginary, Seams.coefficient, Seams.sums, Ends.sheet, Equiv.swap_apply_def] at hs0 hs2 hs3
  have hre : (C.g 0 x).re = (C.g 1 x).re := by
    have hL := C.lensPhase_eq_zero_on_free x (show x ∈ Icc C.cb 1 by constructor <;> linarith [hx.1, hx.2])
    have hlog := Beta.log_norm_z₂_eq_zero (show x ∈ Icc (-1 : ℝ) 1 by constructor <;> linarith [hx.1, hx.2])
    dsimp [Curve.lensPhase] at hL
    rw [hlog, mul_zero, add_zero] at hL
    linarith
  fin_cases a <;> apply Complex.ext <;>
    simp [zeroReflection, Ends.sheet, Equiv.swap_apply_def, Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
    linarith

/-- The real seam relation extends to the full analytic zero germs. -/
theorem zero_phase_germ_reflection {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    (hG : ∀ a, AnalyticAt ℂ (G a) 0)
    (htrace : ∀ a, ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → C.g a z = G a z) (a : Fin 4) :
    ∀ᶠ z in 𝓝 (0 : ℂ), G a z = star (G (Ends.sheet 3 a) (star z)) + zeroReflection C a := by
  apply phase_reflection_relation (e := 0) (hG a) (hG (Ends.sheet 3 a))
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have htr (b : Fin 4) : ∀ᶠ x : ℝ in 𝓝 0, C.g b x = G b x := by
    filter_upwards [ht.eventually (htrace b)] with x hx
    exact hx (by simp)
  have hI : ∀ᶠ x : ℝ in 𝓝 0, x ∈ C.interval 3 := by
    change ∀ᶠ x : ℝ in 𝓝 0, x ∈ Ioo C.cb C.s₁
    exact isOpen_Ioo.eventually_mem ⟨C.order.2.2.1, C.order.2.2.2.1⟩
  filter_upwards [htr a, htr (Ends.sheet 3 a), hI] with x hxa hxb hxI
  rw [← hxa, ← hxb]
  exact zero_phase_real_reflection C a hxI

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
