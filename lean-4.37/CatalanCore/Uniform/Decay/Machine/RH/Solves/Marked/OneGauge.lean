module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.MatrixIdentity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroGauge
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneCharacters
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix Filter Topology Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

noncomputable def oneRawCore (I : Fin 9) : Mat := if I = 5 then zeroLower 1 else 1

noncomputable def oneModelCore (κ : ℂ) (I : Fin 9) : Mat :=
  if I = 5 then zeroLowerInverse κ else diagonal (![κ⁻¹ ^ 2, 1, κ ^ 2, 1] : Fin 4 → ℂ)

theorem one_core_normalization_real {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9)
    (hI : I = 5 ∨ I = 6) {x : ℝ} (hx : x ∈ C.interval I) :
    Seams.outerSide C j false x * oneRawCore I =
      oneModelCore (gapPhase C j) I * Seams.outerSide C j true x := by
  have hn : Seams.outerSide C j false x * oneRawCore I * (Seams.outerSide C j true x)⁻¹ =
      oneModelCore (gapPhase C j) I := by
    rcases hI with rfl | rfl
    · have h := Seams.free_gap_normalization C j 1 (0 : Offset P) 5 (Or.inr rfl) hx
      rw [Seams.model_free P C j 1 (0 : Offset P) 5 (Or.inr rfl) x] at h
      simpa [oneRawCore, oneModelCore, Seams.freeSwap, Seams.freeModel, zeroLower, zeroLowerInverse] using h
    · have h := Seams.exterior_identity_normalization C j 1 (0 : Offset P) 6 (Or.inr (Or.inl rfl)) hx
      have hm : Seams.model P C j 1 (0 : Offset P) 6 x =
          diagonal (![ (gapPhase C j)⁻¹ ^ 2, 1, gapPhase C j ^ 2, 1] : Fin 4 → ℂ) := by
        ext r a
        fin_cases r <;> fin_cases a <;> simp [Seams.model, weights, Ends.sheet, Matrix.diagonal_apply]
      rw [hm] at h
      simpa [oneRawCore, oneModelCore] using h
  have hu : IsUnit (Seams.outerSide C j true x) := by
    have he : Seams.outerSide C j true x = outer C j (x : ℂ) := by simp [Seams.outerSide, outer, phase]
    rw [he]
    exact outer_unit C j x
  have hi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  calc
    _ = (Seams.outerSide C j false x * oneRawCore I * (Seams.outerSide C j true x)⁻¹) *
        Seams.outerSide C j true x := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    _ = _ := by rw [hn]

/-- Shared real-axis normalization determines the entire analytic germ of the principal jump. -/
theorem one_gauge_germ {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9)
    (hI : I = 5 ∨ I = 6) {x : ℝ} (hx : x ∈ C.interval I) (G : Fin 4 → ℂ → ℂ)
    (hG : ∀ a, AnalyticAt ℂ (G a) (x : ℂ))
    (htrace : ∀ a, ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → G a z = C.g a z) :
    ∀ᶠ z in 𝓝 (x : ℂ),
      zeroGauge C (fun a w => star (G a (star w))) j z * oneRawCore I =
        oneModelCore (gapPhase C j) I * zeroGauge C G j z := by
  apply analytic_matrix_germs_eq_of_real
    ((zeroGauge_analytic C _ j (fun a => reflected_germ_analytic (hG a))).mul analyticAt_const)
    (analyticAt_const.mul (zeroGauge_analytic C G j hG))
  have hT : ∀ᶠ y : ℝ in 𝓝 x, ∀ a, G a (y : ℂ) = C.g a y := by
    rw [Filter.eventually_all]
    intro a
    filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually (htrace a)] with y hy
    exact hy (by simp)
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, y ∈ C.interval I := by
    rcases hI with rfl | rfl <;> exact isOpen_Ioo.mem_nhds hx
  filter_upwards [hT, hnear] with y hy hyI
  have hu : zeroGauge C G j (y : ℂ) = Seams.outerSide C j true y := by
    simp [zeroGauge, Seams.outerSide, hy]
  have hl : zeroGauge C (fun a w => star (G a (star w))) j (y : ℂ) = Seams.outerSide C j false y := by
    simp [zeroGauge, Seams.outerSide, hy]
  change zeroGauge C (fun a w => star (G a (star w))) j (y : ℂ) * oneRawCore I =
    oneModelCore (gapPhase C j) I * zeroGauge C G j (y : ℂ)
  rw [hu, hl]
  exact one_core_normalization_real C j I hI hyI

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
