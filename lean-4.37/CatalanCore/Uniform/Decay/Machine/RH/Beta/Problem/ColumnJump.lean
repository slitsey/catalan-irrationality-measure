module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ColumnCauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.GlobalJumpLocal

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter Topology Complex

noncomputable def columnExtension (p : Tuple) (t k : ℂ) (e : ℤ) (τ : ℂ) : ℂ :=
  rowCauchy p t k e τ * τ ^ p.b.toNat * (1 - τ) ^ p.q.toNat

theorem columnDensity_eq_extension (p : Tuple) (t k : ℂ) (e : ℤ) (s : ℝ) :
    columnDensity p t k e s = columnExtension p t k e (s : ℂ) := by
  unfold columnDensity columnExtension
  push_cast
  ring

theorem analyticAt_columnExtension {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ (columnExtension p t k e) (x : ℂ) := by
  have hh : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  exact ((analyticAt_rowCauchy_real hp t k e he he' hh).mul (analyticAt_id.pow _)).mul
    ((analyticAt_const.sub analyticAt_id).pow _)

theorem cauchy_indicator (S : Set ℝ) (hS : MeasurableSet S) (f : ℝ → ℂ) (τ : ℂ) :
    cauchy (S.indicator f) τ = cauchyAlong (volume.restrict S) (fun s : ℝ => (s : ℂ)) f τ := by
  classical
  have heq : (fun s : ℝ => S.indicator f s * ((s : ℂ) - τ)⁻¹) =
      S.indicator (fun s : ℝ => f s * ((s : ℂ) - τ)⁻¹) := by
    funext s
    by_cases hs : s ∈ S <;> simp [hs]
  unfold cauchy cauchyAlong
  rw [heq, integral_indicator hS]

theorem columnCauchy_jump {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → columnCauchy p t k e z = F z) ∧
      (z.im < 0 → columnCauchy p t k e z + columnExtension p t k e z = F z) := by
  classical
  let S : Set ℝ := Icc (0 : ℝ) 1
  have hI : Integrable (S.indicator (columnDensity p t k e)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrable_columnDensity hp t k e he he')
  have hmatch : ∀ᶠ s : ℝ in 𝓝 x,
      S.indicator (columnDensity p t k e) s = columnExtension p t k e (s : ℂ) := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with s hs
    rw [Set.indicator_of_mem (Ioo_subset_Icc_self hs)]
    exact columnDensity_eq_extension p t k e s
  obtain ⟨F, hF, hrel⟩ := cauchy_jump hI (analyticAt_columnExtension hp t k e he he' hx) hmatch
  have hden : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hinv : (2 * Real.pi * I : ℂ)⁻¹ * (2 * Real.pi * I) = 1 := inv_mul_cancel₀ hden
  refine ⟨fun z => (2 * Real.pi * I)⁻¹ * F z, analyticAt_const.mul hF, ?_⟩
  intro z
  constructor
  · intro hz
    have hh := (hrel z).1 hz
    rw [cauchy_indicator S measurableSet_Icc] at hh
    unfold columnCauchy
    rw [hh]
  · intro hz
    have hh := (hrel z).2 hz
    rw [cauchy_indicator S measurableSet_Icc] at hh
    unfold columnCauchy
    linear_combination (2 * Real.pi * I : ℂ)⁻¹ * hh - columnExtension p t k e z * hinv

#print axioms columnCauchy_jump

end CatalanCore.Uniform.Decay.Machine.RH.Beta
