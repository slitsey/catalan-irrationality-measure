module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.TailJump

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric MeasureTheory Bornology

noncomputable def negativeTail (f : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  -tailPrimitive f T (-z)

theorem negativeTail_germ {T : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {L : NNReal} (hL : LipschitzOnWith L f U)
    {x : ℝ} (hx : 0 < (-x)⁻¹ ∧ (-x)⁻¹ < T) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → negativeTail f T z = H z) ∧
      (z.im < 0 → negativeTail f T z + 2 * Real.pi * I * z⁻¹ ^ 2 * f (-z⁻¹) = H z) := by
  obtain ⟨G, hG, hrel⟩ := tailPrimitive_positive_germ hU hsource hf hL hx
  have hx0 : (x : ℂ) ≠ 0 := by
    intro he
    have hxr : x = 0 := Complex.ofReal_eq_zero.mp he
    simp [hxr] at hx
  have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (x : ℂ) := analyticAt_id.inv hx0
  have hf0 : AnalyticAt ℂ f (-(x : ℂ)⁻¹) := by
    have hh := hf ((-x)⁻¹ : ℝ) (hsource _ ⟨hx.1.le, hx.2.le⟩)
    simpa only [Complex.ofReal_inv, Complex.ofReal_neg, inv_neg] using hh
  have hGa : AnalyticAt ℂ G (-(x : ℂ)) := by simpa only [Complex.ofReal_neg] using hG
  have hfc : AnalyticAt ℂ (fun z : ℂ => f (-z⁻¹)) (x : ℂ) :=
    hf0.comp (f := fun z : ℂ => -z⁻¹) hi.neg
  let H : ℂ → ℂ := fun z => -G (-z) + 2 * Real.pi * I * z⁻¹ ^ 2 * f (-z⁻¹)
  refine ⟨H, ((hGa.comp analyticAt_id.neg).neg).add
    ((analyticAt_const.mul (hi.pow 2)).mul hfc), ?_⟩
  intro z
  constructor
  · intro hz
    have hh := (hrel (-z)).2 (by simpa only [Complex.neg_im] using neg_neg_of_pos hz)
    simp only [inv_neg, neg_sq] at hh
    dsimp only [negativeTail, H]
    linear_combination -hh
  · intro hz
    have hh := (hrel (-z)).1 (by simpa only [Complex.neg_im] using neg_pos.mpr hz)
    dsimp only [negativeTail, H]
    rw [hh]

#print axioms negativeTail_germ

theorem tailPrimitive_analytic_negative {T : ℝ} (hT : 0 ≤ T) {U : Set ℂ}
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {x : ℝ} (hx : x < 0) :
    AnalyticAt ℂ (tailPrimitive f T) (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_lt hx)
  have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (x : ℂ) := analyticAt_id.inv hx0
  have hI : IntegrableOn (fun s : ℝ => f (s : ℂ)) (Icc (0 : ℝ) T) :=
    (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn hsource).integrableOn_Icc
  have hsep : ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)),
      -x⁻¹ ≤ ‖(s : ℂ) - (x : ℂ)⁻¹‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc
      -x⁻¹ ≤ s - x⁻¹ := by linarith [hs.1]
      _ ≤ |s - x⁻¹| := le_abs_self _
      _ ≤ ‖(s : ℂ) - (x : ℂ)⁻¹‖ := by
        simpa only [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] using
          Complex.abs_re_le_norm ((s : ℂ) - (x : ℂ)⁻¹)
  have hC : AnalyticAt ℂ (Beta.intervalCauchy f 0 T) (x : ℂ)⁻¹ := by
    rw [intervalCauchy_eq_along hT f]
    exact Beta.analyticAt_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable hI
      (neg_pos.mpr (inv_neg''.mpr hx)) hsep
  exact (hi.neg.mul analyticAt_const).sub ((hi.pow 2).mul (hC.comp hi))

theorem negativeTail_analytic_positive {T : ℝ} (hT : 0 ≤ T) {U : Set ℂ}
    (hsource : ∀ t ∈ Icc (0 : ℝ) T, (t : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℂ (negativeTail f T) (x : ℂ) := by
  have hh := tailPrimitive_analytic_negative hT hsource hf (neg_neg_of_pos hx)
  have ha : AnalyticAt ℂ (tailPrimitive f T) (-(x : ℂ)) := by
    simpa only [Complex.ofReal_neg] using hh
  exact (ha.comp (f := fun z : ℂ => -z) analyticAt_id.neg).neg

#print axioms tailPrimitive_analytic_negative

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
