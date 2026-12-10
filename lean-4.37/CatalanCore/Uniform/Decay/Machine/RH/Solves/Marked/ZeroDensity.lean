module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.EndpointGerms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Cauchy

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set MeasureTheory

noncomputable def zeroPolynomial (B Q : ℕ) (z : ℂ) : ℂ := z ^ B * (1 - z) ^ Q

noncomputable def zeroDensity (R : ℝ) (B Q : ℕ) : ℝ → ℂ :=
  (Icc 0 R).indicator (fun s : ℝ => zeroPolynomial B Q (s : ℂ))

theorem zeroPolynomial_analytic (B Q : ℕ) (z : ℂ) : AnalyticAt ℂ (zeroPolynomial B Q) z :=
  (analyticAt_id.pow B).mul ((analyticAt_const.sub analyticAt_id).pow Q)

theorem zeroDensity_integrable (R : ℝ) (B Q : ℕ) : Integrable (zeroDensity R B Q) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  have hc : Continuous (fun s : ℝ => (s : ℂ) ^ B * (1 - (s : ℂ)) ^ Q) := by fun_prop
  exact hc.continuousOn.integrableOn_Icc

theorem zeroDensity_negative (R : ℝ) (B Q : ℕ) {x : ℝ} (hx : x < 0) :
    ∀ᶠ s : ℝ in 𝓝 x, zeroDensity R B Q s = 0 := by
  filter_upwards [isOpen_Iio.eventually_mem hx] with s hs
  simp [zeroDensity, show s ∉ Icc 0 R from fun h => (not_le_of_gt hs) h.1]

theorem zeroDensity_positive (R : ℝ) (B Q : ℕ) {x : ℝ} (hx : 0 < x) (hxR : x < R) :
    ∀ᶠ s : ℝ in 𝓝 x, zeroDensity R B Q s = zeroPolynomial B Q (s : ℂ) := by
  filter_upwards [isOpen_Ioo.eventually_mem (show x ∈ Ioo 0 R from ⟨hx, hxR⟩)] with s hs
  exact Set.indicator_of_mem (Ioo_subset_Icc_self hs) _

theorem zeroDensity_endpoint_match {R : ℝ} (hR : 0 < R) (B Q : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, (s < 0 → zeroDensity R B Q s = 0) ∧
      (0 < s → zeroDensity R B Q s = zeroPolynomial B Q (s : ℂ)) := by
  filter_upwards [isOpen_Iio.eventually_mem hR] with s hs
  constructor
  · intro hneg
    simp [zeroDensity, show s ∉ Icc 0 R from fun h => (not_le_of_gt hneg) h.1]
  · intro hpos
    exact Set.indicator_of_mem (show s ∈ Icc (0 : ℝ) R from ⟨hpos.le, hs.le⟩) _

theorem zeroPrimitive_limit {R : ℝ} (hR : 0 < R) {B : ℕ} (hB : 0 < B) (Q : ℕ) :
    ∃ v : ℂ, Tendsto (primitive (zeroDensity R B Q))
      (𝓝 (0 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 v) := by
  obtain ⟨v, hv⟩ := cauchy_vanishing_germ_limit (zeroDensity_integrable R B Q)
    (f₁ := fun _ => 0) (f₂ := zeroPolynomial B Q) (x := 0) analyticAt_const
    (zeroPolynomial_analytic B Q 0) (zeroDensity_endpoint_match hR B Q) rfl
    (by simp [zeroPolynomial, ne_of_gt hB])
  refine ⟨(2 * Real.pi * Complex.I : ℂ)⁻¹ * v, ?_⟩
  exact hv.const_mul _

theorem zeroPrimitive_bounded {R : ℝ} (hR : 0 < R) {B : ℕ} (hB : 0 < B) (Q : ℕ) :
    ∃ A : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), z.im ≠ 0 → ‖primitive (zeroDensity R B Q) z‖ ≤ A := by
  obtain ⟨v, hv⟩ := zeroPrimitive_limit hR hB Q
  have hb := hv.norm.eventually (Iio_mem_nhds (lt_add_one ‖v‖))
  refine ⟨‖v‖ + 1, ?_⟩
  rw [Filter.eventually_inf_principal] at hb
  exact hb.mono (fun z hz him => (hz him).le)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
