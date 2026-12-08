module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PolynomialOrder
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ChargedGap

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

/-- A finite polynomial factor and a nonzero numerator select the signed order.
`pole = true` means the plus numerator is the unit, hence the phase has a pole. -/
theorem squaredPhase_order_of_E_factor (d : Data) (h : d.Admissible)
    {a : ℝ} (ha : ∀ r ∈ d.roots, a ≠ r) {R : Polynomial ℝ} {m : ℕ}
    (hE : d.E = (X-C a)^m*R) (hR : R.eval a ≠ 0) (pole : Bool)
    (hu : if pole then CoverAux.eval d.N (a : ℂ)+d.yExtension a (rawLift d a) ≠ 0
      else CoverAux.eval d.N (a : ℂ)-d.yExtension a (rawLift d a) ≠ 0) :
    meromorphicOrderAt (squaredPhaseExtension d (rawLift d a)) (rawLift d a : ℂ) =
      ((if pole then -(m : ℤ) else (m : ℤ)) : WithTop ℤ) := by
  let j := rawLift d a
  have hj : j ≠ 0 := ne_of_gt (rawLift_pos d h.η_pos a)
  have hja : d.realProjection j = a := rawLift_projection d h.η_pos a
  have hn : AnalyticAt ℂ (fun w => CoverAux.eval d.N (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have hy : AnalyticAt ℂ (d.yExtension a) (j : ℂ) :=
    by simpa only [hja] using yExtension_analytic_real d hj (by simpa only [hja] using ha)
  have he : AnalyticAt ℂ (fun w => CoverAux.eval d.E (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (d.E.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have ho := polynomial_projection_order d h.η_pos hj hja hE hR
  have hza : d.z (j : ℂ) = (a : ℂ) := by rw [Data.z_ofReal,hja]
  cases pole with
  | false =>
    have hunit : CoverAux.eval d.N (d.z (j : ℂ))-d.yExtension a j ≠ 0 := by
      simpa [hza,j] using hu
    have hs : ∀ᶠ w in 𝓝 (j : ℂ),
        CoverAux.eval d.N (d.z w)^2-d.yExtension a w^2=CoverAux.eval d.E (d.z w) := by
      have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
      filter_upwards [eventually_ne_nhds hjc] with w hw
      have hh := yExtension_square d h a hw
      rw [piExtension_square] at hh
      linear_combination -hh
    change meromorphicOrderAt (fun w =>
      (CoverAux.eval d.N (d.z w)+d.yExtension (d.realProjection j) w)^2/
        CoverAux.eval d.E (d.z w)) (j : ℂ) = _
    rw [hja]
    exact squared_quotient_order_of_sub_ne_zero hn hy he.meromorphicAt hunit ho hs
  | true =>
    have hunit : CoverAux.eval d.N (d.z (j : ℂ))+d.yExtension a j ≠ 0 := by
      simpa [hza,j] using hu
    change meromorphicOrderAt (fun w =>
      (CoverAux.eval d.N (d.z w)+d.yExtension (d.realProjection j) w)^2/
        CoverAux.eval d.E (d.z w)) (j : ℂ) = _
    rw [hja]
    exact squared_quotient_order_of_add_ne_zero hn hy he.meromorphicAt hunit ho

theorem charged_raw_gap_jump_of_E_factor (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {a α β : ℝ} (ha : ∀ r ∈ d.roots, a ≠ r) {R : Polynomial ℝ} {m : ℕ}
    (hE : d.E = (X-C a)^m*R) (hR : R.eval a ≠ 0) (pole : Bool)
    (hu : if pole then CoverAux.eval d.N (a : ℂ)+d.yExtension a (rawLift d a) ≠ 0
      else CoverAux.eval d.N (a : ℂ)-d.yExtension a (rawLift d a) ≠ 0)
    (hl : ∀ᶠ x : ℝ in 𝓝[<] a, (rawPhase d Θ x).im = α)
    (hr : ∀ᶠ x : ℝ in 𝓝[>] a, (rawPhase d Θ x).im = β) :
    α-β = (if pole then -(m : ℝ) else (m : ℝ))*Real.pi/2 := by
  have hh := charged_raw_phase_gap_jump d h hΘ hexp ha hl hr
  rw [squaredPhase_order_of_E_factor d h ha hE hR pole hu] at hh
  cases pole <;> simpa using hh

#print axioms squaredPhase_order_of_E_factor
#print axioms charged_raw_gap_jump_of_E_factor

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
