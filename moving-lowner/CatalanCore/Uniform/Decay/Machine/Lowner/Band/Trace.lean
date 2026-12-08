module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Boundary
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Intervals

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem eval_real (p : Polynomial ℝ) (x : ℝ) :
    CoverAux.eval p (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  exact (Polynomial.eval_map _ _).trans (Polynomial.eval₂_at_apply _ _)

theorem boundary_exponential (d : Data) (h : d.Admissible) {Θ θ : ℂ → ℂ}
    {j : ℝ} (hj : j ≠ 0) (hθ : AnalyticAt ℂ θ (j : ℂ))
    (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e)
    (hr : ∀ r ∈ d.roots, d.realProjection j ≠ r) :
    Complex.exp (θ j) = d.phaseExpExtension (d.realProjection j) j := by
  apply boundary_value_eq (Complex.continuous_exp.continuousAt.comp hθ.continuousAt)
    (phaseExpExtension_analytic_real d hj hp h1 he hr).continuousAt
  filter_upwards [heθ,self_mem_nhdsWithin] with w hw hwu
  change Complex.exp (θ w) = d.phaseExpExtension (d.realProjection j) w
  rw [hw,hexp w hwu,d.phaseExpExtension_eq h.η_pos _ hwu]

/-- The squared algebraic identities at the actual real boundary, in real coefficients. -/
theorem boundary_squares (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) :
    let x := d.realProjection j
    d.piExtension x (x : ℂ)^2 = ((d.E.eval x : ℝ) : ℂ) ∧
    d.yExtension x (j : ℂ)^2 = ((d.N.eval x^2-d.E.eval x : ℝ) : ℂ) := by
  dsimp only
  constructor
  · rw [piExtension_square,eval_real]
  · have hh := yExtension_square d h (d.realProjection j) (w := (j : ℂ)) (by exact_mod_cast hj)
    rw [Data.z_ofReal,piExtension_square,eval_real,eval_real] at hh
    simpa only [Complex.ofReal_sub,Complex.ofReal_pow] using hh

theorem boundary_band (d : Data) (h : d.Admissible) {θ : ℂ → ℂ} {j : ℝ}
    (hj : j ≠ 0) (hexp : Complex.exp (θ j) = d.phaseExpExtension (d.realProjection j) j)
    (he : 0 < d.E.eval (d.realProjection j))
    (hd : d.N.eval (d.realProjection j)^2-d.E.eval (d.realProjection j) < 0) :
    (θ j).re = 0 ∧ Real.sin (θ j).im ≠ 0 := by
  have hs := boundary_squares d h hj
  apply real_denominator_band hs.1 he hs.2 hd
  simpa only [Data.phaseExpExtension,Data.z_ofReal,eval_real] using hexp

theorem boundary_gap (d : Data) (h : d.Admissible) {θ : ℂ → ℂ} {j : ℝ}
    (hj : j ≠ 0) (hexp : Complex.exp (θ j) = d.phaseExpExtension (d.realProjection j) j)
    (he : 0 < d.E.eval (d.realProjection j))
    (hd : 0 < d.N.eval (d.realProjection j)^2-d.E.eval (d.realProjection j)) :
    (∃ k : ℤ, (θ j).im = (k : ℝ)*Real.pi) ∧ (θ j).re ≠ 0 := by
  have hs := boundary_squares d h hj
  apply real_denominator_gap hs.1 he hs.2 hd
  simpa only [Data.phaseExpExtension,Data.z_ofReal,eval_real] using hexp

theorem boundary_imaginary_gap (d : Data) (h : d.Admissible) {θ : ℂ → ℂ} {j : ℝ}
    (hj : j ≠ 0) (hexp : Complex.exp (θ j) = d.phaseExpExtension (d.realProjection j) j)
    (he : d.E.eval (d.realProjection j) < 0) :
    (∃ k : ℤ, (θ j).im = ((k : ℝ)+1/2)*Real.pi) ∧
      ((θ j).re = 0 ↔ d.N.eval (d.realProjection j) = 0) := by
  have hs := boundary_squares d h hj
  apply imaginary_denominator_gap hs.1 he hs.2
  simpa only [Data.phaseExpExtension,Data.z_ofReal,eval_real] using hexp

theorem boundary_real_zero_iff (d : Data) (h : d.Admissible) {θ : ℂ → ℂ} {j : ℝ}
    (hj : j ≠ 0) (hexp : Complex.exp (θ j) = d.phaseExpExtension (d.realProjection j) j)
    (he : 0 < d.E.eval (d.realProjection j)) :
    (θ j).re = 0 ↔ d.N.eval (d.realProjection j)^2-d.E.eval (d.realProjection j) ≤ 0 := by
  have hs := boundary_squares d h hj
  apply real_denominator_zero_iff hs.1 he hs.2
  simpa only [Data.phaseExpExtension,Data.z_ofReal,eval_real] using hexp

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
