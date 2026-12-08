module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Products
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

/-- Finite N1 algebraic information, with collapsed intervals permitted.
Every quantifier ranges over a finite list of endpoints or polynomial roots. -/
structure BandCertificate (d : Data) where
  bands : List (ℝ × ℝ)
  ordered : ∀ iv ∈ bands, iv.1 ≤ iv.2
  separated : bands.Pairwise Separated
  factor : branches d.roots = bandPolynomial bands
  H_outside : ∀ iv ∈ bands, ∀ r ∈ d.H.roots, r ≤ iv.1 ∨ iv.2 ≤ r

theorem H_polynomial_ne_zero (d : Data) (h : d.Admissible) : d.H ≠ 0 := by
  intro hz
  apply h.H_tip
  rw [hz]
  simp [CoverAux.eval]

variable {d : Data}

theorem BandCertificate.H_nonzero (c : BandCertificate d) (h : d.Admissible)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) {x : ℝ} (hx : x ∈ Ioo iv.1 iv.2) :
    d.H.eval x ≠ 0 := by
  intro hz
  have hr : x ∈ d.H.roots := (Polynomial.mem_roots (H_polynomial_ne_zero d h)).mpr hz
  rcases c.H_outside iv hiv x hr with hs | hs <;> linarith [hx.1,hx.2]

theorem BandCertificate.negative_inside (c : BandCertificate d) (h : d.Admissible)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) {x : ℝ} (hx : x ∈ Ioo iv.1 iv.2) :
    d.N.eval x^2-d.E.eval x < 0 := by
  rw [discriminant_band_factor d h c.bands c.factor x]
  have hp : 0 < d.A*d.H.eval x^2*d.Q.eval x :=
    mul_pos (mul_pos h.A_pos (sq_pos_of_ne_zero (c.H_nonzero h hiv hx))) (Q_eval_positive d h x)
  exact mul_neg_of_pos_of_neg hp (bandProduct_negative_of_member c.separated c.ordered hiv hx)

theorem BandCertificate.negative_iff (c : BandCertificate d) (h : d.Admissible) (x : ℝ) :
    d.N.eval x^2-d.E.eval x < 0 ↔ ∃ iv ∈ c.bands, x ∈ Ioo iv.1 iv.2 := by
  constructor
  · exact negative_discriminant_named_band d h c.bands c.factor c.ordered
  · rintro ⟨iv,hiv,hx⟩
    exact c.negative_inside h hiv hx

theorem constant_on_closed_interval_of_zero_derivative {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : ∀ x ∈ Icc a b, f x = f a := by
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    intro x hx
    exact (hd x (by simpa only [interior_Icc] using hx)).differentiableAt.differentiableWithinAt
  have hder : ∀ x ∈ interior (Icc a b), deriv f x = 0 := by
    intro x hx
    exact (hd x (by simpa only [interior_Icc] using hx)).deriv
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hf hdiff
    (fun x hx => (hder x hx).ge)
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc a b) hf hdiff
    (fun x hx => (hder x hx).le)
  intro x hx
  exact le_antisymm (ha (left_mem_Icc.mpr hab) hx hx.1) (hm (left_mem_Icc.mpr hab) hx hx.1)

theorem BandCertificate.rawTrace_constant (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) :
    ∀ x ∈ Icc iv.1 iv.2, rawTrace d W x = rawTrace d W iv.1 := by
  apply constant_on_closed_interval_of_zero_derivative (c.ordered iv hiv)
    (rawTrace_continuous d h hu hΘ hW hexp hder).continuousOn
  intro x hx
  have hΔ := c.negative_inside h hiv hx
  have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
  exact rawTrace_band_hasDerivAt d h hΘ hW hexp hder hE hΔ

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
