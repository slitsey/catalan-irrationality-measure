module

public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc.Exponential
public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc.Measurable
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Set Filter Topology CatalanCore.Decay.WeakGas CatalanCore.Decay.ComplexEnergy
open scoped ENNReal

namespace BallArcAux

/-- The bank-free polynomially weighted tail integrand. -/
noncomputable def weight (u : ℂ → ℝ) (d : ℝ) (s : Site) : ℝ :=
  Real.exp (-u s.1) * (1 + ‖s.1‖)^d

private theorem weight_measurable {u : ℂ → ℝ} (hu : Measurable u) (d : ℝ) :
    Measurable (weight u d) :=
  (Real.measurable_exp.comp (hu.comp measurable_fst).neg).mul
    ((measurable_const.add measurable_fst.norm).pow_const d)

/-- Rectifiability means finite total arclength; it makes the pushed path measure finite. -/
theorem path_finite (p : ContourPath)
    (hlen : (∫⁻ t in p.J, ENNReal.ofReal ‖deriv p.γ t‖) ≠ ∞) :
    IsFiniteMeasure p.measure := by
  unfold ContourPath.measure
  split
  · letI := isFiniteMeasure_withDensity hlen
    infer_instance
  · infer_instance

/-- Bounded rectifiable pieces are integrable whenever u is bounded below on them. -/
theorem bounded_piece {u : ℂ → ℝ} (hu : Measurable u) {d : ℝ} (hd : 0 ≤ d)
    (p : ContourPath)
    (hlen : (∫⁻ t in p.J, ENNReal.ofReal ‖deriv p.γ t‖) ≠ ∞)
    {R A : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ s ∈ p.support, ‖s.1‖ ≤ R ∧ -A ≤ u s.1) :
    Integrable (weight u d) p.measure := by
  letI := path_finite p hlen
  refine (integrable_const (Real.exp A * (1+R)^d)).mono'
    (weight_measurable hu d).aestronglyMeasurable ?_
  filter_upwards [p.measure_ae_support] with s hs
  have hb := hbound s hs
  dsimp only [weight]
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hb.2]))
    (Real.rpow_le_rpow (by positivity) (by linarith [hb.1]) hd)
    (by positivity) (Real.exp_pos A).le

/-- A vertical line parameter has unit speed. Its restriction to either half-line
is the corresponding vertical ray, including the reflected downward ray. -/
theorem vertical_deriv (x t : ℝ) :
    deriv (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) t = Complex.I := by
  have hh := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have hh' := hh.const_add (x : ℂ)
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using hh'.deriv

/-- Linear growth in |Im z| beats every polynomial weight on any vertical ray.
The parameter set may be either half-line, or any measurable restriction. -/
theorem vertical_piece {u : ℂ → ℝ} (hu : Measurable u) {d : ℝ} (hd : 0 ≤ d)
    (p : ContourPath) (x c A : ℝ) (hc : 0 < c)
    (hγ : p.γ = fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I)
    (hgap : ∀ t ∈ p.J, c * |t| - A ≤ u (p.γ t)) :
    Integrable (weight u d) p.measure := by
  classical
  by_cases htame : p.Tame
  · have hder : ∀ t, deriv p.γ t = Complex.I := by intro t; rw [hγ]; exact vertical_deriv x t
    have hmeasure : p.measure = (volume.restrict p.J).map p.site := by
      simp only [ContourPath.measure, if_pos htame, hder, Complex.norm_I, ENNReal.ofReal_one,
        withDensity_const, one_smul]
    rw [hmeasure]
    have hsite : AEMeasurable p.site (volume.restrict p.J) :=
      ContourPath.aemeasurable_site htame.2.1 (by intro s hs; exact hs)
    apply (integrable_map_measure (weight_measurable hu d).aestronglyMeasurable hsite).2
    have hmajor := (integrable_exponential_weight hc hd).const_mul
      (Real.exp A * (1 + |x|)^d)
    refine hmajor.integrableOn.mono'
      ((weight_measurable hu d).comp_aemeasurable hsite).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) htame.1] with t ht
    have hnorm : ‖p.γ t‖ ≤ |x| + |t| := by
      rw [hγ]
      simpa only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        zero_mul, add_zero, zero_add, sub_zero] using
        Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + (t : ℂ) * Complex.I)
    have hp : (1 + ‖p.γ t‖)^d ≤ (1+|x|)^d * (1+|t|)^d := by
      rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1+|x|) (by positivity : (0 : ℝ) ≤ 1+|t|)]
      apply Real.rpow_le_rpow (by positivity) _ hd
      nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg t)]
    have he : Real.exp (-u (p.γ t)) ≤ Real.exp A * Real.exp (-c * |t|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hgap t ht])
    change ‖Real.exp (-u (p.γ t)) * (1+‖p.γ t‖)^d‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul he hp (by positivity) (by positivity)).trans_eq (by ring)
  · simp only [ContourPath.measure, if_neg htame]
    exact integrable_zero_measure

/-- Precisely the two geometric sources of integrable contour pieces. -/
def PieceGeometry (p : ContourPath) (u : ℂ → ℝ) : Prop :=
  (∃ R A : ℝ, 0 ≤ R ∧ (∫⁻ t in p.J, ENNReal.ofReal ‖deriv p.γ t‖) ≠ ∞ ∧
    ∀ s ∈ p.support, ‖s.1‖ ≤ R ∧ -A ≤ u s.1) ∨
  (∃ x c A : ℝ, 0 < c ∧ p.γ = (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) ∧
    ∀ t ∈ p.J, c * |t| - A ≤ u (p.γ t))

/-- A finite contour has integrable exponential-polynomial weight as soon as its
bounded pieces are rectifiable and its vertical rays have positive linear growth. -/
theorem contour_weight {u : ℂ → ℝ} (hu : Measurable u) {d : ℝ} (hd : 0 ≤ d)
    (Γ : Contour) (hΓ : ∀ p ∈ Γ, PieceGeometry p u) :
    Integrable (weight u d) Γ.measure := by
  induction Γ with
  | nil => simp [Contour.measure]
  | cons p Γ ih =>
    have he : Contour.measure (p :: Γ) = p.measure + Contour.measure Γ := by simp [Contour.measure]
    rw [he, integrable_add_measure]
    refine ⟨?_, ih (fun q hq => hΓ q (List.mem_cons_of_mem _ hq))⟩
    rcases hΓ p List.mem_cons_self with ⟨R,A,hR,hlen,hbound⟩ | ⟨x,c,A,hc,hγ,hgap⟩
    · exact bounded_piece hu hd p hlen hR hbound
    · exact vertical_piece hu hd p x c A hc hγ hgap

end BallArcAux

/-- The exact Regular.tails field, with θ=1, for bank-free identity-map contours. -/
theorem Curve.tails_of_pieces {ep : EP} (C : Curve ep) (CN : ℝ)
    (hmap : ∀ p k, ep.maps p k = none)
    (hbanks : ∀ k, (ep.species k).banks = [])
    (hu : ∀ k, Measurable (C.u k))
    (hΓ : ∀ k p, p ∈ C.Γ k → BallArcAux.PieceGeometry p (C.u k)) :
    ∃ θ > (0 : ℝ), ∀ k, Integrable (fun s : Site => Real.exp (-θ * (C.u k s.1 + ep.bankField k s)) *
      ∏ p, (1 + ‖ep.image p k s‖)^defectBound ep.chargeR CN) (C.Γ k).measure := by
  have hbank : ∀ k s, ep.bankField k s = 0 := by
    intro k s
    simp [EP.bankField, Species.stripInc, hbanks]
  have hD : 0 ≤ defectBound ep.chargeR CN := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨1, zero_lt_one, fun k => ?_⟩
  have hh := BallArcAux.contour_weight (hu k)
    (d := defectBound ep.chargeR CN * (ep.nPl : ℝ)) (mul_nonneg hD (Nat.cast_nonneg _))
    (C.Γ k) (hΓ k)
  convert hh using 1
  funext s
  simp only [hbank, add_zero, neg_mul, one_mul, EP.image, hmap, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, BallArcAux.weight]
  rw [Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 + ‖s.1‖)]

/-- Charge-defined curves need no independent measurability proof in the tails theorem. -/
theorem Curve.ofCharge_tails {ep : EP} (C : Curve ep) {b A α : ℝ} (CN : ℝ)
    (hmap : ∀ p k, ep.maps p k = none)
    (hdefine : ∀ k z, C.u k z = C.Φ k (z,0,0) - C.ℓ k)
    (hball : ∀ p k, BallMajA (C.plane p k) b A α)
    (hbanks : ∀ k, (ep.species k).banks = [])
    (hΓ : ∀ k p, p ∈ C.Γ k → BallArcAux.PieceGeometry p (C.u k)) :
    ∃ θ > (0 : ℝ), ∀ k, Integrable (fun s : Site => Real.exp (-θ * (C.u k s.1 + ep.bankField k s)) *
      ∏ p, (1 + ‖ep.image p k s‖)^defectBound ep.chargeR CN) (C.Γ k).measure :=
  C.tails_of_pieces CN hmap hbanks (C.ofCharge_measurable hmap hdefine hball) hΓ

#print axioms BallArcAux.bounded_piece
#print axioms BallArcAux.vertical_piece
#print axioms BallArcAux.contour_weight
#print axioms Curve.tails_of_pieces
#print axioms Curve.ofCharge_tails

end CatalanCore.Uniform.Decay.Machine


