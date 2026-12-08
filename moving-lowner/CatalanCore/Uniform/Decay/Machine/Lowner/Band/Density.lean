module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.DensityBasic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Extrema

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem branches_zero_mem {rs : List ℝ} {x : ℝ}
    (h : CoverAux.eval (branches rs) (x : ℂ) = 0) : x ∈ rs := by
  rw [CoverAux.eval_branches] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h)
  have heq : x = r := by exact_mod_cast (sub_eq_zero.mp he)
  exact heq ▸ hr

variable {d : Data}

theorem BandCertificate.endpoint_roots (c : BandCertificate d) {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) :
    iv.1 ∈ d.roots ∧ iv.2 ∈ d.roots := by
  have hl : bandProduct c.bands iv.1 = 0 := List.prod_eq_zero
    (List.mem_map.mpr ⟨iv,hiv,by simp⟩)
  have hr : bandProduct c.bands iv.2 = 0 := List.prod_eq_zero
    (List.mem_map.mpr ⟨iv,hiv,by simp⟩)
  constructor
  · apply branches_zero_mem
    rw [c.factor,eval_real,bandPolynomial_eval,hl,Complex.ofReal_zero]
  · apply branches_zero_mem
    rw [c.factor,eval_real,bandPolynomial_eval,hr,Complex.ofReal_zero]

def baseUncharged (d : Data) : Set ℝ :=
  {x | CoverAux.eval d.P (x : ℂ) ≠ 0 ∧ x ≠ 1 ∧ x ≠ d.e}

theorem rawPhase_continuousOn (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) :
    ContinuousOn (rawPhase d Θ) (baseUncharged d) := by
  apply (phaseTrace_continuous d h hΘ hexp).comp (Primitive.w_continuous d.ξ d.η).continuousOn
  intro x hx
  have hjx : d.realProjection (Primitive.w d.ξ d.η x) = x := rawLift_projection d h.η_pos x
  exact ⟨ne_of_gt (rawLift_pos d h.η_pos x),by simpa only [hjx] using hx.1,
    by simpa only [hjx] using hx.2.1,by simpa only [hjx] using hx.2.2⟩

theorem BandCertificate.closed_uncharged (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) :
    Icc iv.1 iv.2 ⊆ baseUncharged d := by
  intro x hx
  by_cases hl : x = iv.1
  · simpa only [hl,baseUncharged,Set.mem_setOf_eq] using hu iv.1 (c.endpoint_roots hiv).1
  by_cases hr : x = iv.2
  · simpa only [hr,baseUncharged,Set.mem_setOf_eq] using hu iv.2 (c.endpoint_roots hiv).2
  have hxi : x ∈ Ioo iv.1 iv.2 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hl),lt_of_le_of_ne hx.2 hr⟩
  have hΔ := c.negative_inside h hiv hxi
  have hE : 0 < d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
  exact positive_E_denominator_regular d hE

theorem BandCertificate.density_continuousOn (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) (a b : ℝ) :
    ContinuousOn (rawDensity d Θ a b) (Icc iv.1 iv.2) := by
  have hh := (rawPhase_continuousOn d h hΘ hexp).mono (c.closed_uncharged h hu hiv)
  exact continuousOn_const.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hh))

/-- N3 for either physical sheet on a whole closed band: only its two endpoint
values and the certified real roots of the polynomial numerator are checked. -/
theorem BandCertificate.density_nonnegative (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) {a b : ℝ} (hb : b ≠ 0)
    (hl : 0 ≤ rawDensity d Θ a b iv.1) (hr : 0 ≤ rawDensity d Θ a b iv.2)
    (hp : ∀ x ∈ (criticalPolynomial d).roots, x ∈ Ioo iv.1 iv.2 → 0 ≤ rawDensity d Θ a b x) :
    ∀ x ∈ Icc iv.1 iv.2, 0 ≤ rawDensity d Θ a b x := by
  classical
  have hf := c.density_continuousOn h hu hΘ.continuousOn hexp hiv a b
  by_cases hk : criticalPolynomial d = 0
  · have hc := constant_on_closed_interval_of_zero_derivative (c.ordered iv hiv) hf
      (fun x hx => rawDensity_hasDerivAt_zero_of_numerator_zero d h hΘ hexp hk
        (c.negative_inside h hiv hx))
    intro x hx
    rw [hc x hx]
    exact hl
  · let crit : CriticalList (rawDensity d Θ a b) iv.1 iv.2 := {
      points := (criticalPolynomial d).roots.toFinset.filter (fun x => iv.1 < x ∧ x < iv.2)
      bands := []
      stationary := by
        intro x hx hd
        have hz := rawDensity_stationary_root d h hΘ hexp (c.negative_inside h hiv hx) hb hd
        have hroot := (Polynomial.mem_roots hk).mpr hz
        exact Or.inl (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hroot,hx⟩)
      band_constant := by intro jv hjv; simp at hjv }
    apply crit.ge_of_values (c.ordered iv hiv) hf hl hr
    · intro x hx
      have hh := Finset.mem_filter.mp hx
      exact hp x (Multiset.mem_toFinset.mp hh.1) hh.2
    · intro jv hjv
      simp [crit] at hjv

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
