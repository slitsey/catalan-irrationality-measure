module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.CriticalPoints

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def rawTraceCatalogue (d : Data) (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) : CriticalCatalogue (rawTrace d W) where
  points := realTracePoints d
  bands := c.bands
  band_constant := fun iv hiv => c.rawTrace_constant h hu hΘ hW hexp hder hiv
  stationary := by
    intro x hd
    by_cases hx : x ∈ realTracePoints d
    · exact Or.inl hx
    obtain ⟨hp,h1,he,hH,hr,hN⟩ := realTracePoints_regular d h hx
    have hzero : (rawPhase d Θ x).re = 0 :=
      (rawTrace_hasDerivAt d h hΘ hW hexp hder hp h1 he hr).deriv.symm.trans hd
    let j := rawLift d x
    have hj : j ≠ 0 := ne_of_gt (rawLift_pos d h.η_pos x)
    have hjx : d.realProjection j = x := rawLift_projection d h.η_pos x
    have huj : j ∈ unchargedBoundary d := ⟨hj,by simpa only [hjx] using hp,
      by simpa only [hjx] using h1,by simpa only [hjx] using he⟩
    have hF := phaseTrace_exponential d h hΘ.continuousOn hexp huj
    rcases lt_or_gt_of_ne (regular_E_ne_zero d hp h1 he) with hEn | hEp
    · have hh := boundary_imaginary_gap d h (θ := fun _ => rawPhase d Θ x) hj hF
        (by simpa only [hjx] using hEn)
      have hn : d.N.eval x = 0 := by simpa only [hjx] using hh.2.mp hzero
      exact (hN hEn hn).elim
    · have hh := boundary_real_zero_iff d h (θ := fun _ => rawPhase d Θ x) hj hF
        (by simpa only [hjx] using hEp)
      have hΔle : d.N.eval x^2-d.E.eval x ≤ 0 := by simpa only [hjx] using hh.mp hzero
      have hΔ : d.N.eval x^2-d.E.eval x < 0 := by
        by_contra hn
        have hz : d.N.eval x^2-d.E.eval x = 0 := le_antisymm hΔle (le_of_not_gt hn)
        rcases zero_discriminant_named d h hz with hz | hxroot
        · exact hH hz
        · exact hr x hxroot rfl
      obtain ⟨iv,hiv,hx⟩ := (c.negative_iff h x).mp hΔ
      exact Or.inr ⟨iv,hiv,⟨hx.1.le,hx.2.le⟩⟩

/-- The old point and old-band formats use exactly the same finite N2 checks. -/
theorem real_signs_from_finite (d : Data) (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {l r L : ℝ} (hlr : l ≤ r) (hL : 0 < L)
    (hleft : Tendsto (rawTrace d W) atBot (𝓝 (-L))) (hright : Tendsto (rawTrace d W) atTop (𝓝 L))
    (hold : l = r ∨ (l,r) ∈ c.bands) (hzero : rawTrace d W l = 0)
    (hp : ∀ x ∈ realTracePoints d, (x < l → rawTrace d W x < 0) ∧ (r < x → 0 < rawTrace d W x))
    (hb : ∀ iv ∈ c.bands, (iv.1 < l → rawTrace d W iv.1 < 0) ∧
      (r < iv.2 → 0 < rawTrace d W iv.1)) :
    (∀ x < l, rawTrace d W x < 0) ∧
      (∀ x ∈ Icc l r, rawTrace d W x = 0) ∧ (∀ x, r < x → 0 < rawTrace d W x) := by
  let cat := rawTraceCatalogue d c h hu hΘ hW hexp hder
  have hf := rawTrace_continuous d h hu hΘ hW hexp hder
  have hz : ∀ x ∈ Icc l r, rawTrace d W x = 0 := by
    intro x hx
    rcases hold with heq | hiv
    · have hx' : x = l := by linarith [hx.1,hx.2]
      simpa only [hx'] using hzero
    · exact (c.rawTrace_constant h hu hΘ hW hexp hder hiv x hx).trans hzero
  exact ⟨cat.negative_left hf hL hleft hzero (fun x hx => (hp x hx).1)
    (fun iv hiv => (hb iv hiv).1),hz,
    cat.positive_right hf hL hright (hz r (right_mem_Icc.mpr hlr))
      (fun x hx => (hp x hx).2) (fun iv hiv => (hb iv hiv).2)⟩

/-- The actual probe inequality follows from finite N4 comparisons, not from an
assumed maximum on the probe interval. -/
theorem probe_bound_from_finite (d : Data) (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {x₁ x₂ ζ κ ρ : ℝ} (hwidth : x₂-x₁ = ζ^2)
    (hlevel : ρ = 2*rawTrace d W x₁+κ^2) (hcomp : κ*ζ = 0)
    (h0 : rawTrace d W 0 ≤ rawTrace d W x₁) (h1 : rawTrace d W 1 ≤ rawTrace d W x₁)
    (hp : ∀ x ∈ realTracePoints d, x ∈ Ioo (0 : ℝ) 1 → rawTrace d W x ≤ rawTrace d W x₁)
    (hb : ∀ iv ∈ c.bands, (∃ x ∈ Ioo (0 : ℝ) 1, x ∈ Icc iv.1 iv.2) →
      rawTrace d W iv.1 ≤ rawTrace d W x₁) :
    ∀ x ∈ Icc (0 : ℝ) 1, 2*rawTrace d W x ≤ ρ := by
  classical
  let cat := rawTraceCatalogue d c h hu hΘ hW hexp hder
  have hmax : ∀ x ∈ Icc (0 : ℝ) 1, rawTrace d W x ≤ rawTrace d W x₁ := by
    apply (cat.on 0 1).le_of_values zero_le_one
      (rawTrace_continuous d h hu hΘ hW hexp hder).continuousOn h0 h1
    · intro x hx
      exact hp x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    · intro iv hiv
      obtain ⟨hiv,hinter⟩ := List.mem_filter.mp hiv
      exact hb iv hiv (of_decide_eq_true hinter)
  exact probe_bound_of_max hwidth hlevel hcomp hmax

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
