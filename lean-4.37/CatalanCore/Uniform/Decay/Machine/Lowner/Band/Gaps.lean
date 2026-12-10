module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Density
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.CriticalPoints

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem real_denominator_gap_nonnegative {θ y π : ℂ} {n e : ℝ}
    (hπ : π^2 = (e : ℂ)) (he : 0 < e) (hy : y^2 = ((n^2-e : ℝ) : ℂ))
    (hd : 0 ≤ n^2-e) (hexp : Complex.exp θ = ((n : ℂ)+y)/π) :
    ∃ k : ℤ, θ.im = (k : ℝ)*Real.pi := by
  have hyi : y.im = 0 := by
    by_cases hz : n^2-e = 0
    · have hy0 : y = 0 := eq_zero_of_pow_eq_zero (by simpa only [hz,Complex.ofReal_zero] using hy)
      rw [hy0]
      rfl
    · exact (real_radical hy (lt_of_le_of_ne hd (Ne.symm hz))).1
  obtain ⟨hπi,hπr⟩ := real_radical hπ he
  have hπeq : π = (π.re : ℂ) := by apply Complex.ext <;> simp [hπi]
  rw [hπeq] at hexp
  have hi := congrArg Complex.im hexp
  simp only [Complex.exp_im,Complex.div_im,add_im,ofReal_im,hyi,zero_add,zero_mul,mul_zero,
    sub_zero,zero_div] at hi
  have hs := (mul_eq_zero.mp hi).resolve_left (Real.exp_ne_zero _)
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k,hk.symm⟩

theorem rawPhase_gap_discrete (d : Data) (c : BandCertificate d) (h : d.Admissible)
    {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {x : ℝ} (hx : x ∈ baseUncharged d)
    (hout : ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2) :
    ∃ k : ℤ, (rawPhase d Θ x).im = (k : ℝ)*(Real.pi/2) := by
  have hΔ : 0 ≤ d.N.eval x^2-d.E.eval x := by
    by_contra hn
    obtain ⟨iv,hiv,hxi⟩ := (c.negative_iff h x).mp (lt_of_not_ge hn)
    exact hout iv hiv hxi
  let j := rawLift d x
  have hj : j ≠ 0 := ne_of_gt (rawLift_pos d h.η_pos x)
  have hjx : d.realProjection j = x := rawLift_projection d h.η_pos x
  have huj : j ∈ unchargedBoundary d := ⟨hj,by simpa only [hjx] using hx.1,
    by simpa only [hjx] using hx.2.1,by simpa only [hjx] using hx.2.2⟩
  have hF := phaseTrace_exponential d h hΘ hexp huj
  rcases lt_or_gt_of_ne (regular_E_ne_zero d hx.1 hx.2.1 hx.2.2) with hEn | hEp
  · obtain ⟨k,hk⟩ := (boundary_imaginary_gap d h (θ := fun _ => rawPhase d Θ x) hj hF
      (by simpa only [hjx] using hEn)).1
    refine ⟨2*k+1,?_⟩
    rw [hk]
    push_cast
    ring
  · have hs := boundary_squares d h hj
    obtain ⟨k,hk⟩ := real_denominator_gap_nonnegative hs.1 (by simpa only [hjx] using hEp) hs.2
      (by simpa only [hjx] using hΔ) (by
        simpa only [Data.phaseExpExtension,Data.z_ofReal,eval_real] using hF)
    change (rawPhase d Θ x).im = (k : ℝ)*Real.pi at hk
    refine ⟨2*k,?_⟩
    rw [hk]
    push_cast
    ring

/-- A complementary connected gap has one phase value, including unbounded gaps.
The hypotheses concern only the location relative to the algebraic bands. -/
theorem rawPhase_constant_on_gap (d : Data) (c : BandCertificate d) (h : d.Admissible)
    {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {G : Set ℝ} (hG : IsPreconnected G) (hu : G ⊆ baseUncharged d)
    (hout : ∀ x ∈ G, ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2) {q : ℝ} (hq : q ∈ G) :
    ∀ x ∈ G, (rawPhase d Θ x).im = (rawPhase d Θ q).im := by
  have hc := Complex.continuous_im.comp_continuousOn ((rawPhase_continuousOn d h hΘ hexp).mono hu)
  have hp : Real.pi/2 ≠ 0 := ne_of_gt (half_pos Real.pi_pos)
  have hi : ∀ x ∈ G, ∃ k : ℤ, (rawPhase d Θ x).im/(Real.pi/2) = (k : ℝ) := by
    intro x hx
    obtain ⟨k,hk⟩ := rawPhase_gap_discrete d c h hΘ hexp (hu hx) (hout x hx)
    exact ⟨k,by rw [hk,mul_div_cancel_right₀ _ hp]⟩
  intro x hx
  have he := integer_values_constant hG (hc.div_const (Real.pi/2)) hi x hx q hq
  have hh := congrArg (fun u : ℝ => u*(Real.pi/2)) he
  simpa only [div_mul_cancel₀ _ hp,Function.comp_def] using hh

theorem rawDensity_nonnegative_on_gap (d : Data) (c : BandCertificate d) (h : d.Admissible)
    {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {G : Set ℝ} (hG : IsPreconnected G) (hu : G ⊆ baseUncharged d)
    (hout : ∀ x ∈ G, ∀ iv ∈ c.bands, x ∉ Ioo iv.1 iv.2)
    {q a b : ℝ} (hq : q ∈ G) (hv : 0 ≤ rawDensity d Θ a b q) :
    ∀ x ∈ G, 0 ≤ rawDensity d Θ a b x := by
  intro x hx
  change 0 ≤ a+b*(rawPhase d Θ x).im
  rw [rawPhase_constant_on_gap d c h hΘ hexp hG hu hout hq x hx]
  exact hv

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
