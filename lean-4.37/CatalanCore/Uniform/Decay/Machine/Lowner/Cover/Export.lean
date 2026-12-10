module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Cubic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set

namespace Data

/-- A concrete upper-cover potential from the finite N1 coefficient identity and marked tip. -/
theorem exists_cover (d : Data) (h : d.Admissible) :
    ∃ Θ W : ℂ → ℂ,
      DifferentiableOn ℂ Θ upper ∧
      (∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) ∧
      Θ I = 0 ∧
      (∀ w ∈ upper, Θ (deck w) = -Θ w) ∧
      (∀ w ∈ upper, AnalyticAt ℂ W w) ∧
      W I = 0 ∧ analyticOrderAt W I = 3 ∧
      (∀ w ∈ upper, W (deck w) = -W w) ∧
      (∀ w ∈ upper, deriv W w = Θ w * zPrime d.η w) ∧
      (∀ w ∈ upper, w ≠ I → deriv W w = 0 → eval d.H (d.z w) = 0) := by
  obtain ⟨Θ, hd, he, hz, ho⟩ := d.exists_phase h
  refine ⟨Θ, d.potential Θ, hd, he, hz, ho, ?_, d.potential_I Θ,
    d.potential_order_I h hd hz he, d.potential_odd hd ho, ?_, ?_⟩
  · intro w hw
    exact d.potential_analyticAt hd hw
  · intro w hw
    exact (d.potential_hasDerivAt hd hw).deriv
  · intro w hw hi hc
    exact d.critical_over_H h he (fun v hv => (d.potential_hasDerivAt hd hv).deriv) hw hi hc

/-- In the H=1 case every positive imaginary level point is noncritical. -/
theorem potential_noncritical_of_H_one (d : Data) (h : d.Admissible) (hH : d.H = 1)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {w : ℂ} (hw : w ∈ upper) (hpos : 0 < (d.potential Θ w).im) :
    deriv (d.potential Θ) w ≠ 0 := by
  have hi : w ≠ I := by
    intro he
    rw [he, d.potential_I Θ, Complex.zero_im] at hpos
    exact lt_irrefl _ hpos
  intro hc
  have hh := d.critical_over_H h hexp (fun v hv => (d.potential_hasDerivAt hΘ hv).deriv) hw hi hc
  simpa [hH, eval] using hh

/-- The pilot output in the exact analytic/noncritical format consumed by the arc construction. -/
theorem exists_cover_H_one (d : Data) (h : d.Admissible) (hH : d.H = 1) :
    ∃ W : ℂ → ℂ,
      (∀ w ∈ upper, AnalyticAt ℂ W w) ∧
      W I = 0 ∧ analyticOrderAt W I = 3 ∧
      (∀ w ∈ upper, W (deck w) = -W w) ∧
      (∀ w ∈ upper, 0 < (W w).im → deriv W w ≠ 0) := by
  obtain ⟨Θ, hd, he, hz, ho⟩ := d.exists_phase h
  exact ⟨d.potential Θ, fun w hw => d.potential_analyticAt hd hw,
    d.potential_I Θ, d.potential_order_I h hd hz he, d.potential_odd hd ho,
    fun w hw hp => d.potential_noncritical_of_H_one h hH hd he hw hp⟩

#print axioms exists_cover
#print axioms exists_cover_H_one

end Data

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
