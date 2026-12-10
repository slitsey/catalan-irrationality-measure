module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Assembly

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

/-- A finite root-list condition; no interval or positive-locus test is input. -/
def HRootsReal (d : Data) : Prop :=
  ∀ z ∈ (d.H.map (algebraMap ℝ ℂ)).roots, z.im ≤ 0

theorem positive_locus_regular_of_HRootsReal (d : Data) (h : d.Admissible) (hH : HRootsReal d)
    {Θ W : ℂ → ℂ} (hW0 : W I = 0)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) :
    ∀ z ∈ Arc.PositiveLocus W, deriv W z ≠ 0 := by
  have hp : d.H.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro hh
    apply h.H_tip
    simp only [CoverAux.eval,hh,Polynomial.eval_zero]
  intro z hz hc
  have hi : z ≠ I := by
    intro hh
    have hpz := hz.2.2
    rw [hh,hW0,Complex.zero_im] at hpz
    exact lt_irrefl _ hpz
  have hroot := d.critical_over_H h hexp hder hz.1 hi hc
  have hm : d.z z ∈ (d.H.map (algebraMap ℝ ℂ)).roots := (Polynomial.mem_roots hp).mpr hroot
  have him := projection_mem_upper d.ξ h.η_pos hz.1
  exact not_le_of_gt him (hH _ hm)

theorem HRootsReal_of_H_one (d : Data) (hH : d.H = 1) : HRootsReal d := by
  intro z hz
  simpa [hH] using hz

#print axioms positive_locus_regular_of_HRootsReal

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
