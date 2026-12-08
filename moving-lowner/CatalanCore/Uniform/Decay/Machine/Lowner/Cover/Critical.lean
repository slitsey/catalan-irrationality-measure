module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Primitive

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set

namespace Data

theorem realRoots_ne_zero (d : Data) (hη : 0 < d.η) {w : ℂ} (hw : w ∈ upper) :
    d.realRoots w ≠ 0 := by
  apply List.prod_ne_zero
  intro ha
  obtain ⟨r, hr, he⟩ := List.mem_map.mp ha
  have hs : Complex.sqrt (d.z w - (r : ℂ)) ^ 2 = d.z w - (r : ℂ) := by simp [Complex.sqrt]
  rw [he, zero_pow (by decide)] at hs
  have hz : d.z w = (r : ℂ) := sub_eq_zero.mp hs.symm
  have hp := projection_mem_upper d.ξ hη hw
  change 0 < (d.z w).im at hp
  rw [hz, Complex.ofReal_im] at hp
  exact lt_irrefl _ hp

/-- An exponential equal to one is a zero of the sheet radical. -/
theorem y_eq_zero_of_phaseExp_eq_one (d : Data) (h : d.Admissible) {w : ℂ}
    (hw : w ∈ upper) (he : d.phaseExp w = 1) : d.y w = 0 := by
  have hp := d.piValue_ne_zero h.η_pos hw
  have ha : eval d.N (d.z w) + d.y w = d.piValue w := (div_eq_one_iff_eq hp).mp he
  have hb := d.phaseExp_product h hw
  rw [he, one_mul] at hb
  have hb' := (div_eq_one_iff_eq hp).mp hb
  linear_combination (ha - hb') / 2

/-- Away from the simple tip, zeros of the normalized phase lie over zeros of H. -/
theorem H_eq_zero_of_phase_eq_zero (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {w : ℂ} (hw : w ∈ upper) (hi : w ≠ I) (hz : Θ w = 0) : eval d.H (d.z w) = 0 := by
  have he : d.phaseExp w = 1 := by rw [← hexp w hw, hz, Complex.exp_zero]
  have hy := d.y_eq_zero_of_phaseExp_eq_one h hw he
  have hA : (Real.sqrt d.A : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.2 h.A_pos)
  have ht := tipRoot_ne_zero h.η_pos hw hi
  have hr := d.realRoots_ne_zero h.η_pos hw
  simpa only [y, mul_eq_zero, hA, ht, hr, false_or, or_false] using hy

/-- The cover differential can have no additional critical points except over H. -/
theorem critical_over_H (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hderiv : ∀ w ∈ upper, deriv W w = Θ w * zPrime d.η w)
    {w : ℂ} (hw : w ∈ upper) (hi : w ≠ I) (hc : deriv W w = 0) :
    eval d.H (d.z w) = 0 := by
  rw [hderiv w hw] at hc
  exact d.H_eq_zero_of_phase_eq_zero h hexp hw hi
    ((mul_eq_zero.mp hc).resolve_right (zPrime_ne_zero h.η_pos hw hi))

#print axioms realRoots_ne_zero
#print axioms critical_over_H

end Data

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
