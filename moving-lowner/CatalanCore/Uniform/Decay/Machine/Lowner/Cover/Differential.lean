module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Geometry
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set

noncomputable def zPrime (η : ℝ) (w : ℂ) : ℂ := ((η/2 : ℝ) : ℂ) * (1 + (w⁻¹)^2)

theorem hasDerivAt_projection (ξ η : ℝ) {w : ℂ} (hw : w ∈ upper) :
    HasDerivAt (projection ξ η) (zPrime η w) w := by
  have hh := (((hasDerivAt_id w).sub ((hasDerivAt_id w).inv (upper_ne_zero hw))).const_mul
    ((η/2 : ℝ) : ℂ)).const_add (ξ : ℂ)
  change HasDerivAt (fun v : ℂ => (ξ : ℂ) + ((η/2 : ℝ) : ℂ) * (v-v⁻¹)) (zPrime η w) w
  convert hh using 1 <;> simp [zPrime, Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv, inv_pow]

theorem hasDerivAt_deck {w : ℂ} (hw : w ∈ upper) :
    HasDerivAt deck ((w⁻¹)^2) w := by
  change HasDerivAt (fun v : ℂ => -v⁻¹) _ w
  convert ((hasDerivAt_id w).inv (upper_ne_zero hw)).neg using 1 <;>
    first | rfl | simp [deck, div_eq_mul_inv, inv_pow]

theorem hasDerivAt_tipRoot (η : ℝ) {w : ℂ} (hw : w ∈ upper) :
    HasDerivAt (tipRoot η) (((η/2 : ℝ) : ℂ) * (1 - (w⁻¹)^2)) w := by
  change HasDerivAt (fun v : ℂ => ((η/2 : ℝ) : ℂ) * (v+v⁻¹)) _ w
  convert (((hasDerivAt_id w).add ((hasDerivAt_id w).inv (upper_ne_zero hw))).const_mul
    ((η/2 : ℝ) : ℂ)) using 1 <;> simp [Pi.add_apply, Pi.inv_apply, div_eq_mul_inv, sub_eq_add_neg, inv_pow]

@[simp] theorem zPrime_I (η : ℝ) : zPrime η I = 0 := by simp [zPrime]

theorem zPrime_ne_zero {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : w ∈ upper) (hi : w ≠ I) :
    zPrime η w ≠ 0 := by
  have hηc : ((η/2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (half_pos hη)
  intro he
  have he' : 1 + (w⁻¹)^2 = 0 := (mul_eq_zero.mp he).resolve_left hηc
  have hw0 := upper_ne_zero hw
  have hs : w^2 + 1 = 0 := by
    field_simp at he'
    linear_combination he'
  have hf : (w-I)*(w+I) = 0 := by
    calc
      _ = w^2 + 1 := by ring_nf; simp <;> ring
      _ = 0 := hs
  rcases mul_eq_zero.mp hf with hh | hh
  · exact hi (sub_eq_zero.mp hh)
  · have hh' : w = -I := eq_neg_of_add_eq_zero_left hh
    rw [hh'] at hw
    norm_num [upper] at hw

theorem tipRoot_ne_zero {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : w ∈ upper) (hi : w ≠ I) :
    tipRoot η w ≠ 0 := by
  have hηc : ((η/2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (half_pos hη)
  intro he
  have he' : w + w⁻¹ = 0 := (mul_eq_zero.mp he).resolve_left hηc
  have hw0 := upper_ne_zero hw
  have hs : w^2 + 1 = 0 := by
    field_simp at he'
    linear_combination he'
  have hf : (w-I)*(w+I) = 0 := by
    calc
      _ = w^2 + 1 := by ring_nf; simp <;> ring
      _ = 0 := hs
  rcases mul_eq_zero.mp hf with hh | hh
  · exact hi (sub_eq_zero.mp hh)
  · have hh' : w = -I := eq_neg_of_add_eq_zero_left hh
    rw [hh'] at hw
    norm_num [upper] at hw

theorem zPrime_deck_chain (η : ℝ) {w : ℂ} (hw : w ∈ upper) :
    zPrime η (deck w) * (w⁻¹)^2 = zPrime η w := by
  have hw0 := upper_ne_zero hw
  simp only [zPrime, deck, inv_neg, inv_inv, neg_sq]
  field_simp
  <;> ring

#print axioms hasDerivAt_projection
#print axioms zPrime_ne_zero
#print axioms tipRoot_ne_zero

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux



