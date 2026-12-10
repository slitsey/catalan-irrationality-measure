module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.DensityEndpoint
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Transforms

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Bornology Set

theorem tt_inv {s : ℝ} (hs : s ≠ 0) : tt s⁻¹ = tt s := by
  unfold tt
  field_simp [hs]
  <;> ring

theorem rowDensity_inv (e : ℤ) (C h : ℕ) {s : ℝ} (hs : s ≠ 0) :
    rowDensity e C h s⁻¹ / s ^ 2 = rowDensity (-e) C h s := by
  have hden : 1 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have habs : |s| ≠ 0 := abs_ne_zero.mpr hs
  unfold rowDensity
  rw [tt_inv hs, inv_zpow, zpow_neg, abs_inv]
  field_simp [hs, habs, hden]
  <;> rw [sq_abs]
  <;> ring

theorem inverted_rowMass_eq (p : Tuple) (t k : ℂ) (e : ℤ) {s : ℝ} (hs : s ≠ 0) :
    invertedMass (rowMass p t k e) s = weight t k s⁻¹ * (rowDensity (-e) p.C.toNat p.h.toNat s : ℂ) := by
  have hh := congrArg (fun a : ℝ => (a : ℂ)) (rowDensity_inv e p.C.toNat p.h.toNat hs)
  unfold invertedMass rowMass
  rw [Complex.real_smul]
  push_cast at hh ⊢
  rw [← hh]
  ring

theorem tendsto_mul_cauchy_rowMass_zero {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Tendsto (fun z : ℂ => z * cauchy (rowMass p t k e) z)
      (𝓝 0 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hC : 2 ≤ p.C.toNat := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  have hn : 0 ≤ e + (p.C.toNat : ℤ) - 1 := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  apply tendsto_mul_cauchy_density_at_zero (integrable_rowMass hp t k e he he') e _ _ hC hn (1 / 2) (-(t * k) / 4)
  filter_upwards [isOpen_Iio.eventually_mem (show (0 : ℝ) < 1 by norm_num)] with s hs
  have hs' : s < 1 := hs
  constructor
  · intro hm
    unfold rowMass weight
    rw [if_pos hm]
  · intro hm
    unfold rowMass weight
    rw [if_neg (not_lt_of_ge hm.le), if_pos hs']

theorem tendsto_cauchy_rowMass_zero {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Tendsto (cauchy (rowMass p t k e))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hm := integrable_rowMass hp t k e he he'
  apply tendsto_cauchy_zero_of_inverted_endpoint hm
  have hC : 2 ≤ p.C.toNat := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  have hn : 0 ≤ -e + (p.C.toNat : ℤ) - 1 := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  apply tendsto_mul_cauchy_density_at_zero ((integrable_real_inversion_iff _).mp hm)
    (-e) p.C.toNat p.h.toNat hC hn (1 / 2) (-t / 4)
  filter_upwards [isOpen_Iio.eventually_mem (show (0 : ℝ) < 1 by norm_num)] with s hs
  have hs' : s < 1 := hs
  constructor
  · intro hm
    rw [inverted_rowMass_eq p t k e (ne_of_lt hm)]
    unfold weight
    rw [if_pos (inv_lt_zero.mpr hm)]
  · intro hm
    rw [inverted_rowMass_eq p t k e (ne_of_gt hm)]
    unfold weight
    have hi : 1 < s⁻¹ := (one_lt_inv₀ hm).mpr hs'
    rw [if_neg (not_lt_of_ge (inv_pos.mpr hm).le), if_neg (not_lt_of_ge hi.le)]

#print axioms tendsto_mul_cauchy_rowMass_zero
#print axioms tendsto_cauchy_rowMass_zero

end CatalanCore.Uniform.Decay.Machine.RH.Beta
