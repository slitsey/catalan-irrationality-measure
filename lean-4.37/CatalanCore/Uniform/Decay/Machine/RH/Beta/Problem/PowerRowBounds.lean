module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowGerms
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LocalRow

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Metric

theorem power_branches_bound (r : ℤ) (hr : -1 ≤ r) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ z : ℂ, ‖z‖ ≤ 3 → ‖z₁ z ^ r‖ ≤ B ∧ ‖z₂ z ^ r‖ ≤ B := by
  by_cases hm : r = -1
  · subst r
    refine ⟨7, by norm_num, ?_⟩
    intro z hz
    have h1 : (z₁ z)⁻¹ = z₂ z := inv_eq_of_mul_eq_one_right (z₁_mul_z₂ z)
    have h2 : (z₂ z)⁻¹ = z₁ z := inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact z₁_mul_z₂ z)
    rw [zpow_neg_one, zpow_neg_one, h1, h2]
    obtain ⟨ha, hb⟩ := norm_branches_le z
    exact ⟨by linarith, by linarith⟩
  · have hr0 : 0 ≤ r := by omega
    have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    refine ⟨7 ^ r.toNat, by positivity, ?_⟩
    intro z hz
    rw [← hcast, zpow_natCast, zpow_natCast, norm_pow, norm_pow]
    obtain ⟨ha, hb⟩ := norm_branches_le z
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) (by linarith) _,
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) _⟩

theorem powerRow_holo {p : Tuple} (hp : p.Adm) (t k : ℂ) (r : ℤ)
    (hr : -1 ≤ r) (hr' : r ≤ (p.n : ℤ)) :
    DifferentiableOn ℂ (powerRow p t k r) {z | z.im ≠ 0} := by
  apply differentiableOn_pi.mpr
  intro i
  fin_cases i
  · exact differentiableOn_z₂.zpow (Or.inl (fun z _ => z₂_ne_zero z))
  · exact differentiableOn_z₁.zpow (Or.inl (fun z _ => z₁_ne_zero z))
  · exact differentiableOn_rowCauchy hp t k (r - p.g) (by omega) (by omega)
  · exact differentiableOn_columnCauchy hp t k (r - p.g) (by omega) (by omega)

theorem powerRow_regular_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ) (r : ℤ)
    (hr : -1 ≤ r) (hr' : r ≤ (p.n : ℤ)) {c : ℂ} (hc : c = 0 ∨ c = 1) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖powerRow p t k r z‖ ≤ C := by
  obtain ⟨A, hA0, hA⟩ := power_branches_bound r hr
  obtain ⟨B, hB0, hB⟩ := rowCauchy_regular_endpoint_bound hp t k (r - p.g) (by omega) (by omega) hc
  obtain ⟨C, hC⟩ := columnCauchy_local_bound hp t k (r - p.g) (by omega) (by omega)
  refine ⟨A + B + max C 0, ?_⟩
  have hcn : ‖c‖ < 3 := by rcases hc with rfl | rfl <;> norm_num
  have hb : ∀ᶠ z : ℂ in 𝓝 c, ‖z‖ < 3 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem hcn)
  filter_upwards [hb, hB] with z hz hBz
  intro hi
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A + B + max C 0)).mpr
  intro i
  fin_cases i
  · exact (hA z hz.le).2.trans (by linarith [le_max_right C 0])
  · exact (hA z hz.le).1.trans (by linarith [le_max_right C 0])
  · exact (hBz hi).trans (by linarith [le_max_right C 0])
  · exact (hC z hi hz).trans (by linarith [le_max_left C 0])

theorem powerRow_negative_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ) (r : ℤ)
    (hr : -1 ≤ r) (hr' : r ≤ (p.n : ℤ)) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 →
      ‖powerRow p t k r z 0‖ ≤ C ∧ ‖powerRow p t k r z 1‖ ≤ C ∧
      ‖powerRow p t k r z 2‖ ≤ C * ‖z + 1‖ ^ (-1 / 2 : ℝ) ∧ ‖powerRow p t k r z 3‖ ≤ C := by
  obtain ⟨A, hA0, hA⟩ := power_branches_bound r hr
  obtain ⟨B, hB⟩ := rowCauchy_negative_endpoint_bound hp t k (r - p.g) (by omega) (by omega)
  obtain ⟨C, hC⟩ := columnCauchy_local_bound hp t k (r - p.g) (by omega) (by omega)
  refine ⟨A + max B 0 + max C 0, ?_⟩
  have hb : ∀ᶠ z : ℂ in 𝓝 (-1 : ℂ), ‖z‖ < 3 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem (by norm_num : ‖(-1 : ℂ)‖ < 3))
  filter_upwards [hb, hB] with z hz hBz
  intro hi
  refine ⟨(hA z hz.le).2.trans (by linarith [le_max_right B 0, le_max_right C 0]),
    (hA z hz.le).1.trans (by linarith [le_max_right B 0, le_max_right C 0]), ?_,
    (hC z hi hz).trans (by linarith [le_max_right B 0, le_max_left C 0])⟩
  exact (hBz hi).trans (mul_le_mul_of_nonneg_right
    (by linarith [le_max_left B 0, le_max_right C 0] : B ≤ A + max B 0 + max C 0)
    (Real.rpow_nonneg (norm_nonneg _) _))

theorem powerRow_local {p : Tuple} (hp : p.Adm) (t k : ℂ) (r : ℤ)
    (hr : -1 ≤ r) (hr' : r ≤ (p.n : ℤ)) : IsLocalRow p t k (powerRow p t k r) where
  holo := powerRow_holo hp t k r hr hr'
  jump := powerRow_jump hp t k r hr hr'
  zero := powerRow_regular_endpoint_bound hp t k r hr hr' (Or.inl rfl)
  one := powerRow_regular_endpoint_bound hp t k r hr hr' (Or.inr rfl)
  neg_one := powerRow_negative_endpoint_bound hp t k r hr hr'

#print axioms powerRow_local

end CatalanCore.Uniform.Decay.Machine.RH.Beta
