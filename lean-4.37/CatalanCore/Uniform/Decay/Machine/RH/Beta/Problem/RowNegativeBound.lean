module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.NegativeBranch
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyBranches
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyLocalBound
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootEndpoints

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set

theorem cauchy_rowMass_negative_bound {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {x : ℝ} (hx : x < 0) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → ‖cauchy (rowMass p t k e) z‖ ≤ C := by
  apply cauchy_locally_bounded (integrable_rowMass hp t k e he he')
    (analyticAt_analyticMass_ofReal p e (-1 / 2) (ne_of_lt hx))
  filter_upwards [isOpen_Iio.eventually_mem hx] with s hs
  exact rowMass_negative p t k e hs

theorem rowCauchy_negative_endpoint_product_bound {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (-1 : ℂ),
      z.im ≠ 0 → ‖rowCauchy p t k e z‖ * ‖sq z‖ ≤ C := by
  obtain ⟨B, hB⟩ := cauchy_rowMass_negative_bound hp t k e he he' (by norm_num : (-1 : ℝ) < 0)
  have hB' : ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 → ‖cauchy (rowMass p t k e) z‖ ≤ B := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hB
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have h₁ := tendsto_z₁_endpoint (by norm_num : (-1 : ℂ) ^ 2 = 1)
  have h₂ := tendsto_z₂_endpoint (by norm_num : (-1 : ℂ) ^ 2 = 1)
  have hB₁ : ∀ᶠ z in 𝓝 (-1 : ℂ), (z₁ z).im ≠ 0 → ‖cauchy (rowMass p t k e) (z₁ z)‖ ≤ B :=
    h₁.eventually hB'
  have hB₂ : ∀ᶠ z in 𝓝 (-1 : ℂ), (z₂ z).im ≠ 0 → ‖cauchy (rowMass p t k e) (z₂ z)‖ ≤ B :=
    h₂.eventually hB'
  have hn₁ : ∀ᶠ z in 𝓝 (-1 : ℂ), ‖z₁ z‖ < 2 := by
    have hN : ∀ᶠ r : ℝ in 𝓝 ‖(-1 : ℂ)‖, r < 2 :=
      isOpen_Iio.eventually_mem (by norm_num)
    exact h₁.norm.eventually hN
  have hn₂ : ∀ᶠ z in 𝓝 (-1 : ℂ), ‖z₂ z‖ < 2 := by
    have hN : ∀ᶠ r : ℝ in 𝓝 ‖(-1 : ℂ)‖, r < 2 :=
      isOpen_Iio.eventually_mem (by norm_num)
    exact h₂.norm.eventually hN
  refine ⟨4 * M, mul_nonneg (by norm_num) hM, ?_⟩
  filter_upwards [hB₁, hB₂, hn₁, hn₂] with z hb₁ hb₂ hn₁ hn₂
  intro hz
  have hb₁' : ‖cauchy (rowMass p t k e) (z₁ z)‖ ≤ M := (hb₁ (z₁_im_ne_zero hz)).trans (le_max_left _ _)
  have hb₂' : ‖cauchy (rowMass p t k e) (z₂ z)‖ ≤ M := (hb₂ (z₂_im_ne_zero hz)).trans (le_max_left _ _)
  rw [rowCauchy_branches hp t k e he he' hz, norm_div,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sq_ne_zero_offReal hz))]
  calc
    _ ≤ ‖z₂ z * cauchy (rowMass p t k e) (z₂ z)‖ +
        ‖z₁ z * cauchy (rowMass p t k e) (z₁ z)‖ := norm_sub_le _ _
    _ = ‖z₂ z‖ * ‖cauchy (rowMass p t k e) (z₂ z)‖ +
        ‖z₁ z‖ * ‖cauchy (rowMass p t k e) (z₁ z)‖ := by rw [norm_mul, norm_mul]
    _ ≤ 2 * M + 2 * M := add_le_add
      (mul_le_mul hn₂.le hb₂' (norm_nonneg _) (by norm_num))
      (mul_le_mul hn₁.le hb₁' (norm_nonneg _) (by norm_num))
    _ = _ := by ring

#print axioms rowCauchy_negative_endpoint_product_bound

theorem rowCauchy_negative_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 →
      ‖rowCauchy p t k e z‖ ≤ C * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := rowCauchy_negative_endpoint_product_bound hp t k e he he'
  have hc : Continuous (fun z : ℂ => ‖z - 1‖) := by fun_prop
  have hs : ∀ᶠ z : ℂ in 𝓝 (-1 : ℂ), 1 < ‖z - 1‖ := by
    apply hc.continuousAt.eventually
    apply isOpen_Ioi.eventually_mem
    norm_num
  refine ⟨C, ?_⟩
  filter_upwards [hb, hs] with z hz hs
  intro hi
  have hn : 0 < ‖z + 1‖ := by
    apply norm_pos_iff.mpr
    intro heq
    apply hi
    have hh := congrArg Complex.im heq
    simpa using hh
  have hroot : Real.sqrt ‖z + 1‖ ≤ ‖sq z‖ := by
    have hp := norm_sq_product z
    have hh := Real.sq_sqrt (norm_nonneg (z + 1))
    have hmul : ‖z + 1‖ ≤ ‖z - 1‖ * ‖z + 1‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hs.le
    nlinarith [Real.sqrt_nonneg ‖z + 1‖, norm_nonneg (sq z)]
  have hh : ‖rowCauchy p t k e z‖ * Real.sqrt ‖z + 1‖ ≤ C :=
    (mul_le_mul_of_nonneg_left hroot (norm_nonneg _)).trans (hz hi)
  have hdiv := (le_div_iff₀ (Real.sqrt_pos.mpr hn)).mpr hh
  calc
    _ ≤ C / Real.sqrt ‖z + 1‖ := hdiv
    _ = C * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg _)]
      congr 2
      norm_num

#print axioms rowCauchy_negative_endpoint_bound

end CatalanCore.Uniform.Decay.Machine.RH.Beta
