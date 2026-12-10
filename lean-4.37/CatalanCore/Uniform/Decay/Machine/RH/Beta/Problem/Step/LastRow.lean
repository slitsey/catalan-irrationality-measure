module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.RowLinearity
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LocalRow

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Matrix Set Filter Topology Bornology

noncomputable def lastIndex (p : Tuple) (hp : p.Adm) : Fin p.n :=
  ⟨p.n - 1, by have hn := hp.1; omega⟩
noncomputable def lastCoefficients (p : Tuple) (hp : p.Adm) (t k : ℂ) : Fin p.n → ℂ :=
  solveMoments p t k (Pi.single (lastIndex p hp) (-(2 * Real.pi * Complex.I)))

theorem polynomialLast_scaled_limit {p : Tuple} (hp : p.Adm) (t k a : ℂ) (x : Fin p.n → ℂ)
    (hx : x ᵥ* A p t k = Pi.single (lastIndex p hp) (-(2 * Real.pi * Complex.I) * a)) :
    Tendsto (fun z : ℂ => polynomialLast t k x z * z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 a) := by
  have hm (c : ℕ) (hc : c < p.n) : (∫ s in Icc (0 : ℝ) 1,
      polynomialColumnDensity t k x s * (s : ℂ) ^ c) =
      if c = p.n - 1 then -(2 * Real.pi * Complex.I) * a else 0 := by
    rw [polynomialColumnDensity_moment hp t k x]
    have hh := congrFun hx ⟨c,hc⟩
    change (∑ r : Fin p.n, x r * entry p t k r c) =
      (Pi.single (lastIndex p hp) (-(2 * Real.pi * Complex.I) * a) : Fin p.n → ℂ) ⟨c,hc⟩ at hh
    simpa only [Pi.single_apply, lastIndex, Fin.mk.injEq] using hh
  have hs : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have ht := tendsto_pow_mul_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_polynomialColumnDensity hp t k x) hs (p.n - 1)
    (fun c hc => by rw [hm c (by omega), if_neg (by omega)])
  have hn : p.n - 1 + 1 = p.n := by have hh := hp.1; omega
  rw [hn, hm (p.n - 1) (by have hh := hp.1; omega), if_pos rfl] at ht
  have hscaled := (ht.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have he : (2 * Real.pi * Complex.I : ℂ)⁻¹ * -(-(2 * Real.pi * Complex.I) * a) = a := by
    field_simp
  rw [he] at hscaled
  apply hscaled.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  rw [cauchyAlong_polynomialColumnDensity hp t k x hz]
  field_simp
  <;> ring

theorem isRow_polynomialRow_last {p : Tuple} (hp : p.Adm) (t k a : ℂ) (x : Fin p.n → ℂ)
    (hx : x ᵥ* A p t k = Pi.single (lastIndex p hp) (-(2 * Real.pi * Complex.I) * a)) :
    IsRow p t k (Pi.single 3 a) (polynomialRow t k x) := by
  have hl := polynomialRow_local hp t k x
  refine ⟨hl.holo, hl.jump, hl.zero, hl.one, hl.neg_one, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · simpa [polynomialRow] using tendsto_branchPolynomial_z₂_scaled_zero x
  · simpa [polynomialRow] using tendsto_branchPolynomial_z₁_scaled_zero x
  · simpa [polynomialRow] using tendsto_polynomialCauchy_zero hp t k x
  · simpa [polynomialRow] using polynomialLast_scaled_limit hp t k a x hx

theorem solution_fourth_row {p : Tuple} (hp : p.Adm) {t k : ℂ}
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y) (hD : D p t k ≠ 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    Y z 3 = polynomialRow t k (lastCoefficients p hp t k) z := by
  have hx := solveMoments_pairing hD (Pi.single (lastIndex p hp) (-(2 * Real.pi * Complex.I)))
  have hh := isRow_polynomialRow_last hp t k 1 (lastCoefficients p hp t k) (by simpa only [lastCoefficients, mul_one] using hx)
  exact rows_equal hp hD (hY 3) hh z hz

#print axioms solution_fourth_row
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step


