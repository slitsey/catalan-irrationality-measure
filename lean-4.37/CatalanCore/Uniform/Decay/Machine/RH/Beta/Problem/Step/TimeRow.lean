module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.TimeScalar
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.RowLinearity
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PowerNormalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Matrix Set Filter Topology Bornology

noncomputable def timeCoefficients (p : Tuple) (t k : ℂ) : Fin p.n → ℂ :=
  solveMoments p t k (fun c => -betaMoment p c)
noncomputable def timeDensity (p : Tuple) (t k : ℂ) : ℝ → ℂ :=
  constantDensity p + polynomialColumnDensity t k (timeCoefficients p t k)
noncomputable def timeRow (p : Tuple) (t k : ℂ) : ℂ → Fin 4 → ℂ :=
  fullRow p t k 0 0 1 (timeCoefficients p t k)

theorem integrable_timeDensity {p : Tuple} (hp : p.Adm) (t k : ℂ) :
    Integrable (timeDensity p t k) (volume.restrict (Icc (0 : ℝ) 1)) :=
  (integrable_constantDensity p).add (integrable_polynomialColumnDensity hp t k _)

theorem timeDensity_moment {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    (c : Fin p.n) :
    (∫ s in Icc (0 : ℝ) 1, timeDensity p t k s * (s : ℂ) ^ (c : ℕ)) = 0 := by
  have hs : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hconst := integrable_mul_pow_bounded_source Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_constantDensity p) hs (c : ℕ)
  have hpoly := integrable_mul_pow_bounded_source Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_polynomialColumnDensity hp t k (timeCoefficients p t k)) hs (c : ℕ)
  have hfun : (fun s : ℝ => timeDensity p t k s * (s : ℂ) ^ (c : ℕ)) =
      (fun s : ℝ => constantDensity p s * (s : ℂ) ^ (c : ℕ) +
        polynomialColumnDensity t k (timeCoefficients p t k) s * (s : ℂ) ^ (c : ℕ)) := by
    funext s
    change (constantDensity p s + polynomialColumnDensity t k (timeCoefficients p t k) s) * (s : ℂ) ^ (c : ℕ) = _
    ring
  have hβ : (fun s : ℝ => constantDensity p s * (s : ℂ) ^ (c : ℕ)) = betaMonomial p c := by
    funext s
    simp only [constantDensity, betaMonomial, pow_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [hfun, integral_add hconst hpoly, hβ, polynomialColumnDensity_moment hp t k]
  have hx := congrFun (solveMoments_pairing hD (fun c : Fin p.n => -betaMoment p c)) c
  change (∑ r : Fin p.n, timeCoefficients p t k r * entry p t k r c) = -betaMoment p c at hx
  change betaMoment p c + _ = 0
  rw [hx]
  ring

theorem timeRow_fourth (p : Tuple) (t k z : ℂ) :
    timeRow p t k z 3 = constantColumn p z + polynomialLast t k (timeCoefficients p t k) z := by
  simp [timeRow, fullRow, constantRow, polynomialRow]

theorem cauchyAlong_timeDensity {p : Tuple} (hp : p.Adm) (t k : ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (timeDensity p t k) z =
      (2 * Real.pi * Complex.I) * timeRow p t k z 3 := by
  have hs : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |z.im| ≤ ‖(s : ℂ) - z‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using Complex.abs_im_le_norm ((s : ℂ) - z)
  have hconst := integrable_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_constantDensity p) (abs_pos.mpr hz) hs
  have hpoly := integrable_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_polynomialColumnDensity hp t k (timeCoefficients p t k)) (abs_pos.mpr hz) hs
  have hadd : cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (timeDensity p t k) z =
      cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (constantDensity p) z +
      cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal
        (polynomialColumnDensity t k (timeCoefficients p t k)) z := by
    unfold cauchyAlong timeDensity
    change (∫ s in Icc (0 : ℝ) 1, (constantDensity p s + polynomialColumnDensity t k (timeCoefficients p t k) s) * ((s : ℂ) - z)⁻¹) = _
    simp only [add_mul]
    rw [integral_add hconst hpoly]
  rw [hadd, cauchyAlong_polynomialColumnDensity hp t k _ hz, timeRow_fourth]
  unfold constantColumn
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp
  <;> ring

theorem timeRow_fourth_limit {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0) :
    Tendsto (fun z => timeRow p t k z 3 * z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hm (c : ℕ) (hc : c < p.n) := timeDensity_moment hp hD ⟨c,hc⟩
  have ht := tendsto_pow_mul_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_timeDensity hp t k) hsource (p.n - 1) (fun c hc => hm c (by omega))
  have hn : p.n - 1 + 1 = p.n := by have hh := hp.1; omega
  rw [hn, hm (p.n - 1) (by have hh := hp.1; omega), neg_zero] at ht
  have hscaled := (ht.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  simp only [mul_zero] at hscaled
  apply hscaled.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  rw [cauchyAlong_timeDensity hp t k hz]
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp
  <;> ring

theorem isRow_timeRow {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0) :
    IsRow p t k (Pi.single 2 1) (timeRow p t k) := by
  have hl := fullRow_local hp t k 0 0 1 (timeCoefficients p t k)
  refine ⟨hl.holo, hl.jump, hl.zero, hl.one, hl.neg_one, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · simpa [timeRow] using
      fullRow_first_limit hp t k 0 0 1 (timeCoefficients p t k)
  · simpa [timeRow] using fullRow_second_limit hp t k 0 0 1 (timeCoefficients p t k)
  · simpa [timeRow] using fullRow_third_limit hp t k 0 0 1 (timeCoefficients p t k)
  · simpa using timeRow_fourth_limit hp hD

#print axioms isRow_timeRow
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step

