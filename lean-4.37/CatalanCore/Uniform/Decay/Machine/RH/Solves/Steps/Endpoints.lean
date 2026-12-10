module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Pointwise
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.OffReal

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- A norm limit at a real point preserves the exact continuous real-phase bound. -/
theorem endpoint_limit_bound {P : Parameters} (C : Curve P) (j : ℕ) (p : ℝ) (a : Fin 4)
    {f : ℂ → ℂ} {c : ℂ} {A : ℝ}
    (hf : Tendsto f (𝓝 (p : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 c))
    (hb : ∀ᶠ z in 𝓝 (p : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0},
      ‖f z‖ ≤ A * Real.exp ((P.n0 * j : ℝ) * ((phase C a z).re - C.l a))) :
    ‖c‖ ≤ A * Real.exp ((P.n0 * j : ℝ) * ((C.g a p).re - C.l a)) := by
  haveI : NeBot (𝓝 (p : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal (p : ℂ))
  have hc : Continuous (fun z : ℂ => A * Real.exp ((P.n0 * j : ℝ) * ((phase C a z).re - C.l a))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((phase_re_continuous C a).sub continuous_const)))
  have h := le_of_tendsto_of_tendsto hf.norm (hc.tendsto (p : ℂ) |>.mono_left inf_le_left) hb
  simpa [phase] using h

/-- The inverse diagonal uses the opposite sign of the same continuous phase. -/
theorem endpoint_inverse_limit_bound {P : Parameters} (C : Curve P) (j : ℕ) (p : ℝ) (a : Fin 4)
    {f : ℂ → ℂ} {c : ℂ} {A : ℝ}
    (hf : Tendsto f (𝓝 (p : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 c))
    (hb : ∀ᶠ z in 𝓝 (p : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0},
      ‖f z‖ ≤ A * Real.exp ((P.n0 * j : ℝ) * (C.l a - (phase C a z).re))) :
    ‖c‖ ≤ A * Real.exp ((P.n0 * j : ℝ) * (C.l a - (C.g a p).re)) := by
  haveI : NeBot (𝓝 (p : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal (p : ℂ))
  have hc : Continuous (fun z : ℂ => A * Real.exp ((P.n0 * j : ℝ) * (C.l a - (phase C a z).re))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub (phase_re_continuous C a))))
  have h := le_of_tendsto_of_tendsto hf.norm (hc.tendsto (p : ℂ) |>.mono_left inf_le_left) hb
  simpa [phase] using h

/-- The four finite endpoint coefficients are uniformly bounded at their exact curve rates. -/
theorem finite_endpoint_bounds {P : Parameters} (C : Curve P) {δ θ L : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (X : Charts P C δ D) (hX : ChartBounds X θ L) :
    ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) → ∀ o : Offset P,
      ∀ Y : ℂ → Mat, Beta.IsSol (Beta.tuple P j o) (Complex.exp (φ * Complex.I)) k Y →
      ∀ p : Fin 2, ∀ a : Fin 4, a = 2 ∨ a = 3 → ∀ c : ℂ,
      Tendsto (fun z => if p = 0 then Y z a a else (Y z)⁻¹ a a)
        (𝓝 (p.val : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 c) →
      ‖c‖ ≤ A * Real.exp ((P.n0 * j : ℝ) *
        (if p = 0 then (C.g a (p.val : ℂ)).re - C.l a else C.l a - (C.g a (p.val : ℂ)).re)) := by
  classical
  choose i hi using fun p : Fin 2 => X.V_cover (p.val : ℂ)
  have hlarge : ∀ p : Fin 2, (p.val : ℂ) ∈ X.large (i p) := fun p =>
    X.subordinate (i p) (subset_closure (X.V_subset (i p) (interior_subset (hi p))))
  choose r hr hrU A hA hmarked using fun p : Fin 2 => (X.chart (i p)).marked_bound.1 p (hlarge p)
  obtain ⟨B₀, hB⟩ := hX
  let B := max B₀ 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : Fin 2 → ℝ := fun p => 4 * A p * B
  let M : ℝ := ∑ p : Fin 2, K p
  have hKpos : ∀ p, 0 ≤ K p := fun p => by dsimp [K]; exact mul_nonneg (mul_nonneg (by norm_num) (hA p).le) hBpos.le
  have hKM : ∀ p, K p ≤ M := fun p => Finset.single_le_sum (fun q _ => hKpos q) (Finset.mem_univ p)
  have hm : ∀ᶠ j : ℕ in atTop, ∀ p : Fin 2,
      ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) → ∀ o z,
      0 < ‖z - (p.val : ℂ)‖ → ‖z - (p.val : ℂ)‖ < r p → z.im ≠ 0 →
      let N := normalizedFrame P C D (X.chart (i p)).F j t k o z
      ‖N‖ ≤ A p ∧ (if p = 0 then ‖N⁻¹‖ ≤ A p else ‖N⁻¹ 2‖ ≤ A p ∧ ‖N⁻¹ 3‖ ≤ A p) := by
    simpa only [Filter.eventually_all] using hmarked
  have hstart : ∀ᶠ j in atTop, ∀ p : Fin 2, (X.chart (i p)).start ≤ j := by
    rw [Filter.eventually_all]
    intro p
    exact eventually_ge_atTop _
  refine ⟨M, ?_⟩
  filter_upwards [hB, hm, hstart] with j hjB hjm hjs
  intro φ hφ k hk o Y hY p a ha c hc
  have ht : ‖Complex.exp (φ * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
  have ha1 : a ≠ 1 := by rcases ha with rfl | rfl <;> decide
  have hevent : ∀ᶠ z in 𝓝 (p.val : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0},
      (if p = 0 then ‖Y z a a‖ ≤ K p * Real.exp ((P.n0 * j : ℝ) * ((phase C a z).re - C.l a))
       else ‖(Y z)⁻¹ a a‖ ≤ K p * Real.exp ((P.n0 * j : ℝ) * (C.l a - (phase C a z).re))) := by
    filter_upwards [Filter.mem_inf_of_left (isOpen_interior.mem_nhds (hi p)),
      Filter.mem_inf_of_left (ball_mem_nhds (p.val : ℂ) (hr p)),
      (lens_first_only_near_marked hD p).filter_mono inf_le_left, Filter.mem_inf_of_right (show {z : ℂ | z.im ≠ 0} ∈ 𝓟 {z : ℂ | z.im ≠ 0} from Filter.mem_principal_self _)]
      with z hzV hzr hLens hzim
    have hzV' := interior_subset hzV
    have hzlarge := X.subordinate (i p) (subset_closure (X.V_subset (i p) hzV'))
    have hz0 : 0 < ‖z - (p.val : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro he
      subst z
      simpa using hzim))
    obtain ⟨cc, hcc⟩ := hLens j (Complex.exp (φ * Complex.I)) k o
    let F := (X.chart (i p)).F j (Complex.exp (φ * Complex.I)) k o z
    let E := normalizedFrame P C D (X.chart (i p)).F j (Complex.exp (φ * Complex.I)) k o z
    let H := outerConstant C j * Y z * F⁻¹
    have hF : IsUnit F := (X.chart (i p)).unit j (hjs p) _ ht k hk o z hzlarge hzim
    obtain ⟨hu, hH, hHi⟩ := (hjB φ hφ k hk o).2 Y hY (i p) z hzV' hzim
    have hHb : ‖H‖ ≤ B := hH.trans (le_max_left _ _)
    have hHib : ‖H⁻¹‖ ≤ B := hHi.trans (le_max_left _ _)
    obtain ⟨hE, hEi⟩ := hjm p _ ht k hk o z hz0 (by simpa [mem_ball, dist_eq_norm] using hzr) hzim
    have hprod : H * E = outerConstant C j * Y z * lensMatrix P D j _ k o z * (outer C j z)⁻¹ :=
      normalized_product _ _ _ _ _ hF
    by_cases hp : p = 0
    · simp only [if_pos hp] at hEi ⊢
      have hN : ‖H * E‖ ≤ K p := by
        exact (norm_mul_le _ _).trans ((mul_le_mul hHb hE (norm_nonneg _) hBpos.le).trans (by dsimp [K]; nlinarith [hA p]))
      rw [hprod] at hN
      exact physical_diagonal_bound C j z (Y z) _ cc hcc a ha0 hN
    · simp only [if_neg hp] at hEi ⊢
      have hErow : ‖E⁻¹ a‖ ≤ A p := by rcases ha with rfl | rfl; exacts [hEi.1, hEi.2]
      have hN := inverse_product_row_bound H E a (hA p).le hBpos.le hErow hHib
      change ‖(H * E)⁻¹ a‖ ≤ K p at hN
      rw [hprod] at hN
      exact physical_inverse_diagonal_bound C j z (Y z) _ cc hcc a ha1 hN
  by_cases hp : p = 0
  · have hb := endpoint_limit_bound C j (p.val : ℝ) a (by simpa [hp] using hc)
      (by simpa [hp] using hevent)
    simpa [hp] using hb.trans (mul_le_mul_of_nonneg_right (by simpa [hp] using hKM p) (Real.exp_pos _).le)
  · have hb := endpoint_inverse_limit_bound C j (p.val : ℝ) a (by simpa [hp] using hc)
      (by simpa [hp] using hevent)
    simpa [hp] using hb.trans (mul_le_mul_of_nonneg_right (by simpa [hp] using hKM p) (Real.exp_pos _).le)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
