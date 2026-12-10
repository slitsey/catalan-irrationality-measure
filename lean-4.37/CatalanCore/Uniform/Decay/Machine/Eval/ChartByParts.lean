module

public import CatalanCore.Uniform.Decay.Machine.Hadamard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!# DF05 pw-charts: the by-parts tails (pure analysis)

The differentials `dF = F' dz` and `z^k dF` need the primitive `V = F'` of `G = F'' · velocity`. At the end
of a leg, with `U` a primitive of the weight `ω` that vanishes at the end (`U = z - a`, `ω = velocity` for
`dF`; `U = (z^{k+1} - a^{k+1})/(k+1)`, `ω = z^k · velocity` for `z^k dF`), integration by parts on `[t₁, 1-ε]` gives

  `∫_{t₁}^{1-ε} V ω = V(1-ε) U(1-ε) - V(t₁) U(t₁) - ∫_{t₁}^{1-ε} U G`.

The last integral is a chart integral of the weighted integrand `U · F''` (a chart tail of the same type, with
the pole order lowered by the vanishing of `U`), and the boundary term is `O(ε) · (V₁ + I_G(ε))`. When the
principal part of `I_G` has degree `< e` (the integrand `G` has chart pole order `≤ e`), `ε · I_G(ε) → 0`, so the
boundary term vanishes and the finite part of the `V`-integral is `-(finite part of ∫ U G) - V(t₁) U(t₁)`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology Polynomial MeasureTheory

/-- The integration by parts identity on `[a, b]` (`V` continuous with derivative `G` inside, `U` with
derivative `ω` everywhere on the closed interval). -/
theorem byParts_identity {a b : ℝ} (hab : a ≤ b) {V G U ω : ℝ → ℂ}
    (hV : ContinuousOn V (Set.Icc a b)) (hVd : ∀ t ∈ Set.Ioo a b, HasDerivAt V (G t) t)
    (hU : ∀ t ∈ Set.Icc a b, HasDerivAt U (ω t) t)
    (hG : IntervalIntegrable G volume a b) (hω : IntervalIntegrable ω volume a b) :
    ∫ t in a..b, V t * ω t = V b * U b - V a * U a - ∫ t in a..b, G t * U t := by
  have hUc : ContinuousOn U (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]; exact fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Set.uIcc a b) := by rw [Set.uIcc_of_le hab]; exact hV
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hVc hUc ?_ ?_ hG hω
  · intro t ht
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact hVd t ht
  · intro t ht
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact hU t ⟨ht.1.le, ht.2.le⟩

section Eps

variable {e : ℕ}

/-- `ε · P(ε^{-1/e}) → 0` for a polynomial whose degree is `< e`. -/
theorem tendsto_eps_mul_eval (he : 0 < e) (P : ℂ[X]) (hdeg : ∀ m, e ≤ m → P.coeff m = 0) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * P.eval (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hlt : P.natDegree < e := by
    by_contra hge
    push Not at hge
    by_cases hP : P = 0
    · subst hP; simp at hge; omega
    · exact (Polynomial.leadingCoeff_ne_zero.mpr hP) (hdeg _ hge)
  have he' : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  have ha : Tendsto (fun ε : ℝ => ε ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    have hca : ContinuousAt (fun ε : ℝ => ε ^ ((e : ℝ)⁻¹)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr he'.le)
    have h0 := hca.tendsto
    rw [Real.zero_rpow he'.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hterm : ∀ m ∈ Finset.range e, Tendsto (fun ε : ℝ => (ε : ℂ) * (P.coeff m * (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) ^ m))
      (𝓝[>] 0) (𝓝 0) := by
    intro m hm
    have hm' : m < e := Finset.mem_range.mp hm
    have hr : Tendsto (fun ε : ℝ => (ε ^ ((e : ℝ)⁻¹)) ^ (e - m)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_pow (e - m)).tendsto (0 : ℝ) |>.comp ha
      rw [zero_pow (by omega)] at this
      exact this
    have hreal : Tendsto (fun ε : ℝ => ε * ((ε ^ ((e : ℝ)⁻¹))⁻¹) ^ m) (𝓝[>] 0) (𝓝 0) := by
      refine hr.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      have hapos : 0 < ε ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hε0 _
      have hεe : (ε ^ ((e : ℝ)⁻¹)) ^ e = ε := Real.rpow_inv_natCast_pow hε0.le he.ne'
      set a := ε ^ ((e : ℝ)⁻¹)
      have hsplit : a ^ e = a ^ (e - m) * a ^ m := by rw [← pow_add]; congr 1; omega
      rw [inv_pow, ← hεe, hsplit]
      field_simp
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
    simp only [Complex.ofReal_zero] at hc
    have := hc.const_mul (P.coeff m)
    rw [mul_zero] at this
    refine this.congr (fun ε => ?_)
    simp only [Function.comp]
    push_cast
    ring
  have hsum := tendsto_finsetSum (Finset.range e) hterm
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr (fun ε => ?_)
  rw [Polynomial.eval_eq_sum_range' hlt, Finset.mul_sum]

/-- `ε log ε → 0`. -/
theorem tendsto_eps_mul_log : Tendsto (fun ε : ℝ => (ε : ℂ) * Complex.log (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero (r := (1 : ℝ)) one_pos
  have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
  simp only [Complex.ofReal_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  simp only [Function.comp, Real.rpow_one]
  rw [← Complex.ofReal_log hε0.le]
  push_cast; ring

/-- `ε · I(ε) → 0` when the principal part of `I` has degree `< e`. -/
theorem tendsto_eps_mul_of_hasFinitePartE (he : 0 < e) {I : ℝ → ℂ} {P : ℂ[X]} {r L : ℂ}
    (h : HasFinitePartE e I P r L) (hdeg : ∀ m, e ≤ m → P.coeff m = 0) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * I ε) (𝓝[>] 0) (𝓝 0) := by
  have hε : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have h1 := (hε.mul h.2).add ((tendsto_eps_mul_eval he P hdeg).add (tendsto_eps_mul_log.const_mul r))
  rw [zero_mul, mul_zero, add_zero, zero_add] at h1
  refine h1.congr (fun ε => ?_)
  ring

end Eps

/-- The Hadamard finite part of the by-parts integral. Suppose, for `ε ∈ (0, c)`,
`I_V ε = B ε · (V₁ + I_G ε) - K - I_Z ε` with `B ε = O(ε)`; if `I_G` has a finite part whose principal
polynomial has degree `< e` and `I_Z` has the finite part `(P', r', L')`, then `I_V` has the finite part
`(-P', -r', -K - L')`. -/
theorem hasFinitePartE_byParts {e : ℕ} (he : 0 < e) {IG IZ IV : ℝ → ℂ} {P P' : ℂ[X]} {r r' L L' : ℂ}
    (hG : HasFinitePartE e IG P r L) (hdeg : ∀ m, e ≤ m → P.coeff m = 0)
    (hZ : HasFinitePartE e IZ P' r' L') {B : ℝ → ℂ} {V₁ K : ℂ} {C c : ℝ} (hc : 0 < c)
    (hB : ∀ ε ∈ Set.Ioo 0 c, ‖B ε‖ ≤ C * ε)
    (hI : ∀ ε ∈ Set.Ioo 0 c, IV ε = B ε * (V₁ + IG ε) - K - IZ ε) :
    HasFinitePartE e IV (-P') (-r') (-K - L') := by
  refine ⟨by simp [hZ.1], ?_⟩
  have hεG := tendsto_eps_mul_of_hasFinitePartE he hG hdeg
  have hbound : Tendsto (fun ε : ℝ => C * ε * ‖V₁‖ + C * ‖(ε : ℂ) * IG ε‖) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => C * ε * ‖V₁‖) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => C * ε * ‖V₁‖) (𝓝 0) (𝓝 (C * 0 * ‖V₁‖)) :=
        ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => C * ‖(ε : ℂ) * IG ε‖) (𝓝[>] 0) (𝓝 0) := by
      have := (hεG.norm).const_mul C
      simpa using this
    simpa using h1.add h2
  have hBterm : Tendsto (fun ε : ℝ => B ε * (V₁ + IG ε)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
    have hε0 : 0 < ε := hε.1
    have hn : ‖B ε * (V₁ + IG ε)‖ ≤ (C * ε) * ‖V₁ + IG ε‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB ε hε) (norm_nonneg _)
    refine hn.trans ?_
    have hC : 0 ≤ C := by
      have := (norm_nonneg (B ε)).trans (hB ε hε)
      by_contra hneg
      push Not at hneg
      nlinarith
    calc (C * ε) * ‖V₁ + IG ε‖ ≤ (C * ε) * (‖V₁‖ + ‖IG ε‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = C * ε * ‖V₁‖ + C * ‖(ε : ℂ) * IG ε‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]; ring
  have h1 := hBterm.sub (hZ.2.add_const K)
  have h1' : Tendsto (fun ε : ℝ => B ε * (V₁ + IG ε) - (IZ ε - P'.eval (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) -
      r' * Complex.log (ε : ℂ) + K)) (𝓝[>] 0) (𝓝 (0 - (L' + K))) := by
    simpa using hBterm.sub (hZ.2.add_const K)
  rw [show (0 : ℂ) - (L' + K) = -K - L' by ring] at h1'
  refine h1'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
  rw [hI ε hε]
  simp only [Polynomial.eval_neg]
  ring

end CatalanCore.Uniform.Decay.Machine
