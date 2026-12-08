module

public import CatalanCore.Decay.WeakCore

@[expose] public section

/-!
# Theorem A, the asymptotic bookkeeping (steps 4 to 6)

Real-variable lemmas turning the bound of `partitionZ_le` into `exp (-n² D + O(n log n))`:
`species_le` (one species: the continuum factor `P^N` and the atom product),
`logB_le` (diagonal terms and smoothing error at `ε = n^{-2/α}`), `gammaDef_le` (the neutrality
defect is bounded), `weight_eq` (the weight `e^{-nV} · siteWt` is `e^{-nΦ} ∏ (1+‖φ‖)^γ`).
-/

open MeasureTheory Set Real Filter CatalanCore.Zeta5.Energy CatalanCore.Decay.ComplexEnergy
  CatalanCore.Decay.SignedEnergy

namespace CatalanCore.Decay.WeakGas

universe u

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : κ → Type u} {P J : Type} [Fintype P]
  [Fintype J]

/-- The dual field `Φ_k = V_k + 2 ∑_p c_{pk} U^{τ_p} ∘ φ_{pk}` (`U = -potC`). -/
noncomputable def fieldPhi (V : ∀ k, X k → ℝ) (c : P → κ → ℝ) (w : P → J → ℝ)
    (ρ : P → J → Measure ℂ) (φ : P → ∀ k, X k → ℂ) (k : κ) (x : X k) : ℝ :=
  V k x - 2 * ∑ p, c p k * trialPot (w p) (ρ p) (φ p k x)

/-- The quadratic form `𝒬(σ) = ∑_p I(τ_p)` of the trial (`I = -trialEnergy`). -/
noncomputable def Qval (w : P → J → ℝ) (ρ : P → J → Measure ℂ) : ℝ :=
  -∑ p, trialEnergy (w p) (ρ p)

/-- The bound `∑_p (∑_k |c p k| C_N)²` of the neutrality exponent. -/
noncomputable def defectBound (c : P → κ → ℝ) (CN : ℝ) : ℝ :=
  ∑ p, (∑ k, |c p k| * CN) ^ 2

lemma weight_eq (ρ : P → J → Measure ℂ) (w : P → J → ℝ) (φ : P → ∀ k, X k → ℂ)
    (c : P → κ → ℝ) (V : ∀ k, X k → ℝ) (K γ : ℝ) (k : κ) (x : X k) :
    Real.exp (-K * V k x) * siteWt ρ w φ c K γ k x =
      Real.exp (-K * fieldPhi V c w ρ φ k x) * ∏ p, (1 + ‖φ p k x‖) ^ γ := by
  unfold siteWt siteG fieldPhi
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma measurable_potC (σ : Measure ℂ) [SFinite σ] : Measurable (potC σ) := by
  have h : Measurable (fun q : ℂ × ℂ => Real.log ‖q.1 - q.2‖) :=
    Real.measurable_log.comp (measurable_norm.comp (measurable_fst.sub measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := σ)).measurable

lemma one_add_exp_le (u : ℝ) : 1 + Real.exp u ≤ 2 * Real.exp (max u 0) := by
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, Real.exp_zero]
    have := Real.exp_le_one_iff.mpr h
    linarith
  · rw [max_eq_left h]
    have := Real.one_le_exp h
    linarith

/-- One species: the continuum factor `P^N` and the atom product. -/
lemma species_le {Y : Type*} (Λ : Finset Y) (A a : Y → ℝ) (ha0 : ∀ s, 0 ≤ a s) {Cp M : ℝ}
    (hCp : 1 ≤ Cp) {n ℓ T d δ C0 CN : ℝ} (N : ℕ) (hn : 0 < n)
    (ha : ∀ s ∈ Λ, a s ≤ M * Real.exp (-n * A s)) (hN : |(N : ℝ) - n * T| ≤ CN) (hC0 : 0 ≤ C0)
    (hcard : (Λ.card : ℝ) ≤ C0 * n) (hsum : ∑ s ∈ Λ, max (ℓ - A s) 0 ≤ n * (d + δ)) :
    (Cp * Real.exp (-n * ℓ)) ^ N * ∏ s ∈ Λ, (1 + a s / (Cp * Real.exp (-n * ℓ))) ≤
      Real.exp (-n ^ 2 * T * ℓ + n ^ 2 * (d + δ) +
        (n * (CN * |ℓ| + |T| * Real.log Cp + C0 * Real.log (2 * max 1 (M / Cp)))
          + CN * Real.log Cp)) := by
  have hCp0 : 0 < Cp := by linarith
  have hCpne : Cp ≠ 0 := hCp0.ne'
  have hlogCp : 0 ≤ Real.log Cp := Real.log_nonneg hCp
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = max 1 (M / Cp) := ⟨_, rfl⟩
  have hc1ge : 1 ≤ c1 := by rw [hc1]; exact le_max_left _ _
  have hcle : M / Cp ≤ c1 := by rw [hc1]; exact le_max_right _ _
  have hCN : 0 ≤ CN := le_trans (abs_nonneg _) hN
  rw [← hc1]
  -- the factor P^N
  have hN1 : (N : ℝ) ≤ n * |T| + CN := by
    have := (abs_le.mp hN).2
    have h2 : n * T ≤ n * |T| := mul_le_mul_of_nonneg_left (le_abs_self T) hn.le
    linarith
  have hpowN : (Cp * Real.exp (-n * ℓ)) ^ N =
      Real.exp (N * Real.log Cp + N * (-n * ℓ)) := by
    rw [mul_pow, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hCp0]
  have hexp1 : (N : ℝ) * Real.log Cp + N * (-n * ℓ) ≤
      (n * |T| + CN) * Real.log Cp + (-n ^ 2 * T * ℓ + n * |ℓ| * CN) := by
    have h1 : (N : ℝ) * Real.log Cp ≤ (n * |T| + CN) * Real.log Cp :=
      mul_le_mul_of_nonneg_right hN1 hlogCp
    have h2 : (N : ℝ) * (-n * ℓ) = -n ^ 2 * T * ℓ + (-n * ℓ) * ((N : ℝ) - n * T) := by ring
    have h3 : (-n * ℓ) * ((N : ℝ) - n * T) ≤ n * |ℓ| * CN := by
      calc (-n * ℓ) * ((N : ℝ) - n * T) ≤ |(-n * ℓ) * ((N : ℝ) - n * T)| := le_abs_self _
        _ = n * |ℓ| * |(N : ℝ) - n * T| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos hn]
        _ ≤ n * |ℓ| * CN := mul_le_mul_of_nonneg_left hN (by positivity)
    linarith
  -- the atom factors
  have hP0 : 0 < Cp * Real.exp (-n * ℓ) := by positivity
  have hfac : ∀ s ∈ Λ, 1 + a s / (Cp * Real.exp (-n * ℓ)) ≤
      (2 * c1) * Real.exp (n * max (ℓ - A s) 0) := by
    intro s hs
    have e1 : Real.exp (n * (ℓ - A s)) * Real.exp (-n * ℓ) = Real.exp (-n * A s) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : (M / Cp) * Real.exp (n * (ℓ - A s)) * (Cp * Real.exp (-n * ℓ)) =
        M * Real.exp (-n * A s) := by
      rw [show (M / Cp) * Real.exp (n * (ℓ - A s)) * (Cp * Real.exp (-n * ℓ)) =
        M * (Real.exp (n * (ℓ - A s)) * Real.exp (-n * ℓ)) * (Cp⁻¹ * Cp) by ring,
        inv_mul_cancel₀ hCpne, mul_one, e1]
    have h1 : a s / (Cp * Real.exp (-n * ℓ)) ≤ c1 * Real.exp (n * (ℓ - A s)) := by
      rw [div_le_iff₀ hP0]
      calc a s ≤ M * Real.exp (-n * A s) := ha s hs
        _ = (M / Cp) * Real.exp (n * (ℓ - A s)) * (Cp * Real.exp (-n * ℓ)) := e2.symm
        _ ≤ c1 * Real.exp (n * (ℓ - A s)) * (Cp * Real.exp (-n * ℓ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle (Real.exp_pos _).le)
              hP0.le
    have h3 := one_add_exp_le (n * (ℓ - A s))
    have hmax : max (n * (ℓ - A s)) 0 = n * max (ℓ - A s) 0 := by
      rw [mul_max_of_nonneg _ _ hn.le, mul_zero]
    rw [hmax] at h3
    have h4 : 1 + c1 * Real.exp (n * (ℓ - A s)) ≤ c1 * (1 + Real.exp (n * (ℓ - A s))) := by
      have : c1 * (1 + Real.exp (n * (ℓ - A s))) = c1 + c1 * Real.exp (n * (ℓ - A s)) := by ring
      linarith
    have h5 : c1 * (1 + Real.exp (n * (ℓ - A s))) ≤ c1 * (2 * Real.exp (n * max (ℓ - A s) 0)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  have hprod : ∏ s ∈ Λ, (1 + a s / (Cp * Real.exp (-n * ℓ))) ≤
      (2 * c1) ^ Λ.card * Real.exp (n * ∑ s ∈ Λ, max (ℓ - A s) 0) := by
    calc _ ≤ ∏ s ∈ Λ, ((2 * c1) * Real.exp (n * max (ℓ - A s) 0)) :=
          Finset.prod_le_prod₀ (fun s _ => by
            have := div_nonneg (ha0 s) hP0.le
            linarith) hfac
      _ = (2 * c1) ^ Λ.card * Real.exp (n * ∑ s ∈ Λ, max (ℓ - A s) 0) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.mul_sum]
  have h2c : 0 < 2 * c1 := by linarith
  have hlog2 : 0 ≤ Real.log (2 * c1) := Real.log_nonneg (by linarith)
  have hpowc : (2 * c1) ^ Λ.card ≤ Real.exp (C0 * n * Real.log (2 * c1)) := by
    rw [show (2 * c1) ^ Λ.card = Real.exp (Λ.card * Real.log (2 * c1)) by
      rw [Real.exp_nat_mul, Real.exp_log h2c]]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard hlog2)
  have hexpS : Real.exp (n * ∑ s ∈ Λ, max (ℓ - A s) 0) ≤ Real.exp (n ^ 2 * (d + δ)) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hsum hn.le
    nlinarith [this]
  rw [hpowN]
  calc Real.exp (N * Real.log Cp + N * (-n * ℓ)) *
        ∏ s ∈ Λ, (1 + a s / (Cp * Real.exp (-n * ℓ)))
      ≤ Real.exp ((n * |T| + CN) * Real.log Cp + (-n ^ 2 * T * ℓ + n * |ℓ| * CN)) *
        (Real.exp (C0 * n * Real.log (2 * c1)) * Real.exp (n ^ 2 * (d + δ))) := by
        refine mul_le_mul (Real.exp_le_exp.mpr hexp1) (hprod.trans ?_) ?_ (Real.exp_pos _).le
        · exact mul_le_mul hpowc hexpS (Real.exp_pos _).le (Real.exp_pos _).le
        · exact Finset.prod_nonneg fun s _ => by
            have := div_nonneg (ha0 s) hP0.le
            linarith
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- The neutrality exponent is bounded. -/
lemma gammaDef_le (c : P → κ → ℝ) (N : κ → ℕ) (ρ : P → J → Measure ℂ) (w : P → J → ℝ)
    {K : ℝ} (hK : 0 < K) (T : κ → ℝ) (CN : ℝ)
    (hneut : ∀ p, ∑ j, w p j * (ρ p j).real univ = ∑ k, c p k * T k)
    (hN : ∀ k, |(N k : ℝ) - K * T k| ≤ CN) :
    gammaDef c N ρ w K ≤ defectBound c CN := by
  unfold gammaDef defectBound
  refine Finset.sum_le_sum fun p _ => ?_
  rw [hneut p]
  have hK0 : K ≠ 0 := hK.ne'
  have e : (∑ k, (N k : ℝ) * c p k) / K - ∑ k, c p k * T k =
      (∑ k, c p k * ((N k : ℝ) - K * T k)) / K := by
    rw [eq_div_iff hK0, sub_mul, Finset.sum_div, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [e]
  have h1 : |∑ k, c p k * ((N k : ℝ) - K * T k)| ≤ ∑ k, |c p k| * CN := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hN k) (abs_nonneg _)
  have h2 : K ^ 2 * ((∑ k, c p k * ((N k : ℝ) - K * T k)) / K) ^ 2 =
      (∑ k, c p k * ((N k : ℝ) - K * T k)) ^ 2 := by
    field_simp
  rw [h2, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- The diagonal terms, the smoothing error and the trial energy at `ε = n^{-2/α}`. -/
lemma logB_le (c : P → κ → ℝ) (ρ : P → J → Measure ℂ) (w : P → J → ℝ) {A α : ℝ}
    (hα : 0 < α) (hA0 : 0 ≤ A) (T : κ → ℝ) {CN : ℝ} (hCN : 0 ≤ CN) :
    ∃ c1 c3 : ℝ, ∀ (n : ℕ) (N : κ → ℕ), 1 ≤ n → (∀ k, |(N k : ℝ) - n * T k| ≤ CN) →
      logB c N ρ w A α n (((n : ℝ) ^ (2 / α))⁻¹) ≤
        (n : ℝ) ^ 2 * Qval w ρ + c1 * n * Real.log n + c3 := by
  obtain ⟨S2, hS2⟩ : ∃ S2 : P → ℝ, ∀ p, S2 p = ∑ k, (|T k| + CN) * c p k ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S1 : P → ℝ, ∀ p, S1 p = ∑ k, (|T k| + CN) * |c p k| := ⟨_, fun _ => rfl⟩
  obtain ⟨Ws, hWs⟩ : ∃ Ws : P → ℝ, ∀ p, Ws p = ∑ j, |w p j| := ⟨_, fun _ => rfl⟩
  refine ⟨(2 / α) * ∑ p, S2 p, ∑ p, 2 * (S1 p * (Ws p * (A / α))), ?_⟩
  intro n N hn hN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hεpos : (0 : ℝ) < ((n : ℝ) ^ (2 / α))⁻¹ := by positivity
  have hlogε : Real.log (((n : ℝ) ^ (2 / α))⁻¹) = -(2 / α) * Real.log n := by
    rw [Real.log_inv, Real.log_rpow hn0]; ring
  have hεα : (((n : ℝ) ^ (2 / α))⁻¹) ^ α = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hn0.le,
      show 2 / α * α = 2 by field_simp]
    rw [Real.rpow_two]
  have hNk : ∀ k, (N k : ℝ) ≤ n * (|T k| + CN) := fun k => by
    have h1 := (abs_le.mp (hN k)).2
    have h2 : (n : ℝ) * T k ≤ n * |T k| := mul_le_mul_of_nonneg_left (le_abs_self _) hn0.le
    nlinarith [mul_le_mul_of_nonneg_right hn1 hCN]
  have hN0 : ∀ k, (0 : ℝ) ≤ N k := fun k => Nat.cast_nonneg _
  have hsum2 : ∀ p, ∑ k, (N k : ℝ) * c p k ^ 2 ≤ n * S2 p := fun p => by
    rw [hS2, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hNk k) (sq_nonneg (c p k))
      linarith
  have hsum1 : ∀ p, ∑ k, (N k : ℝ) * |c p k| ≤ n * S1 p := fun p => by
    rw [hS1, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hNk k) (abs_nonneg (c p k))
      linarith
  unfold logB
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ p, -(∑ k, (N k : ℝ) * c p k ^ 2) * Real.log (((n : ℝ) ^ (2 / α))⁻¹) ≤
      ((2 / α) * ∑ p, S2 p) * n * Real.log n := by
    have h1 : ∀ p, -(∑ k, (N k : ℝ) * c p k ^ 2) * Real.log (((n : ℝ) ^ (2 / α))⁻¹) ≤
        (2 / α) * (n * S2 p) * Real.log n := fun p => by
      rw [hlogε]
      have := mul_le_mul_of_nonneg_left (hsum2 p) (by positivity : 0 ≤ (2 / α) * Real.log n)
      nlinarith [this]
    calc _ ≤ ∑ p, (2 / α) * (n * S2 p) * Real.log n := Finset.sum_le_sum fun p _ => h1 p
      _ = ((2 / α) * ∑ p, S2 p) * n * Real.log n := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by ring
  have hB : ∑ p, 2 * (n : ℝ) * ((∑ k, (N k : ℝ) * |c p k|) *
      ((∑ j, |w p j|) * (A * (((n : ℝ) ^ (2 / α))⁻¹) ^ α / α))) ≤
      ∑ p, 2 * (S1 p * (Ws p * (A / α))) := by
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← hWs p, hεα]
    have hQ : 0 ≤ Ws p * (A * ((n : ℝ) ^ 2)⁻¹ / α) := by
      rw [hWs]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (hsum1 p) hQ
    have h2 : (n : ℝ) * n * ((n : ℝ) ^ 2)⁻¹ = 1 := by field_simp
    have h3 : 2 * (n : ℝ) * ((∑ k, (N k : ℝ) * |c p k|) * (Ws p * (A * ((n : ℝ) ^ 2)⁻¹ / α))) ≤
        2 * (n : ℝ) * (n * S1 p * (Ws p * (A * ((n : ℝ) ^ 2)⁻¹ / α))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h3.trans (le_of_eq ?_)
    calc 2 * (n : ℝ) * (n * S1 p * (Ws p * (A * ((n : ℝ) ^ 2)⁻¹ / α)))
        = 2 * ((n : ℝ) * n * ((n : ℝ) ^ 2)⁻¹) * (S1 p * (Ws p * (A / α))) := by ring
      _ = _ := by rw [h2]; ring
  have hE : ∑ p, (n : ℝ) ^ 2 * trialEnergy (w p) (ρ p) = -((n : ℝ) ^ 2 * Qval w ρ) := by
    unfold Qval
    rw [← Finset.mul_sum]; ring
  have hB' : ∑ p, 2 * (n : ℝ) * ((∑ k, (N k : ℝ) * |c p k|) *
      ((∑ j, |w p j|) * (A * (((n : ℝ) ^ (2 / α))⁻¹) ^ α / α))) =
      ∑ p, 2 * (n : ℝ) * ((∑ k, (N k : ℝ) * |c p k|) *
      ((∑ j, |w p j|) * (A * (((n : ℝ) ^ (2 / α))⁻¹) ^ α / α))) := rfl
  linarith [hA, hB, hE]

end CatalanCore.Decay.WeakGas
