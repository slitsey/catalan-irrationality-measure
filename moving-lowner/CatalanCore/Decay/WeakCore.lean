module

public import CatalanCore.Decay.WeakGas

@[expose] public section

/-!
# Theorem A, the core bound of the partition function (steps 3 to 5)

For fixed `n`, with `K` the scale, `ε` the smoothing, the trial `τ_p = ∑_j w p j ρ p j` and any
`P k > 0` with `∫ W_k · siteWt_k dm_k ≤ P k`:

`𝒵 ≤ exp (logB) · (1 + b + ε) ^ γ · ∏_k P_k ^ {N_k} ∏_{s ∈ Λ_k} (1 + Wa_k(s) siteWt_k(s) / P_k)`.

`siteWt` carries the trial potential `exp (2 K ∑_p c p k trialPot_p (φ p k x))` and the polynomial
factor `∏_p (1 + ‖φ p k x‖)^γ` from the neutrality defect (`γ = ∑_p K² δ_p²`).
-/

open MeasureTheory Set Real Filter CatalanCore.Zeta5.Energy CatalanCore.Decay.ComplexEnergy
  CatalanCore.Decay.SignedEnergy

namespace CatalanCore.Decay.WeakGas

universe u

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : κ → Type u} {P J : Type} [Fintype P]
  [Fintype J]

/-- The log-potential carried by a particle of species `k` at `x`. -/
noncomputable def siteG (ρ : P → J → Measure ℂ) (w : P → J → ℝ) (φ : P → ∀ k, X k → ℂ)
    (c : P → κ → ℝ) (K : ℝ) (k : κ) (x : X k) : ℝ :=
  2 * K * ∑ p, c p k * trialPot (w p) (ρ p) (φ p k x)

/-- The site weight `exp (G_k(x)) ∏_p (1 + ‖φ p k x‖)^γ`. -/
noncomputable def siteWt (ρ : P → J → Measure ℂ) (w : P → J → ℝ) (φ : P → ∀ k, X k → ℂ)
    (c : P → κ → ℝ) (K γ : ℝ) (k : κ) (x : X k) : ℝ :=
  Real.exp (siteG ρ w φ c K k x) * ∏ p, (1 + ‖φ p k x‖) ^ γ

/-- The constant `log B` (diagonal terms, smoothing error, trial energy). -/
noncomputable def logB (c : P → κ → ℝ) (N : κ → ℕ) (ρ : P → J → Measure ℂ) (w : P → J → ℝ)
    (A α K ε : ℝ) : ℝ :=
  ∑ p, (-(∑ k, (N k : ℝ) * c p k ^ 2) * Real.log ε
    + 2 * K * ((∑ k, (N k : ℝ) * |c p k|) * ((∑ j, |w p j|) * (A * ε ^ α / α)))
    - K ^ 2 * trialEnergy (w p) (ρ p))

/-- The exponent `γ = ∑_p K² δ_p²` of the neutrality defects. -/
noncomputable def gammaDef (c : P → κ → ℝ) (N : κ → ℕ) (ρ : P → J → Measure ℂ) (w : P → J → ℝ)
    (K : ℝ) : ℝ :=
  ∑ p, K ^ 2 * ((∑ k, (N k : ℝ) * c p k) / K - ∑ j, w p j * (ρ p j).real univ) ^ 2

lemma siteWt_nonneg (ρ : P → J → Measure ℂ) (w : P → J → ℝ) (φ : P → ∀ k, X k → ℂ)
    (c : P → κ → ℝ) (K γ : ℝ) (k : κ) (x : X k) : 0 ≤ siteWt ρ w φ c K γ k x :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun p _ =>
    Real.rpow_nonneg (by linarith [norm_nonneg (φ p k x)]) _)

lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {a : ℝ}
    (ha : 0 ≤ a) : 1 + a + ∑ i ∈ s, f i ≤ (1 + a) * ∏ i ∈ s, (1 + f i) := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro j s hj ih
  rw [Finset.sum_insert hj, Finset.prod_insert hj]
  have h1 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
  have hj0 := hf j
  nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + f j),
    mul_nonneg hj0 (add_nonneg ha h1)]

open scoped Classical in
/-- **Theorem A, pointwise bound for a configuration (steps 1 to 3).** -/
theorem integrand_le {M N : κ → ℕ} {S : ∀ k, Finset (X k)} (hM : ∀ k, M k + (S k).card = N k)
    (c : P → κ → ℝ) (φ : P → ∀ k, X k → ℂ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α K ε : ℝ} (hb : 0 < b)
    (hρ : ∀ p j, BallMajA (ρ p j) b A α) (hK : 0 < K) (hε : 0 < ε)
    (hneg : ∀ p k l x y, c p k * c p l < 0 → 2 * ε ≤ ‖φ p k x - φ p l y‖)
    (x : ∀ k, Fin (M k) → X k) :
    interaction (fun p (a : Part X M S) => c p a.1) (fun p a => φ p a.1 (ptOf x a)) ≤
      Real.exp (logB c N ρ w A α K ε) * (1 + b + ε) ^ gammaDef c N ρ w K *
        ∏ a : Part X M S, siteWt ρ w φ c K (gammaDef c N ρ w K) a.1 (ptOf x a) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gammaDef c N ρ w K := ⟨_, rfl⟩
  rw [← hγ]
  have hγ0 : 0 ≤ γ := by
    rw [hγ]; exact Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg K) (sq_nonneg _)
  have hI := interaction_le (fun p (a : Part X M S) => c p a.1) (fun p a => φ p a.1 (ptOf x a))
    ρ w hb hρ hK hε (fun p a a' _ h => hneg p a.1 a'.1 _ _ h)
  have hsumq2 : ∀ p, ∑ a : Part X M S, c p a.1 ^ 2 = ∑ k, (N k : ℝ) * c p k ^ 2 :=
    fun p => sum_part hM (fun k => c p k ^ 2)
  have hsumabs : ∀ p, ∑ a : Part X M S, |c p a.1| = ∑ k, (N k : ℝ) * |c p k| :=
    fun p => sum_part hM (fun k => |c p k|)
  have hsumq : ∀ p, ∑ a : Part X M S, c p a.1 = ∑ k, (N k : ℝ) * c p k :=
    fun p => sum_part hM (fun k => c p k)
  have hpl : ∀ p, planeLog (fun a : Part X M S => c p a.1) (fun a => φ p a.1 (ptOf x a))
      (ρ p) (w p) A α K ε =
      (-(∑ k, (N k : ℝ) * c p k ^ 2) * Real.log ε
        + 2 * K * ((∑ k, (N k : ℝ) * |c p k|) * ((∑ j, |w p j|) * (A * ε ^ α / α)))
        - K ^ 2 * trialEnergy (w p) (ρ p)) +
      2 * K * ∑ a : Part X M S, c p a.1 * trialPot (w p) (ρ p) (φ p a.1 (ptOf x a)) := by
    intro p
    simp only [planeLog, hsumq2, hsumabs]
    ring
  have hsumLog : ∑ p, planeLog (fun a : Part X M S => c p a.1) (fun a => φ p a.1 (ptOf x a))
      (ρ p) (w p) A α K ε =
      logB c N ρ w A α K ε + ∑ a : Part X M S, siteG ρ w φ c K a.1 (ptOf x a) := by
    rw [Finset.sum_congr rfl (fun p _ => hpl p), Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) rfl ?_
    unfold siteG
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hdef : ∑ p, K ^ 2 * planeDefect (fun a : Part X M S => c p a.1) (ρ p) (w p) K ^ 2 = γ := by
    rw [hγ]
    unfold gammaDef
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold planeDefect
    rw [hsumq]
  rw [hsumLog, hdef] at hI
  -- the polynomial factor
  have hbe : 0 ≤ b + ε := by linarith
  have hnn : ∀ p, 0 ≤ ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖ := fun p =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hin : ∀ p, 1 + ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖ ≤
      ∏ a : Part X M S, (1 + ‖φ p a.1 (ptOf x a)‖) := fun p => by
    have := one_add_sum_le_prod (Finset.univ : Finset (Part X M S))
      (fun a => ‖φ p a.1 (ptOf x a)‖) (fun _ => norm_nonneg _) (le_refl (0 : ℝ))
    simpa using this
  have hpa : 1 + (b + ε) + ∑ p, ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖ ≤
      (1 + (b + ε)) * ∏ p, ∏ a : Part X M S, (1 + ‖φ p a.1 (ptOf x a)‖) :=
    calc _ ≤ (1 + (b + ε)) * ∏ p, (1 + ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖) :=
          one_add_sum_le_prod Finset.univ (fun p => ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖)
            hnn hbe
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun p _ => by linarith [hnn p]) (fun p _ => hin p))
          (by linarith)
  have hp0 : ∀ p, 0 ≤ ∏ a : Part X M S, (1 + ‖φ p a.1 (ptOf x a)‖) := fun p =>
    Finset.prod_nonneg fun a _ => by linarith [norm_nonneg (φ p a.1 (ptOf x a))]
  have hR : (1 + b + ε + ∑ p, ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖) ^ γ ≤
      (1 + b + ε) ^ γ * ∏ a : Part X M S, ∏ p, (1 + ‖φ p a.1 (ptOf x a)‖) ^ γ := by
    have hS0 : 0 ≤ ∑ p, ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖ :=
      Finset.sum_nonneg fun p _ => hnn p
    have h1 : (1 + b + ε + ∑ p, ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖) ^ γ ≤
        ((1 + (b + ε)) * ∏ p, ∏ a : Part X M S, (1 + ‖φ p a.1 (ptOf x a)‖)) ^ γ :=
      Real.rpow_le_rpow (by linarith) (by linarith [hpa]) hγ0
    refine h1.trans (le_of_eq ?_)
    have e1 : 1 + (b + ε) = 1 + b + ε := by ring
    rw [e1, Real.mul_rpow (by linarith) (Finset.prod_nonneg fun p _ => hp0 p)]
    congr 1
    calc (∏ p, ∏ a : Part X M S, (1 + ‖φ p a.1 (ptOf x a)‖)) ^ γ
        = ∏ p, (∏ a : Part X M S, (1 + ‖φ p a.1 (ptOf x a)‖)) ^ γ :=
          (Real.finsetProd_rpow _ _ (fun p _ => hp0 p) γ).symm
      _ = ∏ p, ∏ a : Part X M S, (1 + ‖φ p a.1 (ptOf x a)‖) ^ γ :=
          Finset.prod_congr rfl fun p _ =>
            (Real.finsetProd_rpow _ _ (fun a _ => by
              linarith [norm_nonneg (φ p a.1 (ptOf x a))]) γ).symm
      _ = _ := Finset.prod_comm
  calc _ ≤ Real.exp (logB c N ρ w A α K ε + ∑ a : Part X M S, siteG ρ w φ c K a.1 (ptOf x a)) *
        (1 + b + ε + ∑ p, ∑ a : Part X M S, ‖φ p a.1 (ptOf x a)‖) ^ γ := hI
    _ ≤ Real.exp (logB c N ρ w A α K ε + ∑ a : Part X M S, siteG ρ w φ c K a.1 (ptOf x a)) *
        ((1 + b + ε) ^ γ * ∏ a : Part X M S, ∏ p, (1 + ‖φ p a.1 (ptOf x a)‖) ^ γ) :=
        mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
    _ = _ := by
        unfold siteWt
        rw [Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]
        ring

/-! ### Step 5: atoms -/

lemma atom_sum_le {Y : Type*} (Λ : Finset Y) (a : Y → ℝ) (ha : ∀ y, 0 ≤ a y) {Pv : ℝ}
    (hP : 0 < Pv) (N : ℕ) :
    ∑ T ∈ Λ.powerset.filter (fun T => T.card ≤ N), (∏ s ∈ T, a s) * Pv ^ (N - T.card) ≤
      Pv ^ N * ∏ s ∈ Λ, (1 + a s / Pv) := by
  classical
  have hterm : ∀ T ∈ Λ.powerset.filter (fun T => T.card ≤ N),
      (∏ s ∈ T, a s) * Pv ^ (N - T.card) = Pv ^ N * ∏ s ∈ T, (a s / Pv) := by
    intro T hT
    have hc : T.card ≤ N := (Finset.mem_filter.mp hT).2
    have hpow : Pv ^ N = Pv ^ (N - T.card) * Pv ^ T.card := by
      rw [← pow_add, Nat.sub_add_cancel hc]
    rw [Finset.prod_div_distrib, Finset.prod_const, hpow]
    field_simp
  calc ∑ T ∈ Λ.powerset.filter (fun T => T.card ≤ N), (∏ s ∈ T, a s) * Pv ^ (N - T.card)
      = ∑ T ∈ Λ.powerset.filter (fun T => T.card ≤ N), Pv ^ N * ∏ s ∈ T, (a s / Pv) :=
        Finset.sum_congr rfl hterm
    _ ≤ ∑ T ∈ Λ.powerset, Pv ^ N * ∏ s ∈ T, (a s / Pv) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun T _ _ =>
          mul_nonneg (pow_nonneg hP.le _) (Finset.prod_nonneg fun s _ =>
            div_nonneg (ha s) hP.le))
    _ = Pv ^ N * ∑ T ∈ Λ.powerset, ∏ s ∈ T, (a s / Pv) := by rw [Finset.mul_sum]
    _ = Pv ^ N * ∏ s ∈ Λ, (1 + a s / Pv) := by rw [Finset.prod_one_add]

/-! ### Steps 4 and 5: the partition function -/

open scoped Classical in
/-- One occupied-atom term of `𝒵`. -/
theorem term_le [∀ k, MeasurableSpace (X k)] (m : ∀ k, Measure (X k)) [∀ k, SigmaFinite (m k)]
    (c : P → κ → ℝ) (φ : P → ∀ k, X k → ℂ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α K ε : ℝ} (hb : 0 < b)
    (hρ : ∀ p j, BallMajA (ρ p j) b A α) (hK : 0 < K) (hε : 0 < ε)
    (hneg : ∀ p k l x y, c p k * c p l < 0 → 2 * ε ≤ ‖φ p k x - φ p l y‖)
    (W Wa : ∀ k, X k → ℝ) (hW : ∀ k x, 0 ≤ W k x) (hWa : ∀ k x, 0 ≤ Wa k x)
    (N : κ → ℕ) (Pk : κ → ℝ)
    (hint : ∀ k, Integrable (fun x => W k x * siteWt ρ w φ c K (gammaDef c N ρ w K) k x) (m k))
    (hPk : ∀ k, ∫ x, W k x * siteWt ρ w φ c K (gammaDef c N ρ w K) k x ∂(m k) ≤ Pk k)
    (S : ∀ k, Finset (X k)) (hS : ∀ k, (S k).card ≤ N k) :
    (∏ k, ∏ s ∈ S k, Wa k s) *
      ∫ x : (∀ k, Fin (N k - (S k).card) → X k),
        (∏ k, ∏ l, W k (x k l)) *
          interaction (fun p (a : Part X (fun k => N k - (S k).card) S) => c p a.1)
            (fun p a => φ p a.1 (ptOf x a))
        ∂(Measure.pi fun k => Measure.pi fun _ => m k) ≤
    Real.exp (logB c N ρ w A α K ε) * (1 + b + ε) ^ gammaDef c N ρ w K *
      ∏ k, ((∏ s ∈ S k, (Wa k s * siteWt ρ w φ c K (gammaDef c N ρ w K) k s)) *
        Pk k ^ (N k - (S k).card)) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gammaDef c N ρ w K := ⟨_, rfl⟩
  rw [← hγ] at hint hPk ⊢
  obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = Real.exp (logB c N ρ w A α K ε) * (1 + b + ε) ^ γ :=
    ⟨_, rfl⟩
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
  rw [← hBq]
  obtain ⟨g, hg⟩ : ∃ g : ∀ k, X k → ℝ, ∀ k x, g k x = siteWt ρ w φ c K γ k x :=
    ⟨fun k x => siteWt ρ w φ c K γ k x, fun _ _ => rfl⟩
  have hg0 : ∀ k x, 0 ≤ g k x := fun k x => by rw [hg]; exact siteWt_nonneg _ _ _ _ _ _ _ _
  simp only [← hg] at hint hPk ⊢
  have hM : ∀ k, (N k - (S k).card) + (S k).card = N k := fun k => Nat.sub_add_cancel (hS k)
  have hdomint : Integrable (fun x : (∀ k, Fin (N k - (S k).card) → X k) =>
      ∏ k, ∏ l, (W k (x k l) * g k (x k l))) (Measure.pi fun k => Measure.pi fun _ => m k) :=
    Integrable.fintype_prod_dep (f := fun k (y : Fin (N k - (S k).card) → X k) =>
      ∏ l, (W k (y l) * g k (y l))) (fun k => Integrable.fintype_prod (f := fun _ z =>
        W k z * g k z) (fun _ => hint k))
  have hdom : ∫ x : (∀ k, Fin (N k - (S k).card) → X k),
      ∏ k, ∏ l, (W k (x k l) * g k (x k l)) ∂(Measure.pi fun k => Measure.pi fun _ => m k) =
      ∏ k, (∫ z, W k z * g k z ∂(m k)) ^ (N k - (S k).card) := by
    rw [integral_fintype_prod_eq_prod (f := fun k (y : Fin (N k - (S k).card) → X k) =>
      ∏ l, (W k (y l) * g k (y l)))]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [integral_fintype_prod_eq_pow (f := fun z => W k z * g k z), Fintype.card_fin]
  have hpt : ∀ x : (∀ k, Fin (N k - (S k).card) → X k),
      (∏ k, ∏ l, W k (x k l)) *
          interaction (fun p (a : Part X (fun k => N k - (S k).card) S) => c p a.1)
            (fun p a => φ p a.1 (ptOf x a)) ≤
        (Bq * ∏ k, ∏ s ∈ S k, g k s) * ∏ k, ∏ l, (W k (x k l) * g k (x k l)) := by
    intro x
    have h1 := integrand_le (S := S) hM c φ ρ w hb hρ hK hε hneg x
    rw [← hγ, ← hBq] at h1
    simp only [← hg] at h1
    rw [prod_part (S := S) g x] at h1
    have hW0 : 0 ≤ ∏ k, ∏ l, W k (x k l) :=
      Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => hW k (x k l)
    have h2 := mul_le_mul_of_nonneg_left h1 hW0
    refine h2.trans (le_of_eq ?_)
    simp only [Finset.prod_mul_distrib]
    ring
  have hF0 : ∀ x : (∀ k, Fin (N k - (S k).card) → X k),
      0 ≤ (∏ k, ∏ l, W k (x k l)) *
          interaction (fun p (a : Part X (fun k => N k - (S k).card) S) => c p a.1)
            (fun p a => φ p a.1 (ptOf x a)) := fun x =>
    mul_nonneg (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => hW k (x k l))
      (interaction_nonneg _ _)
  have hmono := integral_mono_of_nonneg (μ := Measure.pi fun k => Measure.pi fun _ => m k)
    (Filter.Eventually.of_forall hF0) (hdomint.const_mul (Bq * ∏ k, ∏ s ∈ S k, g k s))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, hdom] at hmono
  have hI0 : ∀ k, 0 ≤ ∫ z, W k z * g k z ∂(m k) := fun k =>
    integral_nonneg fun z => mul_nonneg (hW k z) (hg0 k z)
  have hgp : 0 ≤ ∏ k, ∏ s ∈ S k, g k s :=
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun s _ => hg0 k s
  have hWp : 0 ≤ ∏ k, ∏ s ∈ S k, Wa k s :=
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun s _ => hWa k s
  have hprodle : ∏ k, (∫ z, W k z * g k z ∂(m k)) ^ (N k - (S k).card) ≤
      ∏ k, Pk k ^ (N k - (S k).card) :=
    Finset.prod_le_prod₀ (fun k _ => pow_nonneg (hI0 k) _)
      (fun k _ => pow_le_pow_left₀ (hI0 k) (hPk k) _)
  calc _ ≤ (∏ k, ∏ s ∈ S k, Wa k s) * ((Bq * ∏ k, ∏ s ∈ S k, g k s) *
          ∏ k, Pk k ^ (N k - (S k).card)) :=
        mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hprodle
          (mul_nonneg hBq0 hgp))) hWp
    _ = Bq * ∏ k, ((∏ s ∈ S k, (Wa k s * g k s)) * Pk k ^ (N k - (S k).card)) := by
        simp only [Finset.prod_mul_distrib]
        ring

open scoped Classical in
/-- **Theorem A, the partition-function bound (steps 3 to 5).** -/
theorem partitionZ_le [∀ k, MeasurableSpace (X k)] (m : ∀ k, Measure (X k))
    [∀ k, SigmaFinite (m k)]
    (c : P → κ → ℝ) (φ : P → ∀ k, X k → ℂ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α K ε : ℝ} (hb : 0 < b)
    (hρ : ∀ p j, BallMajA (ρ p j) b A α) (hK : 0 < K) (hε : 0 < ε)
    (hneg : ∀ p k l x y, c p k * c p l < 0 → 2 * ε ≤ ‖φ p k x - φ p l y‖)
    (W Wa : ∀ k, X k → ℝ) (hW : ∀ k x, 0 ≤ W k x) (hWa : ∀ k x, 0 ≤ Wa k x)
    (N : κ → ℕ) (Λ : ∀ k, Finset (X k)) (Pk : κ → ℝ) (hP0 : ∀ k, 0 < Pk k)
    (hint : ∀ k, Integrable (fun x => W k x * siteWt ρ w φ c K (gammaDef c N ρ w K) k x) (m k))
    (hPk : ∀ k, ∫ x, W k x * siteWt ρ w φ c K (gammaDef c N ρ w K) k x ∂(m k) ≤ Pk k) :
    partitionZ m φ c W Wa N Λ ≤
      Real.exp (logB c N ρ w A α K ε) * (1 + b + ε) ^ gammaDef c N ρ w K *
        ∏ k, (Pk k ^ N k * ∏ s ∈ Λ k,
          (1 + Wa k s * siteWt ρ w φ c K (gammaDef c N ρ w K) k s / Pk k)) := by
  obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = Real.exp (logB c N ρ w A α K ε) *
      (1 + b + ε) ^ gammaDef c N ρ w K := ⟨_, rfl⟩
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
  rw [← hBq]
  unfold partitionZ
  calc _ ≤ ∑ S ∈ Fintype.piFinset (fun k => (Λ k).powerset.filter (fun s => s.card ≤ N k)),
        Bq * ∏ k, ((∏ s ∈ S k, (Wa k s * siteWt ρ w φ c K (gammaDef c N ρ w K) k s)) *
          Pk k ^ (N k - (S k).card)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS' : ∀ k, (S k).card ≤ N k := fun k =>
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hS k)).2
        have := term_le m c φ ρ w hb hρ hK hε hneg W Wa hW hWa N Pk hint hPk S hS'
        rw [← hBq] at this
        exact this
    _ = Bq * ∏ k, ∑ T ∈ (Λ k).powerset.filter (fun T => T.card ≤ N k),
          ((∏ s ∈ T, (Wa k s * siteWt ρ w φ c K (gammaDef c N ρ w K) k s)) *
            Pk k ^ (N k - T.card)) := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun k _ => Finset.sum_nonneg fun T _ => mul_nonneg (Finset.prod_nonneg
            fun s _ => mul_nonneg (hWa k s) (siteWt_nonneg _ _ _ _ _ _ _ _))
            (pow_nonneg (hP0 k).le _))
          (fun k _ => atom_sum_le (Λ k) (fun s => Wa k s * siteWt ρ w φ c K
            (gammaDef c N ρ w K) k s) (fun s => mul_nonneg (hWa k s)
            (siteWt_nonneg _ _ _ _ _ _ _ _)) (hP0 k) (N k))) hBq0

end CatalanCore.Decay.WeakGas
