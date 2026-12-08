module

public import CatalanCore.Decay.Confluent.Gas
public import CatalanCore.Decay.TheoremA

@[expose] public section

/-!
# Theorem A (weak duality) for lattice sites holding a confluent pair (DE-P1J)

`weak_duality_vector_confluent` is `TheoremA.weak_duality_vector` for `partitionZConf`
(`Confluent/Gas`): a lattice site of a confluent coset (jet order 1) may carry 0, 1 or 2 particles,
two particles at one site take the factor `ε = n^{-2/α}` in place of their distance (`ε = n⁻²`
for `α = 1`; EP-SPEC 2.1).  The dual value is the same `dualValue T ℓ d (Qval w ρ)`; the atom
deficit `d` is now read over the slots (capacity-weighted), `WeakHypConf.H4`.  The clearance (C) is
stated on the supports only (contour `Γ k` and lattice `Λ n k`), as in B3 and EP-SPEC 1.0.
Nothing in `Decay/TheoremA`, `Decay/WeakGas` is edited.
-/

open MeasureTheory Set Real Filter CatalanCore.Zeta5.Energy CatalanCore.Decay.ComplexEnergy
  CatalanCore.Decay.SignedEnergy CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA

namespace CatalanCore.Decay.Confluent

universe u

variable {κ P J : Type} [Fintype κ] [DecidableEq κ] [Fintype P] [Fintype J]
  {X : κ → Type u} [∀ k, MeasurableSpace (X k)]

open scoped Classical in
lemma partitionZConf_nonneg {ε : ℝ} (hε : 0 ≤ ε) (m : ∀ k, Measure (X k))
    (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ)
    (W Wa : ∀ k, X k → ℝ) (hW : ∀ k x, 0 ≤ W k x) (hWa : ∀ k x, 0 ≤ Wa k x) (N : κ → ℕ)
    (Λ Λc : ∀ k, Finset (X k)) : 0 ≤ partitionZConf ε m φ c W Wa N Λ Λc := by
  unfold partitionZConf
  exact Finset.sum_nonneg fun T _ => mul_nonneg
    (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun s _ => hWa k s.1)
    (integral_nonneg fun x => mul_nonneg
      (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => hW k (x k l))
      (interactionConf_nonneg hε _ _ _))

/-- The hypotheses of `WeakHyp` for lattice sites that may hold a confluent pair.  The sites of
`Λ n k` form the lattice, those of `Λc n k` carry a second particle (capacity 2).  `atoms_card`
counts slots (`≤ 2 |Λ|`) and (H4) is the capacity-weighted one-sided Riemann sum: the slots of a
confluent site count twice.  `Γ k` is the contour of species `k` (`Γ_ae`: `m k` lives on it); the
clearance (C) is required on the supports `Γ k ∪ Λ n k` only (B3 (C), EP-SPEC 1.0). -/
structure WeakHypConf (m : ∀ k, Measure (X k)) (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ)
    (V a : ∀ k, X k → ℝ) (ρ : P → J → Measure ℂ) (w : P → J → ℝ) (b A α : ℝ)
    (T ℓ d : κ → ℝ) (N : ℕ → κ → ℕ) (CN : ℝ) (Λ Λc : ℕ → ∀ k, Finset (X k))
    (Γ : ∀ k, Set (X k)) (C0 RΛ d0 : ℝ) : Prop where
  b_pos : 0 < b
  α_pos : 0 < α
  A_nonneg : 0 ≤ A
  ball : ∀ p j, BallMajA (ρ p j) b A α
  neutral : ∀ p, ∑ j, w p j * (ρ p j).real Set.univ = ∑ k, c p k * T k
  N_close : ∀ (n : ℕ) k, |(N n k : ℝ) - n * T k| ≤ CN
  CN_nonneg : 0 ≤ CN
  φ_meas : ∀ p k, Measurable (φ p k)
  V_meas : ∀ k, Measurable (V k)
  Γ_ae : ∀ k, ∀ᵐ x ∂(m k), x ∈ Γ k
  H2 : ∀ k, ∀ᵐ x ∂(m k), ℓ k ≤ fieldPhi V c w ρ φ k x
  H3 : ∃ θ > 0, ∀ k, Integrable (fun x => Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) *
    ∏ p, (1 + ‖φ p k x‖) ^ defectBound c CN) (m k)
  atoms_card : ∀ (n : ℕ) k, ((slotSites (Λ n k) (Λc n k)).card : ℝ) ≤ C0 * n
  C0_nonneg : 0 ≤ C0
  atoms_bdd : ∀ (n : ℕ) k s, s ∈ Λ n k → ∀ p, ‖φ p k s‖ ≤ RΛ
  H4 : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k,
    ∑ s ∈ slotSites (Λ n k) (Λc n k), max (ℓ k - fieldPhi a c w ρ φ k s.1) 0 ≤ n * (d k + δ)
  d0_pos : 0 < d0
  clear : ∀ (n : ℕ) p k l x y, c p k * c p l < 0 → x ∈ Γ k ∪ (Λ n k : Set (X k)) →
    y ∈ Γ l ∪ (Λ n l : Set (X l)) → d0 ≤ ‖φ p k x - φ p l y‖

/-- **Theorem A, partition-function bound, confluent pairs.**  Under `WeakHypConf`, for every `δ > 0` there are constants
with `𝒵_n ≤ exp (-n² (D - |κ| δ) + c₁ n log n + c₂ n + c₃)` for all large `n`, `D = dualValue`. -/
theorem Z_bound_conf (m : ∀ k, Measure (X k)) [∀ k, SigmaFinite (m k)] (φ : P → ∀ k, X k → ℂ)
    (c : P → κ → ℝ) (V a : ∀ k, X k → ℝ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α : ℝ} (T ℓ d : κ → ℝ)
    (N : ℕ → κ → ℕ) {CN : ℝ} (Λ Λc : ℕ → ∀ k, Finset (X k)) (Gm : ∀ k, Set (X k))
    {C0 RΛ d0 : ℝ}
    (h : WeakHypConf m φ c V a ρ w b A α T ℓ d N CN Λ Λc Gm C0 RΛ d0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c1 c2 c3 : ℝ, ∀ᶠ n : ℕ in atTop,
      partitionZConf (((n : ℝ) ^ (2 / α))⁻¹) m φ c (fun k x => Real.exp (-(n : ℝ) * V k x))
          (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n) (Λc n) ≤
        Real.exp (-(n : ℝ) ^ 2 * (dualValue T ℓ d (Qval w ρ) - Fintype.card κ * δ) +
          (c1 * n * Real.log n + c2 * n + c3)) := by
  obtain ⟨θ, hθ, hint⟩ := h.H3
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = defectBound c CN := ⟨_, rfl⟩
  rw [← hΓ] at hint
  have hΓ0 : 0 ≤ Γ := by
    rw [hΓ]; exact Finset.sum_nonneg fun p _ => sq_nonneg _
  obtain ⟨Ck, hCk⟩ : ∃ Ck : κ → ℝ, ∀ k, Ck k = ∫ x, Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) *
      ∏ p, (1 + ‖φ p k x‖) ^ Γ ∂(m k) := ⟨_, fun _ => rfl⟩
  have hCk0 : ∀ k, 0 ≤ Ck k := fun k => by
    rw [hCk]
    exact integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun p _ =>
      Real.rpow_nonneg (by linarith [norm_nonneg (φ p k x)]) _)
  obtain ⟨Cp, hCp⟩ : ∃ Cp : κ → ℝ, ∀ k, Cp k = Ck k + 1 := ⟨_, fun _ => rfl⟩
  have hCp1 : ∀ k, 1 ≤ Cp k := fun k => by rw [hCp]; linarith [hCk0 k]
  obtain ⟨Mpi, hMpi⟩ : ∃ Mpi : ℝ, Mpi = ((1 + max RΛ 0) ^ Γ) ^ Fintype.card P := ⟨_, rfl⟩
  have hMpi0 : 0 ≤ Mpi := by
    rw [hMpi]; exact pow_nonneg (Real.rpow_nonneg (by positivity) _) _
  obtain ⟨c1, c3a, hlogB⟩ := logB_le c ρ w (A := A) h.α_pos h.A_nonneg T h.CN_nonneg
  obtain ⟨q, hq⟩ : ∃ q : κ → ℝ, ∀ k, q k = CN * |ℓ k| + |T k| * Real.log (Cp k) +
      C0 * Real.log (2 * max 1 (Mpi / Cp k)) := ⟨_, fun _ => rfl⟩
  refine ⟨c1, ∑ k, q k, c3a + Real.log (2 + b) * Γ + CN * ∑ k, Real.log (Cp k), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈θ⌉₊,
    eventually_ge_atTop ⌈(2 / d0) ^ (α / 2)⌉₊, h.H4 δ hδ] with n hn1 hnθ hnε hH4
  have hnn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hα := h.α_pos
  have hθn : θ ≤ (n : ℝ) := (Nat.le_ceil θ).trans (by exact_mod_cast hnθ)
  set ε : ℝ := (((n : ℝ) ^ (2 / α))⁻¹) with hεdef
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / α) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact inv_le_one_of_one_le₀ hrpow1
  have hε2 : 2 * ε ≤ d0 := by
    have hd0 := h.d0_pos
    have hge : (2 / d0) ^ (α / 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnε)
    have h1 : 2 / d0 ≤ (n : ℝ) ^ (2 / α) := by
      have := Real.rpow_le_rpow (by positivity) hge (by positivity : (0 : ℝ) ≤ 2 / α)
      rwa [← Real.rpow_mul (by positivity), show α / 2 * (2 / α) = 1 by field_simp,
        Real.rpow_one] at this
    have h2 : ε ≤ d0 / 2 := by
      rw [hεdef]
      calc ((n : ℝ) ^ (2 / α))⁻¹ ≤ (2 / d0)⁻¹ := inv_anti₀ (by positivity) h1
        _ = d0 / 2 := inv_div _ _
    linarith
  set γ : ℝ := gammaDef c (N n) ρ w (n : ℝ) with hγ
  have hγΓ : γ ≤ Γ := by
    rw [hγ, hΓ]; exact gammaDef_le c (N n) ρ w hnn0 T CN h.neutral (h.N_close n)
  have hγ0 : 0 ≤ γ := Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbase : ∀ k x p, 0 ≤ 1 + ‖φ p k x‖ := fun k x p => by linarith [norm_nonneg (φ p k x)]
  have hdom : ∀ k, ∀ᵐ x ∂(m k), Real.exp (-(n : ℝ) * fieldPhi V c w ρ φ k x) * ∏ p, (1 + ‖φ p k x‖) ^ γ ≤
      Real.exp (-(n : ℝ) * ℓ k) * (Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) *
        ∏ p, (1 + ‖φ p k x‖) ^ Γ) := by
    intro k
    filter_upwards [h.H2 k] with x hΦ
    have h1 : Real.exp (-(n : ℝ) * fieldPhi V c w ρ φ k x) ≤
        Real.exp (-(n : ℝ) * ℓ k) * Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr hθn) (sub_nonneg.mpr hΦ)]
    have h2 : ∏ p, (1 + ‖φ p k x‖) ^ γ ≤ ∏ p, (1 + ‖φ p k x‖) ^ Γ :=
      Finset.prod_le_prod₀ (fun p _ => Real.rpow_nonneg (hbase k x p) _)
        (fun p _ => Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (φ p k x)]) hγΓ)
    calc _ ≤ (Real.exp (-(n : ℝ) * ℓ k) * Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k))) *
          ∏ p, (1 + ‖φ p k x‖) ^ Γ :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (hbase k x p) _)
          (by positivity)
      _ = _ := by ring
  have hintW : ∀ k, Integrable (fun x => Real.exp (-(n : ℝ) * V k x) *
      siteWt ρ w φ c (n : ℝ) γ k x) (m k) := by
    intro k
    refine Integrable.mono' ((hint k).const_mul (Real.exp (-(n : ℝ) * ℓ k))) ?_ ?_
    · exact ((Real.measurable_exp.comp (measurable_const.mul (h.V_meas k))).mul
        (measurable_siteWt ρ w φ h.φ_meas c _ _ k)).aestronglyMeasurable
    · filter_upwards [hdom k] with x hdomX
      rw [weight_eq, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (hbase k x p) _))]
      exact hdomX
  have hPk : ∀ k, ∫ x, Real.exp (-(n : ℝ) * V k x) * siteWt ρ w φ c (n : ℝ) γ k x ∂(m k) ≤
      Cp k * Real.exp (-(n : ℝ) * ℓ k) := by
    intro k
    have h1 : ∫ x, Real.exp (-(n : ℝ) * V k x) * siteWt ρ w φ c (n : ℝ) γ k x ∂(m k) ≤
        ∫ x, Real.exp (-(n : ℝ) * ℓ k) * (Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) *
          ∏ p, (1 + ‖φ p k x‖) ^ Γ) ∂(m k) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
        (siteWt_nonneg _ _ _ _ _ _ _ _)) ((hint k).const_mul _) ?_
      filter_upwards [hdom k] with x hdomX
      beta_reduce
      rw [weight_eq]; exact hdomX
    rw [integral_const_mul, ← hCk k] at h1
    calc _ ≤ Real.exp (-(n : ℝ) * ℓ k) * Ck k := h1
      _ ≤ Real.exp (-(n : ℝ) * ℓ k) * (Ck k + 1) := by
          nlinarith [Real.exp_pos (-(n : ℝ) * ℓ k)]
      _ = Cp k * Real.exp (-(n : ℝ) * ℓ k) := by rw [hCp]; ring
  have hZ := partitionZConf_le m c φ ρ w (b := b) (A := A) (α := α) (K := (n : ℝ)) (ε := ε)
    h.b_pos h.ball hnn0 hε0
    (fun k => Gm k ∪ (Λ n k : Set (X k)))
    (fun p k l x y hx hy hneg => by have := h.clear n p k l x y hneg hx hy; linarith)
    (fun k x => Real.exp (-(n : ℝ) * V k x)) (fun k x => Real.exp (-(n : ℝ) * a k x))
    (fun k x => (Real.exp_pos _).le) (fun k x => (Real.exp_pos _).le) (N n) (Λ n) (Λc n)
    (fun k s hs => Or.inr (Finset.mem_coe.mpr hs))
    (fun k => (h.Γ_ae k).mono fun x hx => Or.inl hx)
    (fun k => Cp k * Real.exp (-(n : ℝ) * ℓ k))
    (fun k => mul_pos (by linarith [hCp1 k]) (Real.exp_pos _)) hintW hPk
  have hspec : ∀ k, (Cp k * Real.exp (-(n : ℝ) * ℓ k)) ^ N n k *
      ∏ s ∈ slotSites (Λ n k) (Λc n k), (1 + Real.exp (-(n : ℝ) * a k s.1) * siteWt ρ w φ c (n : ℝ) γ k s.1 /
        (Cp k * Real.exp (-(n : ℝ) * ℓ k))) ≤
      Real.exp (-(n : ℝ) ^ 2 * T k * ℓ k + (n : ℝ) ^ 2 * (d k + δ) +
        ((n : ℝ) * q k + CN * Real.log (Cp k))) := by
    intro k
    rw [hq k]
    refine species_le (M := Mpi) (ℓ := ℓ k) (T := T k) (d := d k) (δ := δ) (C0 := C0)
      (CN := CN) (n := (n : ℝ)) (slotSites (Λ n k) (Λc n k)) (fun s => fieldPhi a c w ρ φ k s.1)
      (fun s => Real.exp (-(n : ℝ) * a k s.1) * siteWt ρ w φ c (n : ℝ) γ k s.1)
      (fun s => mul_nonneg (Real.exp_pos _).le (siteWt_nonneg _ _ _ _ _ _ _ _)) (hCp1 k)
      (N n k) hnn0 ?_ (h.N_close n k) h.C0_nonneg (h.atoms_card n k) (hH4 k)
    intro s hs
    have hs1 := (mem_slotSites.mp hs).1
    rw [weight_eq]
    have hprod : ∏ p, (1 + ‖φ p k s.1‖) ^ γ ≤ Mpi := by
      have e : ∏ p : P, ((1 + max RΛ 0) ^ Γ) = Mpi := by
        rw [hMpi, Finset.prod_const, Finset.card_univ]
      rw [← e]
      refine Finset.prod_le_prod₀ (fun p _ => Real.rpow_nonneg (hbase k s.1 p) _) (fun p _ => ?_)
      calc (1 + ‖φ p k s.1‖) ^ γ ≤ (1 + ‖φ p k s.1‖) ^ Γ :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (φ p k s.1)]) hγΓ
        _ ≤ (1 + max RΛ 0) ^ Γ := Real.rpow_le_rpow (hbase k s.1 p)
            (by linarith [h.atoms_bdd n k s.1 hs1 p, le_max_left RΛ 0]) hΓ0
    calc Real.exp (-(n : ℝ) * fieldPhi a c w ρ φ k s.1) * ∏ p, (1 + ‖φ p k s.1‖) ^ γ
        ≤ Real.exp (-(n : ℝ) * fieldPhi a c w ρ φ k s.1) * Mpi :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = _ := by ring
  have hfacnn : ∀ k, 0 ≤ (Cp k * Real.exp (-(n : ℝ) * ℓ k)) ^ N n k *
      ∏ s ∈ slotSites (Λ n k) (Λc n k), (1 + Real.exp (-(n : ℝ) * a k s.1) * siteWt ρ w φ c (n : ℝ) γ k s.1 /
        (Cp k * Real.exp (-(n : ℝ) * ℓ k))) := fun k => by
    have hP : 0 < Cp k * Real.exp (-(n : ℝ) * ℓ k) :=
      mul_pos (by linarith [hCp1 k]) (Real.exp_pos _)
    exact mul_nonneg (pow_nonneg hP.le _) (Finset.prod_nonneg fun s _ => by
      have := div_nonneg (mul_nonneg (Real.exp_pos (-(n : ℝ) * a k s.1)).le
        (siteWt_nonneg ρ w φ c (n : ℝ) γ k s.1)) hP.le
      linarith)
  have hprodle := Finset.prod_le_prod₀ (fun k (_ : k ∈ Finset.univ) => hfacnn k)
    (fun k _ => hspec k)
  have hBe : 0 ≤ Real.exp (logB c (N n) ρ w A α (n : ℝ) ε) * (1 + b + ε) ^ γ :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [h.b_pos]) _)
  have hZ2 := hZ.trans (mul_le_mul_of_nonneg_left hprodle hBe)
  rw [← Real.exp_sum] at hZ2
  have hB : Real.exp (logB c (N n) ρ w A α (n : ℝ) ε) ≤
      Real.exp ((n : ℝ) ^ 2 * Qval w ρ + c1 * n * Real.log n + c3a) :=
    Real.exp_le_exp.mpr (hlogB n (N n) hn1 (h.N_close n))
  have hrp : (1 + b + ε) ^ γ ≤ Real.exp (Real.log (2 + b) * Γ) := by
    calc (1 + b + ε) ^ γ ≤ (2 + b) ^ γ :=
          Real.rpow_le_rpow (by linarith [h.b_pos]) (by linarith) hγ0
      _ ≤ (2 + b) ^ Γ := Real.rpow_le_rpow_of_exponent_le (by linarith [h.b_pos]) hγΓ
      _ = Real.exp (Real.log (2 + b) * Γ) := Real.rpow_def_of_pos (by linarith [h.b_pos]) Γ
  have hSigE : ∑ k, (-(n : ℝ) ^ 2 * T k * ℓ k + (n : ℝ) ^ 2 * (d k + δ) +
      ((n : ℝ) * q k + CN * Real.log (Cp k))) =
      -(n : ℝ) ^ 2 * (∑ k, T k * ℓ k) + (n : ℝ) ^ 2 * (∑ k, d k) +
        (n : ℝ) ^ 2 * (Fintype.card κ * δ) + (n : ℝ) * (∑ k, q k) +
        CN * ∑ k, Real.log (Cp k) := by
    have e : ∀ k, -(n : ℝ) ^ 2 * T k * ℓ k + (n : ℝ) ^ 2 * (d k + δ) +
        ((n : ℝ) * q k + CN * Real.log (Cp k)) =
        -(n : ℝ) ^ 2 * (T k * ℓ k) + (n : ℝ) ^ 2 * d k + (n : ℝ) ^ 2 * δ + (n : ℝ) * q k +
          CN * Real.log (Cp k) := fun k => by ring
    rw [Finset.sum_congr rfl (fun k _ => e k)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  calc _ ≤ Real.exp (logB c (N n) ρ w A α (n : ℝ) ε) * (1 + b + ε) ^ γ *
        Real.exp (∑ k, (-(n : ℝ) ^ 2 * T k * ℓ k + (n : ℝ) ^ 2 * (d k + δ) +
          ((n : ℝ) * q k + CN * Real.log (Cp k)))) := hZ2
    _ ≤ Real.exp ((n : ℝ) ^ 2 * Qval w ρ + c1 * n * Real.log n + c3a) *
        Real.exp (Real.log (2 + b) * Γ) * Real.exp (∑ k, (-(n : ℝ) ^ 2 * T k * ℓ k +
          (n : ℝ) ^ 2 * (d k + δ) + ((n : ℝ) * q k + CN * Real.log (Cp k)))) :=
        mul_le_mul (mul_le_mul hB hrp (Real.rpow_nonneg (by linarith [h.b_pos]) _)
          (Real.exp_pos _).le) le_rfl (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, hSigE]
        congr 1
        unfold dualValue
        ring

/-- **Theorem A (weak duality, vector species, multiple planes, atom sets with confluent pairs, any
contour).**
Under `WeakHyp` (the paper's (H1) to (H4) and (C)) and (REP), `|Δ_n| ≤ e^{κ_n n²} A_n 𝒵_n` with
`limsup κ_n ≤ κ₀` and `log A_n = o(n²)`, one has for every `ε > 0` and all large `n`
`|Δ_n(u)| ≤ exp (-(D - κ₀ - ε) n²)`, uniformly in the parameter `u`; here
`D = dualValue T ℓ d (Qval w ρ) = ∑_k T_k ℓ_k - 𝒬(σ) - d(σ, ℓ)`.  This is the statement
`limsup n⁻² log |Δ_n| ≤ -D + κ₀`. -/
theorem weak_duality_vector_confluent (m : ∀ k, Measure (X k)) [∀ k, SigmaFinite (m k)]
    (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ) (V a : ∀ k, X k → ℝ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α : ℝ} (T ℓ d : κ → ℝ)
    (N : ℕ → κ → ℕ) {CN : ℝ} (Λ Λc : ℕ → ∀ k, Finset (X k)) (Γ : ∀ k, Set (X k))
    {C0 RΛ d0 : ℝ}
    (h : WeakHypConf m φ c V a ρ w b A α T ℓ d N CN Λ Λc Γ C0 RΛ d0)
    {U : Type*} (Δ : ℕ → U → ℝ) (Dom : ℕ → U → Prop) (κn An : ℕ → ℝ) (κ0 : ℝ)
    (hκ : ∀ η > 0, ∀ᶠ n : ℕ in atTop, κn n ≤ κ0 + η)
    (hA : ∀ η > 0, ∀ᶠ n : ℕ in atTop, An n ≤ Real.exp (η * (n : ℝ) ^ 2))
    (hA0 : ∀ n, 0 ≤ An n)
    (hREP : ∀ (n : ℕ) u, Dom n u → ‖Δ n u‖ ≤ Real.exp (κn n * (n : ℝ) ^ 2) * An n *
      partitionZConf (((n : ℝ) ^ (2 / α))⁻¹) m φ c (fun k x => Real.exp (-(n : ℝ) * V k x))
        (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n) (Λc n)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u, Dom n u →
      ‖Δ n u‖ ≤ Real.exp (-(dualValue T ℓ d (Qval w ρ) - κ0 - ε) * (n : ℝ) ^ 2) := by
  intro ε hε
  have hcard : (0 : ℝ) < Fintype.card κ + 1 := by positivity
  have hδ : 0 < ε / (2 * (Fintype.card κ + 1)) := by positivity
  obtain ⟨c1, c2, c3, hZ⟩ := Z_bound_conf m φ c V a ρ w T ℓ d N Λ Λc Γ h hδ
  filter_upwards [hZ, hκ (ε / 6) (by positivity), hA (ε / 6) (by positivity),
    eventually_remainder_le c1 c2 c3 (by positivity : 0 < ε / 6)] with n hZn hκn hAn hrem u hu
  have hε0 : (0 : ℝ) ≤ ((n : ℝ) ^ (2 / α))⁻¹ := by positivity
  have hZ0 : 0 ≤ partitionZConf (((n : ℝ) ^ (2 / α))⁻¹) m φ c
      (fun k x => Real.exp (-(n : ℝ) * V k x))
      (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n) (Λc n) :=
    partitionZConf_nonneg hε0 m φ c _ _ (fun k x => (Real.exp_pos _).le)
      (fun k x => (Real.exp_pos _).le) (N n) (Λ n) (Λc n)
  have hsmall : (Fintype.card κ : ℝ) * (ε / (2 * (Fintype.card κ + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hε, (Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ Fintype.card κ)]
  calc ‖Δ n u‖ ≤ Real.exp (κn n * (n : ℝ) ^ 2) * An n * _ := hREP n u hu
    _ ≤ Real.exp ((κ0 + ε / 6) * (n : ℝ) ^ 2) * Real.exp (ε / 6 * (n : ℝ) ^ 2) *
        Real.exp (-(n : ℝ) ^ 2 * (dualValue T ℓ d (Qval w ρ) -
          Fintype.card κ * (ε / (2 * (Fintype.card κ + 1)))) +
          (c1 * n * Real.log n + c2 * n + c3)) :=
        mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκn
          (sq_nonneg _))) hAn (hA0 n) (Real.exp_pos _).le) hZn hZ0 (by positivity)
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hrem, mul_le_mul_of_nonneg_left hsmall (sq_nonneg (n : ℝ))]

end CatalanCore.Decay.Confluent
