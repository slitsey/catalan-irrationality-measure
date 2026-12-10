module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXCum

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative: the `F' dz` row in the chart radius

At the end of a tail, in the chart radius `ρ ∈ (0, 1]`, let `v(ρ) = F'` with `v' = g = lauG q body τs ρ` (the
pulled-back second differential) and `zA(ρ) = a₀ + w ρ^s` (`s = e` at a chord end, `s = -e` at a ray end) the leg
point. Integration by parts gives `J(δ) = ∫_δ^1 v zA' = w v₁ (1 - δ^s) + w (δ^s Γ(δ) - M(δ))` with
`Γ = ∫_δ^1 g`, `M = ∫_δ^1 g ρ^s`; with the expansions of `Γ` and `M` (`cum_exp`) the constant term of `J` is
explicit. -/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset Complex

/-- Integration by parts on `[δ, 1]` for a function `v` with derivative `g` and a function `U` with derivative `Up`. -/
theorem row_ident {v g U Up : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hvc : ContinuousOn v (Set.Ioc 0 1)) (hv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (g ρ) ρ)
    (hgc : ContinuousOn g (Set.Ioc 0 1)) (hUc : ContinuousOn U (Set.Ioc 0 1))
    (hU : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt U (Up ρ) ρ) (hUpc : ContinuousOn Up (Set.Ioc 0 1)) :
    ∫ ρ in δ..1, v ρ * Up ρ =
      v 1 * U 1 - (v 1 - ∫ ρ in δ..1, g ρ) * U δ - ∫ ρ in δ..1, g ρ * U ρ := by
  have hsub : Set.Icc δ 1 ⊆ Set.Ioc 0 1 := fun ρ hρ => ⟨lt_of_lt_of_le hδ hρ.1, hρ.2⟩
  have hsubo : Set.Ioo δ 1 ⊆ Set.Ioo 0 1 := fun ρ hρ => ⟨lt_trans hδ hρ.1, hρ.2⟩
  have hI : ∀ {f : ℝ → ℂ}, ContinuousOn f (Set.Ioc 0 1) → IntervalIntegrable f volume δ 1 := fun hf =>
    (hf.mono hsub).intervalIntegrable_of_Icc hδ1
  -- the value of `v` at `δ`
  have hvδ : v 1 - v δ = ∫ ρ in δ..1, g ρ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ1 (hvc.mono hsub)
      (fun ρ hρ => hv ρ (hsubo hρ)) (hI hgc)).symm
  -- the product rule
  have hder_c : ContinuousOn (fun ρ => g ρ * U ρ + v ρ * Up ρ) (Set.Ioc 0 1) :=
    (hgc.mul hUc).add (hvc.mul hUpc)
  have hprod : ∫ ρ in δ..1, (g ρ * U ρ + v ρ * Up ρ) = v 1 * U 1 - v δ * U δ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun ρ => v ρ * U ρ) hδ1
      ((hvc.mul hUc).mono hsub) (fun ρ hρ => ?_) (hI hder_c)
    exact (hv ρ (hsubo hρ)).mul (hU ρ (hsubo hρ))
  have h1 : IntervalIntegrable (fun ρ => g ρ * U ρ) volume δ 1 := hI (hgc.mul hUc)
  have h2 : IntervalIntegrable (fun ρ => v ρ * Up ρ) volume δ 1 := hI (hvc.mul hUpc)
  rw [intervalIntegral.integral_add h1 h2] at hprod
  have : v δ = v 1 - ∫ ρ in δ..1, g ρ := by linear_combination -hvδ
  rw [this] at hprod
  linear_combination hprod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `F' dz` row at an end: the expansion of `J(δ) = ∫_δ^1 v zA'`, `zA = a₀ + w ρ^s`, with its constant term. -/
theorem row0_exp (F G : CircleFam E) {x : E} (hx : x ∈ F.C) (hxG : x ∈ G.C) (q q' : ℕ) {s : ℤ}
    (hs : s ≠ 0) (S w v₁ : ℂ) {v : ℝ → ℂ} (hvc : ContinuousOn v (Set.Ioc 0 1))
    (hv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (lauG q (F.body x) (F.τs x) ρ) ρ) (hv1 : v 1 = v₁)
    (hM : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ s =
      S * lauG q' (G.body x) (G.τs x) ρ) :
    ∃ c d : ℤ → ℂ, Exp (fun δ => ∫ ρ in δ..1, v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1))) c d 1 ∧
      c 0 = v₁ * w + w * cumC F q (-s).toNat x (-s) - w * S * cumC G q' 0 x 0 ∧
      d 0 = -(w * S * cumD G q' x 0) ∧
      c (-s) = w * cumC F q (-s).toNat x (-s - s) - w * S * cumC G q' 0 x (-s) ∧ d (-s) = 0 := by
  classical
  set N : ℕ := (-s).toNat with hN
  have hNs : (1 : ℤ) ≤ (N : ℤ) + 1 + s := by omega
  have hgc : ContinuousOn (lauG q (F.body x) (F.τs x)) (Set.Ioc 0 1) :=
    (F.lauG_cont q hx).mono (fun ρ hρ => hρ)
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hUc : ContinuousOn (fun ρ : ℝ => w * (ρ : ℂ) ^ s) (Set.Ioc 0 1) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ s fun ρ hρ => Or.inl (hρc ρ hρ))
  have hUpc : ContinuousOn (fun ρ : ℝ => w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) (Set.Ioc 0 1) :=
    (continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ (s - 1) fun ρ hρ =>
      Or.inl (hρc ρ hρ)))
  have hU : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ : ℝ => w * (ρ : ℂ) ^ s)
      (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) ρ := by
    intro ρ hρ
    have h := ((hasDerivAt_zpow s (ρ : ℂ) (Or.inl (hρc ρ ⟨hρ.1, hρ.2.le⟩))).comp_ofReal).const_mul w
    convert h using 1
    ring
  -- the exact form of `J`
  have hfun : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ ρ in δ..1, v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) =
        (w * v₁) * (δ : ℂ) ^ (0 : ℤ) + (-(v₁ * w)) * (δ : ℂ) ^ s +
          w * ((δ : ℂ) ^ s * ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) +
          (-(w * S)) * ∫ ρ in δ..1, lauG q' (G.body x) (G.τs x) ρ := by
    intro δ hδ hδ1
    have hsub : Set.Icc δ 1 ⊆ Set.Ioc 0 1 := fun ρ hρ => ⟨lt_of_lt_of_le hδ hρ.1, hρ.2⟩
    have hI : ∀ {f : ℝ → ℂ}, ContinuousOn f (Set.Ioc 0 1) → IntervalIntegrable f volume δ 1 := fun hf =>
      (hf.mono hsub).intervalIntegrable_of_Icc hδ1
    have h1 := row_ident hδ hδ1 hvc hv hgc hUc hU hUpc
    rw [h1, hv1]
    have hM' : ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ * (w * (ρ : ℂ) ^ s) =
        w * (S * ∫ ρ in δ..1, lauG q' (G.body x) (G.τs x) ρ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
      rw [Set.uIcc_of_le hδ1] at hρ
      have := hM ρ (hsub hρ)
      linear_combination w * this
    rw [hM']
    simp only [Complex.ofReal_one, one_zpow, zpow_zero]
    ring
  -- the expansions
  have E1 := exp_monomial (0 : ℤ) (w * v₁) 1
  have E2 := exp_monomial s (-(v₁ * w)) 1
  have E3 := exp_smul (exp_mul_zpow (cum_exp F q N hx) s) w
  have E4 := exp_smul (cum_exp G q' 0 hxG) (-(w * S))
  have hsum := exp_add (exp_add (exp_add E1 E2) E3) E4
  have hr : (1 : ℤ) ≤ min (min (min 1 1) ((N : ℤ) + 1 + s)) (((0 : ℕ) : ℤ) + 1) := by
    refine le_min (le_min (le_min le_rfl le_rfl) hNs) (by simp)
  have hE := exp_congr (fun δ hδ hδ1 => (hfun δ hδ hδ1).symm) (fun m => rfl) (fun m => rfl)
    (exp_mono hsum hr)
  have hns : (-s) ≠ s := fun h => hs (by omega)
  have hn2 : -s - s ≠ 0 := fun h => hs (by omega)
  refine ⟨_, _, hE, ?_, ?_, ?_, ?_⟩
  · simp [Pi.single_apply, Ne.symm hs]
    try ring
  · simp [cumD, Pi.single_apply, Ne.symm hs, Ne.symm (neg_ne_zero.2 hs)]
    try ring
  · simp [Pi.single_apply, neg_ne_zero.2 hs, hns]
    try ring
  · simp [cumD, Pi.single_apply, neg_ne_zero.2 hs, hns, hn2]

/-- The `F' dz` row at an end: the expansion of `J(δ) = ∫_δ^1 v zA'`, `zA = a₀ + w ρ^s`, with its constant term. -/
theorem row0_exp_R (F G : CircleFam E) {x : E} (hx : x ∈ F.C) (hxG : x ∈ G.C) (q q' : ℕ) {s : ℤ}
    (hs : s ≠ 0) (S w v₁ : ℂ) (R : ℕ) {v : ℝ → ℂ} (hvc : ContinuousOn v (Set.Ioc 0 1))
    (hv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (lauG q (F.body x) (F.τs x) ρ) ρ) (hv1 : v 1 = v₁)
    (hM : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ s =
      S * lauG q' (G.body x) (G.τs x) ρ) :
    ∃ c d : ℤ → ℂ, Exp (fun δ => ∫ ρ in δ..1, v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1))) c d ((R : ℤ) + 1) ∧
      c 0 = v₁ * w + w * cumC F q ((-s).toNat + R) x (-s) - w * S * cumC G q' R x 0 ∧
      d 0 = -(w * S * cumD G q' x 0) ∧
      c (-s) = w * cumC F q ((-s).toNat + R) x (-s - s) - w * S * cumC G q' R x (-s) ∧ d (-s) = 0 := by
  classical
  set N : ℕ := (-s).toNat + R with hN
  have hNs : (R : ℤ) + 1 ≤ (N : ℤ) + 1 + s := by omega
  have hgc : ContinuousOn (lauG q (F.body x) (F.τs x)) (Set.Ioc 0 1) :=
    (F.lauG_cont q hx).mono (fun ρ hρ => hρ)
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hUc : ContinuousOn (fun ρ : ℝ => w * (ρ : ℂ) ^ s) (Set.Ioc 0 1) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ s fun ρ hρ => Or.inl (hρc ρ hρ))
  have hUpc : ContinuousOn (fun ρ : ℝ => w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) (Set.Ioc 0 1) :=
    (continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ (s - 1) fun ρ hρ =>
      Or.inl (hρc ρ hρ)))
  have hU : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ : ℝ => w * (ρ : ℂ) ^ s)
      (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) ρ := by
    intro ρ hρ
    have h := ((hasDerivAt_zpow s (ρ : ℂ) (Or.inl (hρc ρ ⟨hρ.1, hρ.2.le⟩))).comp_ofReal).const_mul w
    convert h using 1
    ring
  -- the exact form of `J`
  have hfun : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ ρ in δ..1, v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) =
        (w * v₁) * (δ : ℂ) ^ (0 : ℤ) + (-(v₁ * w)) * (δ : ℂ) ^ s +
          w * ((δ : ℂ) ^ s * ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) +
          (-(w * S)) * ∫ ρ in δ..1, lauG q' (G.body x) (G.τs x) ρ := by
    intro δ hδ hδ1
    have hsub : Set.Icc δ 1 ⊆ Set.Ioc 0 1 := fun ρ hρ => ⟨lt_of_lt_of_le hδ hρ.1, hρ.2⟩
    have hI : ∀ {f : ℝ → ℂ}, ContinuousOn f (Set.Ioc 0 1) → IntervalIntegrable f volume δ 1 := fun hf =>
      (hf.mono hsub).intervalIntegrable_of_Icc hδ1
    have h1 := row_ident hδ hδ1 hvc hv hgc hUc hU hUpc
    rw [h1, hv1]
    have hM' : ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ * (w * (ρ : ℂ) ^ s) =
        w * (S * ∫ ρ in δ..1, lauG q' (G.body x) (G.τs x) ρ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
      rw [Set.uIcc_of_le hδ1] at hρ
      have := hM ρ (hsub hρ)
      linear_combination w * this
    rw [hM']
    simp only [Complex.ofReal_one, one_zpow, zpow_zero]
    ring
  -- the expansions
  have E1 := exp_monomial (0 : ℤ) (w * v₁) ((R : ℤ) + 1)
  have E2 := exp_monomial s (-(v₁ * w)) ((R : ℤ) + 1)
  have E3 := exp_smul (exp_mul_zpow (cum_exp F q N hx) s) w
  have E4 := exp_smul (cum_exp G q' R hxG) (-(w * S))
  have hsum := exp_add (exp_add (exp_add E1 E2) E3) E4
  have hr : (R : ℤ) + 1 ≤ min (min (min ((R : ℤ) + 1) ((R : ℤ) + 1)) ((N : ℤ) + 1 + s)) (((R : ℕ) : ℤ) + 1) := by
    exact le_min (le_min (le_min le_rfl le_rfl) hNs) le_rfl
  have hE := exp_congr (fun δ hδ hδ1 => (hfun δ hδ hδ1).symm) (fun m => rfl) (fun m => rfl)
    (exp_mono hsum hr)
  have hns : (-s) ≠ s := fun h => hs (by omega)
  have hn2 : -s - s ≠ 0 := fun h => hs (by omega)
  refine ⟨_, _, hE, ?_, ?_, ?_, ?_⟩
  · simp [Pi.single_apply, Ne.symm hs]
    try ring
  · simp [cumD, Pi.single_apply, Ne.symm hs, Ne.symm (neg_ne_zero.2 hs)]
    try ring
  · simp [Pi.single_apply, neg_ne_zero.2 hs, hns]
    try ring
  · simp [cumD, Pi.single_apply, neg_ne_zero.2 hs, hns, hn2]

/-! ## Differentiability of the expansion coefficients in the parameter -/

theorem differentiableWithinAt_single {C : Set E} {x : E} {v : E → ℂ} (hv : DifferentiableWithinAt ℝ v C x)
    (i m : ℤ) : DifferentiableWithinAt ℝ (fun y => (Pi.single i (v y) : ℤ → ℂ) m) C x := by
  by_cases h : m = i
  · subst h
    simpa using hv
  · simpa [Pi.single_apply, h] using (differentiableWithinAt_const (0 : ℂ))

theorem cumC_differentiableWithinAt (F : CircleFam E) (q N : ℕ) {x : E} (hx : x ∈ F.C) (m : ℤ) :
    DifferentiableWithinAt ℝ (fun y => cumC F q N y m) F.C x := by
  unfold cumC
  refine DifferentiableWithinAt.add (DifferentiableWithinAt.add ?_ ?_) ?_
  · refine DifferentiableWithinAt.fun_sum fun j _ => differentiableWithinAt_single ?_ _ _
    exact (((F.hasFDerivWithinAt_lcoef q hx j).differentiableWithinAt).mul_const ((j : ℂ)⁻¹)).congr
      (fun y _ => by simp only [div_eq_mul_inv]) (by simp only [div_eq_mul_inv])
  · refine differentiableWithinAt_single ?_ _ _
    have h := (F.fpConst_differentiableWithinAt q 1 1 hx).neg
    refine h.congr (fun y _ => ?_) ?_
    · unfold CircleFam.fpConst
      simp [Real.log_one]
      ring
    · unfold CircleFam.fpConst
      simp [Real.log_one]
      ring
  · refine DifferentiableWithinAt.fun_sum fun k _ => differentiableWithinAt_single ?_ _ _
    exact ((((F.hasFDerivWithinAt_coeff hx (q + k)).differentiableWithinAt).mul
      ((F.hτF x hx).differentiableWithinAt.pow (k + 1))).neg.mul_const (((k : ℂ) + 1)⁻¹)).congr
      (fun y _ => by simp [div_eq_mul_inv]) (by simp [div_eq_mul_inv])

theorem cumD_differentiableWithinAt (F : CircleFam E) (q : ℕ) {x : E} (hx : x ∈ F.C) (m : ℤ) :
    DifferentiableWithinAt ℝ (fun y => cumD F q y m) F.C x := by
  unfold cumD
  refine differentiableWithinAt_single ?_ _ _
  have h := hasFDerivWithinAt_lauLogCoeff (C := F.C) (x := x) q (a := F.lcoef q) (a' := F.lcoef' q x)
    (fun m => F.hasFDerivWithinAt_lcoef q hx m)
  exact h.differentiableWithinAt.neg

/-! ## The moments `z^k F' dz` -/

/-- The expansion of `∑ i, u_i M_{(i+1)s}` style rows for the differential `z^k F' dz`. The weights `ρ^{i s}`,
`1 ≤ i ≤ k+1`, of `g` are given as Laurent families `G i` (`hGi`). -/
theorem rowk_exp (F : CircleFam E) {x : E} (hx : x ∈ F.C) (q : ℕ) {s : ℤ} (hs : s ≠ 0) (k : ℕ)
    (G : ℕ → CircleFam E) (qq : ℕ → ℕ) (SS : ℕ → ℂ) (hGx : ∀ i, i < k + 1 → x ∈ (G (i + 1)).C)
    (hGi : ∀ i, i < k + 1 → ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * s) =
        SS (i + 1) * lauG (qq (i + 1)) ((G (i + 1)).body x) ((G (i + 1)).τs x) ρ)
    (a₀ w v₁ : ℂ) {v : ℝ → ℂ} (hvc : ContinuousOn v (Set.Ioc 0 1))
    (hv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (lauG q (F.body x) (F.τs x) ρ) ρ) (hv1 : v 1 = v₁) :
    ∃ c d : ℤ → ℂ, Exp (fun δ => ∫ ρ in δ..1, (a₀ + w * (ρ : ℂ) ^ s) ^ k * v ρ *
        (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1))) c d 1 ∧
      c 0 = v₁ * (((a₀ + w) ^ (k + 1) - a₀ ^ (k + 1)) / ((k : ℂ) + 1)) +
        ∑ i ∈ Finset.range (k + 1), (w ^ (i + 1) * a₀ ^ (k - i) * (((k + 1).choose (i + 1) : ℕ) : ℂ) / ((k : ℂ) + 1)) *
          (cumC F q ((k + 1) * (-s).toNat) x (-(((i + 1 : ℕ) : ℤ) * s)) -
            SS (i + 1) * cumC (G (i + 1)) (qq (i + 1)) 0 x 0) ∧
      d 0 = -∑ i ∈ Finset.range (k + 1), (w ^ (i + 1) * a₀ ^ (k - i) * (((k + 1).choose (i + 1) : ℕ) : ℂ) /
        ((k : ℂ) + 1)) * (SS (i + 1) * cumD (G (i + 1)) (qq (i + 1)) x 0) := by
  classical
  set N : ℕ := (k + 1) * (-s).toNat with hN
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  set uu : ℕ → ℂ := fun i => w ^ i * a₀ ^ (k + 1 - i) * (((k + 1).choose i : ℕ) : ℂ) / ((k : ℂ) + 1) with huu
  have hgc : ContinuousOn (lauG q (F.body x) (F.τs x)) (Set.Ioc 0 1) :=
    (F.lauG_cont q hx).mono (fun ρ hρ => hρ)
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hzc : ContinuousOn (fun ρ : ℝ => a₀ + w * (ρ : ℂ) ^ s) (Set.Ioc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn).zpow₀ s fun ρ hρ => Or.inl (hρc ρ hρ)))
  have hUc : ContinuousOn (fun ρ : ℝ => (a₀ + w * (ρ : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1)) (Set.Ioc 0 1) :=
    (hzc.pow _).div_const _
  have hUpc : ContinuousOn (fun ρ : ℝ => (a₀ + w * (ρ : ℂ) ^ s) ^ k * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)))
      (Set.Ioc 0 1) :=
    (hzc.pow _).mul (continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ (s - 1)
      fun ρ hρ => Or.inl (hρc ρ hρ)))
  have hU : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ : ℝ => (a₀ + w * (ρ : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1))
      ((a₀ + w * (ρ : ℂ) ^ s) ^ k * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1))) ρ := by
    intro ρ hρ
    have hz : HasDerivAt (fun ρ : ℝ => a₀ + w * (ρ : ℂ) ^ s) (w * ((s : ℂ) * (ρ : ℂ) ^ (s - 1))) ρ :=
      (((hasDerivAt_zpow s (ρ : ℂ) (Or.inl (hρc ρ ⟨hρ.1, hρ.2.le⟩))).comp_ofReal).const_mul w).const_add a₀
    have h2 := (hz.pow (k + 1)).div_const ((k : ℂ) + 1)
    refine h2.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  -- the expansion of `U` in powers `ρ^{i s}`
  have hUexp : ∀ ρ : ℝ, (a₀ + w * (ρ : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1) =
      ∑ i ∈ Finset.range (k + 2), uu i * (ρ : ℂ) ^ ((i : ℤ) * s) := by
    intro ρ
    rw [add_comm, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : ((ρ : ℂ) ^ s) ^ i = (ρ : ℂ) ^ ((i : ℤ) * s) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    rw [mul_pow, hp]
    simp only [huu]
    ring
  -- the exact form of the integral
  have hfun : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫ ρ in δ..1, (a₀ + w * (ρ : ℂ) ^ s) ^ k * v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) =
        (v₁ * (((a₀ + w) ^ (k + 1) - a₀ ^ (k + 1)) / ((k : ℂ) + 1))) * (δ : ℂ) ^ (0 : ℤ) +
        (∑ j ∈ Finset.range (k + 1), (-(v₁ * uu (j + 1))) * (δ : ℂ) ^ (((j + 1 : ℕ) : ℤ) * s)) +
        (∑ j ∈ Finset.range (k + 1), uu (j + 1) * ((δ : ℂ) ^ (((j + 1 : ℕ) : ℤ) * s) *
          ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ)) +
        (∑ j ∈ Finset.range (k + 1), (-(uu (j + 1) * SS (j + 1))) *
          ∫ ρ in δ..1, lauG (qq (j + 1)) ((G (j + 1)).body x) ((G (j + 1)).τs x) ρ) := by
    intro δ hδ hδ1
    have hsub : Set.Icc δ 1 ⊆ Set.Ioc 0 1 := fun ρ hρ => ⟨lt_of_lt_of_le hδ hρ.1, hρ.2⟩
    have hI : ∀ {f : ℝ → ℂ}, ContinuousOn f (Set.Ioc 0 1) → IntervalIntegrable f volume δ 1 := fun hf =>
      (hf.mono hsub).intervalIntegrable_of_Icc hδ1
    have h1 := row_ident hδ hδ1 hvc hv hgc hUc hU hUpc
    have hJ : ∫ ρ in δ..1, (a₀ + w * (ρ : ℂ) ^ s) ^ k * v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) =
        ∫ ρ in δ..1, v ρ * ((a₀ + w * (ρ : ℂ) ^ s) ^ k * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1))) := by
      refine intervalIntegral.integral_congr (fun ρ _ => ?_)
      ring
    rw [hJ, h1, hv1]
    -- `∫ g U`
    have hgU : ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ *
          ((a₀ + w * (ρ : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1)) =
        uu 0 * (∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) +
          ∑ j ∈ Finset.range (k + 1), uu (j + 1) * (SS (j + 1) *
            ∫ ρ in δ..1, lauG (qq (j + 1)) ((G (j + 1)).body x) ((G (j + 1)).τs x) ρ) := by
      have e1 : ∀ ρ : ℝ, lauG q (F.body x) (F.τs x) ρ * ((a₀ + w * (ρ : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1)) =
          ∑ i ∈ Finset.range (k + 2), uu i * (lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ ((i : ℤ) * s)) := by
        intro ρ
        rw [hUexp ρ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [e1]
      have hcont : ∀ i : ℕ, ContinuousOn (fun ρ : ℝ => uu i *
          (lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ ((i : ℤ) * s))) (Set.Ioc 0 1) := fun i =>
        continuousOn_const.mul (hgc.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ =>
          Or.inl (hρc ρ hρ)))
      rw [intervalIntegral.integral_finsetSum (fun i _ => hI (hcont i)), Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp [intervalIntegral.integral_const_mul]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
        rw [Set.uIcc_of_le hδ1] at hρ
        exact hGi j (Finset.mem_range.1 hj) ρ (hsub hρ)
    rw [hgU]
    have hU1 : (a₀ + w * ((1 : ℝ) : ℂ) ^ s) ^ (k + 1) / ((k : ℂ) + 1) =
        (a₀ + w) ^ (k + 1) / ((k : ℂ) + 1) := by simp
    have hUδ := hUexp δ
    rw [Finset.sum_range_succ'] at hUδ
    have hu0 : uu 0 = a₀ ^ (k + 1) / ((k : ℂ) + 1) := by simp [huu]
    rw [hU1, hUδ]
    simp only [zero_mul, zpow_zero, mul_one, Nat.cast_zero, hu0, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_mul, mul_neg, neg_mul]
    have hA : ∑ x ∈ Finset.range (k + 1), v₁ * uu (x + 1) * (δ : ℂ) ^ (((x + 1 : ℕ) : ℤ) * s) =
        v₁ * ∑ x ∈ Finset.range (k + 1), uu (x + 1) * (δ : ℂ) ^ (((x + 1 : ℕ) : ℤ) * s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hB : ∑ j ∈ Finset.range (k + 1), uu (j + 1) * ((δ : ℂ) ^ (((j + 1 : ℕ) : ℤ) * s) *
          ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ) =
        (∑ j ∈ Finset.range (k + 1), uu (j + 1) * (δ : ℂ) ^ (((j + 1 : ℕ) : ℤ) * s)) *
          ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hC : ∑ x_1 ∈ Finset.range (k + 1), uu (x_1 + 1) * SS (x_1 + 1) *
          ∫ ρ in δ..1, lauG (qq (x_1 + 1)) ((G (x_1 + 1)).body x) ((G (x_1 + 1)).τs x) ρ =
        ∑ j ∈ Finset.range (k + 1), uu (j + 1) * (SS (j + 1) *
          ∫ ρ in δ..1, lauG (qq (j + 1)) ((G (j + 1)).body x) ((G (j + 1)).τs x) ρ) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hA, hB, hC]
    ring
  -- the expansions
  have hrem : ∀ j : ℕ, j < k + 1 → (1 : ℤ) ≤ ((N : ℤ) + 1) + ((j + 1 : ℕ) : ℤ) * s := by
    intro j hj
    rcases lt_or_gt_of_ne hs with h | h
    · have h1 : (((-s).toNat : ℕ) : ℤ) = -s := Int.toNat_of_nonneg (by omega)
      have h2 : (N : ℤ) = ((k : ℤ) + 1) * (-s) := by rw [hN]; push_cast; rw [h1]
      rw [h2]
      push_cast
      have h3 : (0 : ℤ) ≤ (-s) * ((k : ℤ) - j) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have h1 : (0 : ℤ) ≤ (N : ℤ) := by positivity
      have h3 : (0 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) * s := mul_nonneg (by positivity) h.le
      linarith
  have hne : ∀ j : ℕ, ((j + 1 : ℕ) : ℤ) * s ≠ 0 := fun j =>
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero j) hs
  have huu1 : ∀ i : ℕ, uu (i + 1) = w ^ (i + 1) * a₀ ^ (k - i) * (((k + 1).choose (i + 1) : ℕ) : ℂ) / ((k : ℂ) + 1) := by
    intro i
    simp only [huu]
    rw [show k + 1 - (i + 1) = k - i by omega]
  have E0 := exp_monomial (0 : ℤ) (v₁ * (((a₀ + w) ^ (k + 1) - a₀ ^ (k + 1)) / ((k : ℂ) + 1))) 1
  have E1 := exp_finsetSum (Finset.range (k + 1))
    (fun j δ => (-(v₁ * uu (j + 1))) * (δ : ℂ) ^ (((j + 1 : ℕ) : ℤ) * s))
    (fun j => (Pi.single (((j + 1 : ℕ) : ℤ) * s) (-(v₁ * uu (j + 1))) : ℤ → ℂ)) (fun j => fun _ => (0 : ℂ)) 1
    (fun j _ => exp_monomial _ _ _)
  have E2 := exp_finsetSum (Finset.range (k + 1))
    (fun j δ => uu (j + 1) * ((δ : ℂ) ^ (((j + 1 : ℕ) : ℤ) * s) * ∫ ρ in δ..1, lauG q (F.body x) (F.τs x) ρ))
    (fun j => fun m => uu (j + 1) * cumC F q N x (m - ((j + 1 : ℕ) : ℤ) * s))
    (fun j => fun m => uu (j + 1) * cumD F q x (m - ((j + 1 : ℕ) : ℤ) * s)) 1
    (fun j hj => exp_mono (exp_smul (exp_mul_zpow (cum_exp F q N hx) _) _) (by
      have := hrem j (Finset.mem_range.1 hj)
      linarith))
  have E3 := exp_finsetSum (Finset.range (k + 1))
    (fun j δ => (-(uu (j + 1) * SS (j + 1))) *
      ∫ ρ in δ..1, lauG (qq (j + 1)) ((G (j + 1)).body x) ((G (j + 1)).τs x) ρ)
    (fun j => fun m => (-(uu (j + 1) * SS (j + 1))) * cumC (G (j + 1)) (qq (j + 1)) 0 x m)
    (fun j => fun m => (-(uu (j + 1) * SS (j + 1))) * cumD (G (j + 1)) (qq (j + 1)) x m) 1
    (fun j hj => by
      have := exp_smul (cum_exp (G (j + 1)) (qq (j + 1)) 0 (hGx j (Finset.mem_range.1 hj))) (-(uu (j + 1) * SS (j + 1)))
      simpa using this)
  have hsum := exp_add (exp_add (exp_add E0 E1) E2) E3
  simp only [min_self] at hsum
  refine ⟨_, _, exp_congr (fun δ hδ hδ1 => (hfun δ hδ hδ1).symm) (fun m => rfl) (fun m => rfl) hsum, ?_, ?_⟩
  · simp only [Pi.single_apply, zero_sub, if_true, ite_true]
    rw [Finset.sum_congr rfl (fun x _ => if_neg (Ne.symm (hne x))), Finset.sum_const_zero, add_zero]
    simp only [huu1]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [cumD, Pi.single_apply, zero_sub, if_true, ite_true]
    have h0 : ∀ x_1 ∈ Finset.range (k + 1), uu (x_1 + 1) *
        (if -(((x_1 + 1 : ℕ) : ℤ) * s) = 0 then -lauLogCoeff q (F.lcoef q x) else 0) = 0 := fun x_1 _ => by
      rw [if_neg (neg_ne_zero.2 (hne x_1)), mul_zero]
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
    simp only [huu1, Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The finite part of a cut-off integral that is `-J (δ ε)` with `J` expanded. -/
theorem finitePart_of_exp {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {I J : ℝ → ℂ} {cc dd : ℤ → ℂ}
    (hExp : Exp J cc dd 1) (hI : ∀ ε : ℝ, 0 < ε → ε < c → I ε = -(J ((ε / c) ^ ((e : ℝ)⁻¹))))
    (hfin : ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE e I P r L) :
    finitePart I = -cc 0 + (dd 0 / (e : ℂ)) * (Real.log c : ℂ) := by
  have hExp' := exp_smul hExp (-1)
  obtain ⟨Q, hQ⟩ := exp_hasFinitePartLogE hExp' le_rfl he hc (I := I)
    (fun ε h0 h1 => by rw [hI ε h0 h1]; ring)
  obtain ⟨P, r, L, hPL⟩ := hfin
  have hU := (hasFinitePartLogE_unique he hQ (hasFinitePartE_iff_logE.1 hPL)).1
  rw [finitePart_eqE he hPL, ← hU]
  ring

/-- The expansion of the `F dz` row from those of `J₀ = ∫ v zA'` and `J₁ = ∫ zA v zA'`
(`J_F = φ₁ w (1 - δ^s) + (a₀ + w δ^s) J₀ - J₁`), for `s > 0`. -/
theorem rowF_exp {J0 J1 : ℝ → ℂ} {c0 d0 c1 d1 : ℤ → ℂ} (h0 : Exp J0 c0 d0 1) (h1 : Exp J1 c1 d1 1) {s : ℤ}
    (hs : 0 < s) (a₀ w φ₁ : ℂ) :
    ∃ c d : ℤ → ℂ, Exp (fun δ => (φ₁ * w) * (δ : ℂ) ^ (0 : ℤ) + (-(φ₁ * w)) * (δ : ℂ) ^ s + a₀ * J0 δ +
        w * ((δ : ℂ) ^ s * J0 δ) + (-1) * J1 δ) c d 1 ∧
      c 0 = φ₁ * w + a₀ * c0 0 + w * c0 (-s) - c1 0 ∧ d 0 = a₀ * d0 0 + w * d0 (-s) - d1 0 := by
  have E0 := exp_monomial (0 : ℤ) (φ₁ * w) 1
  have E1 := exp_monomial s (-(φ₁ * w)) 1
  have E2 := exp_smul h0 a₀
  have E3 := exp_smul (exp_mul_zpow h0 s) w
  have E4 := exp_smul h1 (-1)
  have hsum := exp_add (exp_add (exp_add (exp_add E0 E1) E2) E3) E4
  have hr : (1 : ℤ) ≤ min (min (min (min 1 1) 1) (1 + s)) 1 := by
    refine le_min (le_min (le_min (le_min le_rfl le_rfl) le_rfl) (by omega)) le_rfl
  refine ⟨_, _, exp_mono hsum hr, ?_, ?_⟩
  · simp [Pi.single_apply, hs.ne']
    ring
  · simp
    ring

/-- `rowF_exp` for `s < 0` (an end at infinity): `J₀` is needed to order `1 - s`. -/
theorem rowF_exp_neg {J0 J1 : ℝ → ℂ} {c0 d0 c1 d1 : ℤ → ℂ} {s : ℤ} (hs : s < 0) (h0 : Exp J0 c0 d0 (1 - s))
    (h1 : Exp J1 c1 d1 1) (a₀ w φ₁ : ℂ) :
    ∃ c d : ℤ → ℂ, Exp (fun δ => (φ₁ * w) * (δ : ℂ) ^ (0 : ℤ) + (-(φ₁ * w)) * (δ : ℂ) ^ s + a₀ * J0 δ +
        w * ((δ : ℂ) ^ s * J0 δ) + (-1) * J1 δ) c d 1 ∧
      c 0 = φ₁ * w + a₀ * c0 0 + w * c0 (-s) - c1 0 ∧ d 0 = a₀ * d0 0 + w * d0 (-s) - d1 0 := by
  have E0 := exp_monomial (0 : ℤ) (φ₁ * w) 1
  have E1 := exp_monomial s (-(φ₁ * w)) 1
  have E2 := exp_smul h0 a₀
  have E3 := exp_smul (exp_mul_zpow h0 s) w
  have E4 := exp_smul h1 (-1)
  have hsum := exp_add (exp_add (exp_add (exp_add E0 E1) E2) E3) E4
  have hr : (1 : ℤ) ≤ min (min (min (min 1 1) (1 - s)) (1 - s + s)) 1 := by
    refine le_min (le_min (le_min (le_min le_rfl le_rfl) (by omega)) (by omega)) le_rfl
  refine ⟨_, _, exp_mono hsum hr, ?_, ?_⟩
  · simp [Pi.single_apply, hs.ne]
    ring
  · simp
    ring

end CatalanCore.Uniform.Decay.Machine.Eval
