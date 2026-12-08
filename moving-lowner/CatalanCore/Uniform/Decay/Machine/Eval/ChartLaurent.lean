module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!# DF05 pw-assemble: the Laurent integral on the unit interval (core of the chart finite part)

`∫_δ^1 (Σ_{m<q} a_m ρ^{-(m+1)} + A(ρ)) dρ` for an integrable `A`: its expansion as `δ → 0+` is
`Σ_{1 ≤ m < q} (a_m/m) δ^{-m} - a_0 log δ + (∫_0^1 A - Σ_{1 ≤ m < q} a_m/m) + o(1)`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset

theorem integral_inv_pow_real {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ρ in δ..1, (ρ ^ (m + 1))⁻¹ = ((δ⁻¹) ^ m - 1) / m := by
  have hz : ∀ ρ : ℝ, (ρ ^ (m + 1))⁻¹ = ρ ^ (-((m : ℤ) + 1)) := by
    intro ρ
    have : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_neg, zpow_natCast]
  simp only [hz]
  have hne : (0 : ℝ) ∉ Set.uIcc δ 1 := by
    rw [Set.mem_uIcc]; push_neg
    exact ⟨fun h => absurd h (not_le.mpr hδ), fun h => absurd h (by norm_num)⟩
  have hn : (-((m : ℤ) + 1)) ≠ -1 := by
    intro h; have : (m : ℤ) = 0 := by linarith
    omega
  rw [integral_zpow (Or.inr ⟨hn, hne⟩)]
  have e1 : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
  have e2 : (((-((m : ℤ) + 1) : ℤ) : ℝ)) + 1 = -(m : ℝ) := by push_cast; ring
  rw [e1, e2]
  simp only [zpow_neg, zpow_natCast, one_zpow, inv_one, inv_pow]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp
  ring

theorem integral_inv_real {δ : ℝ} (hδ : 0 < δ) : ∫ ρ in δ..1, (ρ ^ (0 + 1))⁻¹ = - Real.log δ := by
  simp only [zero_add, pow_one]
  rw [integral_inv_of_pos hδ one_pos]
  simp [Real.log_inv]

/-- The `δ`-dependence of the singular part. -/
noncomputable def lauPrincipal (q : ℕ) (a : ℕ → ℂ) (δ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ico 1 q, (a m / m) * ((δ⁻¹ : ℝ) : ℂ) ^ m

noncomputable def lauLogCoeff (q : ℕ) (a : ℕ → ℂ) : ℂ := if 0 < q then a 0 else 0

noncomputable def lauConst (q : ℕ) (a : ℕ → ℂ) : ℂ := ∑ m ∈ Finset.Ico 1 q, a m / m

theorem integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have := IntervalIntegrable.sum s (f := f) (μ := volume) (a := a) (b := b)
        (fun j hj => h j (Finset.mem_insert_of_mem hj))
      rwa [Finset.sum_fn] at this
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self _ _)) hsum,
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

theorem lau_identity {q : ℕ} (a : ℕ → ℂ) {A : ℝ → ℂ} (hAc : ContinuousOn A (Set.Ioc 0 1)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ ρ in δ..1, ((∑ m ∈ range q, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + A ρ) =
      lauPrincipal q a δ - lauLogCoeff q a * (Real.log δ : ℂ) - lauConst q a + ∫ ρ in δ..1, A ρ := by
  have hcont : ∀ m : ℕ, ContinuousOn (fun ρ : ℝ => a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) (Set.uIcc δ 1) := by
    intro m
    refine continuousOn_const.mul ?_
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro ρ hρ
    have : 0 < ρ := by
      rw [Set.uIcc_of_le hδ1] at hρ; exact lt_of_lt_of_le hδ hρ.1
    exact pow_ne_zero _ (by exact_mod_cast this.ne')
  have hAi : IntervalIntegrable A volume δ 1 := by
    refine ContinuousOn.intervalIntegrable (hAc.mono ?_)
    rw [Set.uIcc_of_le hδ1]
    exact fun ρ hρ => ⟨lt_of_lt_of_le hδ hρ.1, hρ.2⟩
  have hS : IntervalIntegrable (fun ρ : ℝ => ∑ m ∈ range q, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) volume δ 1 :=
    by
      have := IntervalIntegrable.sum (range q) (μ := volume) (a := δ) (b := 1)
        (f := fun m ρ => a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) (fun m _ => (hcont m).intervalIntegrable)
      rwa [Finset.sum_fn] at this
  rw [intervalIntegral.integral_add hS hAi, integral_finset_sum' (range q)
    (fun m ρ => a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) (fun m _ => (hcont m).intervalIntegrable)]
  congr 1
  have key : ∀ m : ℕ, ∫ ρ in δ..1, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹ =
      a m * (((∫ ρ in δ..1, (ρ ^ (m + 1))⁻¹ : ℝ)) : ℂ) := by
    intro m
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun ρ _ => ?_)
    push_cast; rfl
  simp only [key]
  unfold lauPrincipal lauLogCoeff lauConst
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  · have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), if_pos hq]
    have h0 := integral_inv_real hδ
    have hm : ∀ m ∈ Finset.Ico 1 q, a m * (((∫ ρ in δ..1, (ρ ^ (m + 1))⁻¹ : ℝ)) : ℂ) =
        (a m / m) * ((δ⁻¹ : ℝ) : ℂ) ^ m - a m / m := by
      intro m hm
      rw [integral_inv_pow_real hδ (Finset.mem_Ico.mp hm).1]
      push_cast
      ring
    rw [Finset.sum_congr rfl hm, Finset.sum_sub_distrib, h0]
    push_cast
    ring

theorem lau_tendsto {A : ℝ → ℂ} (hAi : IntervalIntegrable A volume 0 1) :
    Tendsto (fun δ : ℝ => ∫ ρ in δ..1, A ρ) (𝓝[>] 0) (𝓝 (∫ ρ in (0 : ℝ)..1, A ρ)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hAi (a := 1) (by simp)
  have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.left_mem_uIcc
  have ht : Tendsto (fun δ : ℝ => ∫ x in (1 : ℝ)..δ, A x) (𝓝[>] 0) (𝓝 (∫ x in (1 : ℝ)..0, A x)) := by
    refine (hc 0 h0).tendsto.mono_left ?_
    refine le_inf nhdsWithin_le_nhds ?_
    refine le_principal_iff.mpr ?_
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [this] with δ hδ
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨hδ.1.le, hδ.2.le⟩
  have := ht.neg
  simp only [← intervalIntegral.integral_symm] at this
  exact this

end CatalanCore.Uniform.Decay.Machine.Eval
