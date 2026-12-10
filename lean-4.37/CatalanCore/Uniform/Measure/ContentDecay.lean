module

public import CatalanCore.Uniform.Measure.Window

@[expose] public section

/-!# The general measure theorem from content, decay and a non-vanishing window (row M01)

Every constant is an arbitrary real, so a parametric theorem is `∀ descriptor` plus this theorem
applied pointwise (`measure_of_content_decay_nv_descr`).
-/
set_option maxHeartbeats 1200000
namespace CatalanCore.Uniform
open Real Filter

/-- **M01.**  Scaled content `Λ` and decay `(D, ρ)` of degree `d`, degree bound
`κ scale^(d-1) + K`, window `κ/(D-Λ) < a < b` with `ρ b < μ`, and a non-vanishing window give
`|const - p/q| > q^(-μ)` for all large `q` and all `p`.  At `d = 1` the additive term must vanish
(`K = 0`; put the constant into `κ`), since `scale^0 = 1` gives no room to absorb it. -/
theorem measure_of_content_decay_nv (Fam : PolyFamily) (scale : Fam.ι → ℕ) (d : ℕ)
    {Λ D ρ κ K μ a b : ℝ}
    (hc : HasScaledContentD Fam scale d Λ) (hd : HasScaledDecayD Fam scale d D ρ)
    (hΛD : Λ < D) (hρ0 : 0 < ρ) (hκ : 0 < κ) (hK : 0 ≤ K) (hd1 : 1 ≤ d)
    (hK1 : d = 1 → K = 0)
    (hdeg : ∀ n, Fam.Adm n → (Fam.deg n : ℝ) ≤ κ * (scale n : ℝ) ^ (d - 1) + K)
    (hab : κ / (D - Λ) < a ∧ a < b) (hρ : ρ * b < μ)
    (hnv : NVWindow Fam scale μ a b) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-μ) < |Fam.const - (p : ℝ) / q| := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hdeg
  obtain ⟨hka, hab'⟩ := hab
  have hg : 0 < D - Λ := sub_pos.mpr hΛD
  have ha : 0 < a := lt_trans (by positivity) hka
  have hb : 0 < b := ha.trans hab'
  have hκa : κ < a * (D - Λ) := by
    have := (div_lt_iff₀ hg).mp hka
    linarith
  have hκa' : κ / a < D - Λ := by
    rw [div_lt_iff₀ ha]; linarith
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between hκa'
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ1
  have hθa : κ < θ * a := by
    have := (div_lt_iff₀ ha).mp hθ1
    linarith
  have hμb : ρ < μ / b := (lt_div_iff₀ hb).mpr hρ
  let η := min ((D - Λ - θ) / 3) ((μ / b - ρ) / 2)
  have hηp : 0 < η := lt_min (by linarith) (by linarith)
  have hbudget : θ + 2 * η ≤ D - Λ := by
    have hx := min_le_left ((D - Λ - θ) / 3) ((μ / b - ρ) / 2)
    change η ≤ (D - Λ - θ) / 3 at hx
    linarith
  have hwin : (ρ + η) * b < μ := by
    have hx := min_le_right ((D - Λ - θ) / 3) ((μ / b - ρ) / 2)
    change η ≤ (μ / b - ρ) / 2 at hx
    have he : μ / b * b = μ := div_mul_cancel₀ μ hb.ne'
    have hy := mul_le_mul_of_nonneg_right hx hb.le
    nlinarith [hy, he]
  obtain ⟨R, hsep⟩ := scaled_sepD Fam scale (e + 1) hc hd hηp hbudget
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hnv
  have ht : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop
      (max (((R : ℝ) + 1) / a) (max ((K + 1) / (a * (θ * a - κ))) 0))),
    eventually_ge_atTop (max N0 1)] with q hL hqN
  intro p
  have hq0 : N0 ≤ q := (le_max_left _ _).trans hqN
  have hq : 0 < q := (le_max_right _ _).trans hqN
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨L, hLq⟩ : ∃ L : ℝ, Real.log (q : ℝ) = L := ⟨_, rfl⟩
  rw [hLq] at hL
  have hL1 : ((R : ℝ) + 1) / a < L := lt_of_le_of_lt (le_max_left _ _) hL
  have hL2 : (K + 1) / (a * (θ * a - κ)) < L :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hL
  have hL0 : 0 < L := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hL
  by_contra hcon
  have hclose : |Fam.const - (p : ℝ) / q| ≤ (q : ℝ) ^ (-μ) := le_of_not_gt hcon
  obtain ⟨n, hn, hlo, hhi, hne⟩ := hN0 q hq0 p hclose
  rw [hLq] at hlo hhi
  have hRn : (R : ℝ) + 1 < (scale n : ℝ) := by
    have h1 := (div_lt_iff₀ ha).mp hL1
    nlinarith
  have hrR : R ≤ scale n := by
    have : (R : ℝ) ≤ (scale n : ℝ) := by linarith
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ (scale n : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) R
    linarith
  have hwinr : |Fam.const - (p : ℝ) / q| ≤ Real.exp (-(ρ + η) * (scale n : ℝ)) := by
    refine hclose.trans ?_
    rw [Real.rpow_def_of_pos hqR, hLq]
    apply Real.exp_le_exp.mpr
    have hx := mul_le_mul_of_nonneg_left hhi (show 0 ≤ ρ + η by linarith)
    have hy := mul_lt_mul_of_pos_right hwin hL0
    nlinarith [hx, hy]
  have hsep' := hsep n hn hrR p (q : ℤ) (by exact_mod_cast hq)
    (by simpa using hne) (by simpa using hwinr)
  simp only [Int.cast_natCast, hLq] at hsep'
  have hup : θ * (scale n : ℝ) ^ (e + 1) ≤ (κ * (scale n : ℝ) ^ e + K) * L :=
    hsep'.trans (mul_le_mul_of_nonneg_right (hdeg n hn) hL0.le)
  rw [pow_succ] at hup
  have hP1 : (1 : ℝ) ≤ (scale n : ℝ) ^ e := one_le_pow₀ hr1
  have hP0 : (0 : ℝ) ≤ (scale n : ℝ) ^ e := by positivity
  have h1 : θ * (scale n : ℝ) ^ e * (a * L) ≤ θ * (scale n : ℝ) ^ e * (scale n : ℝ) :=
    mul_le_mul_of_nonneg_left hlo (by positivity)
  have h2 : ((θ * a - κ) * (scale n : ℝ) ^ e - K) * L ≤ 0 := by nlinarith [h1, hup]
  have h3 : (θ * a - κ) * (scale n : ℝ) ^ e - K ≤ 0 := by
    by_contra h
    push_neg at h
    nlinarith [mul_pos h hL0]
  have hpos : 0 < θ * a - κ := sub_pos.mpr hθa
  rcases Nat.eq_zero_or_pos e with he0 | he1
  · have hK0 : K = 0 := hK1 (by simp [he0])
    subst he0
    rw [pow_zero, mul_one, hK0] at h3
    linarith
  · have hP : (scale n : ℝ) ≤ (scale n : ℝ) ^ e := by
      simpa using pow_le_pow_right₀ hr1 he1
    have h4 := mul_le_mul_of_nonneg_left (hlo.trans hP) hpos.le
    have h5 : K + 1 < a * (θ * a - κ) * L := by
      have := (div_lt_iff₀ (mul_pos ha hpos)).mp hL2
      linarith
    nlinarith [h3, h4, h5]

/-- The same bound in the `MeasureLB` shape of `measure_of_family_nv0`, from the family of
bounds at every `μ = E + e`. -/
theorem measureLB_of_eventually (Fam : PolyFamily) {E : ℝ}
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(E + e)) < |Fam.const - (p : ℝ) / q|) : Fam.MeasureLB E := by
  intro e he
  obtain ⟨q0, hq0⟩ := Filter.eventually_atTop.mp (h e he)
  exact ⟨q0, fun p q hq _ => hq0 q hq p⟩

/-- Descriptor wrapper (the form every parametric root states): for an index type of descriptors,
a predicate `covers`, and families and constants as functions of the descriptor, the measure
bound holds for every covered descriptor.  The window parameters `a, b` may depend on the
descriptor and are supplied existentially (typically by `exists_between` from `μ`). -/
theorem measure_of_content_decay_nv_descr {Desc : Type*} (covers : Desc → Prop)
    (Fam : Desc → PolyFamily) (scale : ∀ i, (Fam i).ι → ℕ) (d : Desc → ℕ)
    (Λ D ρ κ K μ : Desc → ℝ)
    (hc : ∀ i, covers i → HasScaledContentD (Fam i) (scale i) (d i) (Λ i))
    (hd : ∀ i, covers i → HasScaledDecayD (Fam i) (scale i) (d i) (D i) (ρ i))
    (hΛD : ∀ i, covers i → Λ i < D i) (hρ0 : ∀ i, covers i → 0 < ρ i)
    (hκ : ∀ i, covers i → 0 < κ i) (hK : ∀ i, covers i → 0 ≤ K i)
    (hd1 : ∀ i, covers i → 1 ≤ d i) (hK1 : ∀ i, covers i → d i = 1 → K i = 0)
    (hdeg : ∀ i, covers i → ∀ n, (Fam i).Adm n →
      ((Fam i).deg n : ℝ) ≤ κ i * (scale i n : ℝ) ^ (d i - 1) + K i)
    (hwin : ∀ i, covers i → ∃ a b : ℝ, κ i / (D i - Λ i) < a ∧ a < b ∧ ρ i * b < μ i ∧
      NVWindow (Fam i) (scale i) (μ i) a b) :
    ∀ i, covers i → ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-μ i) < |(Fam i).const - (p : ℝ) / q| := by
  intro i hi
  obtain ⟨a, b, h1, h2, h3, h4⟩ := hwin i hi
  exact measure_of_content_decay_nv (Fam i) (scale i) (d i) (hc i hi) (hd i hi) (hΛD i hi)
    (hρ0 i hi) (hκ i hi) (hK i hi) (hd1 i hi) (hK1 i hi) (hdeg i hi) ⟨h1, h2⟩ h3 h4

#print axioms measure_of_content_decay_nv
#print axioms measure_of_content_decay_nv_descr
#print axioms measureLB_of_eventually

end CatalanCore.Uniform
