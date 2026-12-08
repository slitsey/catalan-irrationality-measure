module

public import CatalanCore.Uniform.Content.Generic.UR.IntegrationX
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-! Fixed-prime samples of the tail convert the small-prime estimate into a slope test. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The C04 estimate gives a zero rate at every fixed nonspecial prime to which it applies. -/
theorem fixedPrime_rate_zero {cp : ℕ → ℝ} {p : ℕ} (hp : p.Prime) {C : ℝ}
    (hsmall : ∀ᶠ n in atTop, |cp n| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    Tendsto (fun n : ℕ => cp n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have ht := tendsto_log_succ_div_nat.const_mul (C / Real.log (p : ℝ))
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hcp hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hnR 2), div_le_iff₀ (pow_pos hnR 2)]
  have h := (le_div_iff₀ hlog).2 hcp
  convert h using 1
  field_simp <;> ring

/-- If fixed large prime samples see the same linear slope and their count error is
quadratic in the reciprocal ratio, the small-prime rates force that slope to vanish. -/
theorem tailSlope_zero_of_fixedPrime_error (cp : ℕ → ℕ → ℝ) (φ : ℝ → ℝ) (s E : ℝ)
    (hsmall : ∀ᶠ p : ℕ in atTop, p.Prime →
      Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 0))
    (hcompare : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ᶠ n : ℕ in atTop,
        |cp n p - (n : ℝ) * φ ((n : ℝ) / p)| ≤ E * ((n : ℝ) / p) ^ 2)
    (hsample : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
        Tendsto (fun k : ℕ => φ ((ns k : ℝ) / p) / ((ns k : ℝ) / p)) atTop (𝓝 s)) :
    s = 0 := by
  by_contra hs
  obtain ⟨P, hP⟩ := exists_nat_gt (E / |s|)
  have h := hsmall.and (hcompare.and hsample)
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (max P M)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨hzero, hcmp, hsam⟩ := hM p ((le_max_right _ _).trans hpM)
  obtain ⟨ns, hns, hφ⟩ := hsam hp
  have hlim := (hzero hp).comp hns
  have hl := (hlim.const_mul (p : ℝ)).sub hφ
  simp only [Function.comp_apply, mul_zero, zero_sub] at hl
  have hbound : ∀ᶠ k : ℕ in atTop,
      |(p : ℝ) * (cp (ns k) p / (ns k : ℝ) ^ 2) -
        φ ((ns k : ℝ) / p) / ((ns k : ℝ) / p)| ≤ E / p := by
    have he := hns.eventually (hcmp hp)
    have hn := hns.eventually (eventually_ge_atTop (1 : ℕ))
    filter_upwards [he, hn] with k hk hk₁
    have hnR : (0 : ℝ) < (ns k : ℝ) := by exact_mod_cast (show 0 < ns k by omega)
    have hf : (p : ℝ) * (cp (ns k) p / (ns k : ℝ) ^ 2) -
        φ ((ns k : ℝ) / p) / ((ns k : ℝ) / p) =
        ((p : ℝ) / (ns k : ℝ) ^ 2) *
          (cp (ns k) p - (ns k : ℝ) * φ ((ns k : ℝ) / p)) := by
      field_simp <;> ring
    rw [hf, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) / (ns k : ℝ) ^ 2)]
    calc
      _ ≤ ((p : ℝ) / (ns k : ℝ) ^ 2) * (E * ((ns k : ℝ) / p) ^ 2) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      _ = E / p := by field_simp <;> ring
  have hf := le_of_tendsto hl.abs hbound
  rw [abs_neg] at hf
  have hPp : (P : ℝ) ≤ p := by exact_mod_cast (le_max_left P M).trans hpM
  have hlt := hP.trans_le hPp
  have hs₀ : 0 < |s| := abs_pos.mpr hs
  have hl' := (div_lt_iff₀ hs₀).1 hlt
  have hf' := (le_div_iff₀ hpR).1 hf
  nlinarith

/-- Large primes sample every open tail piece and every period residue. -/
theorem TailData.eventually_prime_samples {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K)
    {r j : ℕ} (hr : r < td.P) (hj : j < td.pieces) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
        Tendsto (fun k : ℕ => φ ((ns k : ℝ) / p) / ((ns k : ℝ) / p)) atTop
          (𝓝 ((td.aLin r j : ℝ) + (td.bQuad r j : ℝ))) := by
  let a : ℝ := td.g j
  let b : ℝ := td.g (j + 1)
  have ha : 0 ≤ a := Rat.cast_nonneg.mpr (td.g_nonneg j hj.le)
  have hab : a < b := Rat.cast_lt.mpr (td.g_lt j hj)
  have hwidth : 0 < b - a := sub_pos.mpr hab
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (1 / (b - a))
  filter_upwards [eventually_ge_atTop P₀] with p hp₀ hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hPp : (P₀ : ℝ) ≤ p := by exact_mod_cast hp₀
  have hpw : 1 < (p : ℝ) * (b - a) := by
    have h := (div_lt_iff₀ hwidth).1 (hP₀.trans_le hPp)
    linarith
  let m : ℕ := (⌊(p : ℝ) * a⌋ + 1).toNat
  let t : ℝ := (m : ℝ) / p
  have hm : (m : ℝ) = (⌊(p : ℝ) * a⌋ : ℤ) + 1 := by
    have hq : (0 : ℤ) ≤ ⌊(p : ℝ) * a⌋ + 1 :=
      add_nonneg (Int.floor_nonneg.mpr (mul_nonneg hpR.le ha)) (by norm_num)
    have he : (m : ℤ) = ⌊(p : ℝ) * a⌋ + 1 := Int.toNat_of_nonneg hq
    exact_mod_cast he
  have ht₁ : a < t := by
    unfold t
    rw [lt_div_iff₀ hpR, hm, mul_comm a]
    exact Int.lt_floor_add_one _
  have ht₂ : t < b := by
    unfold t
    rw [div_lt_iff₀ hpR, hm]
    nlinarith only [Int.floor_le ((p : ℝ) * a), hpw]
  let k' (k : ℕ) := td.P * k + r
  let ns (k : ℕ) := p * k' k + m
  let u (k : ℕ) : ℝ := (k' k : ℝ) + t
  have hk (k : ℕ) : k ≤ k' k := by
    unfold k'
    exact (Nat.le_mul_of_pos_left _ td.P_pos).trans (Nat.le_add_right _ _)
  have hkn (k : ℕ) : k ≤ ns k :=
    (hk k).trans ((Nat.le_mul_of_pos_left _ hp.pos).trans (Nat.le_add_right _ _))
  have hu (k : ℕ) : (ns k : ℝ) / p = u k := by
    unfold ns u t
    push_cast
    field_simp <;> ring
  have hupos (k : ℕ) : 0 < u k := by
    unfold u
    have h : 0 < t := ha.trans_lt ht₁
    positivity
  have huto : Tendsto u atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    obtain ⟨c, hc⟩ := exists_nat_gt z
    filter_upwards [eventually_ge_atTop c] with k hck
    have hcast : (c : ℝ) ≤ k' k := by exact_mod_cast hck.trans (hk k)
    unfold u
    linarith
  let A : ℝ := td.aConst r j
  let B : ℝ := td.bConst r j
  let l : ℝ := td.aLin r j
  let d : ℝ := td.bLin r j
  let q : ℝ := td.bQuad r j
  have hu₀ : Tendsto (fun k => 1 / u k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop huto
  have hlim1 := hu₀.const_mul (A - l * t + d - 2 * q * t)
  have hlim2 := (hu₀.pow 2).const_mul (B - d * t + q * t ^ 2)
  have hlim := (tendsto_const_nhds (x := l + q)).add (hlim1.add hlim2)
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hlim
  refine ⟨ns, tendsto_atTop.2 fun z => (eventually_ge_atTop z).mono fun k h => h.trans (hkn k), ?_⟩
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop K] with k hkK
  have hmod : k' k % td.P = r := by
    simp [k', Nat.add_mod, Nat.mod_eq_of_lt hr]
  have hc := td.cov (k' k) (hkK.trans (hk k)) j hj t ht₁ ht₂
  rw [hmod] at hc
  rw [hu, show φ (u k) = A + l * (k' k : ℝ) +
    (B + d * (k' k : ℝ) + q * (k' k : ℝ) ^ 2) / u k by exact hc]
  have he : (k' k : ℝ) = u k - t := by unfold u; ring
  rw [he]
  field_simp [(hupos k).ne']
  <;> ring

/-- C04 and the fixed-prime comparison force the combined slope of every tail piece
and period residue to vanish. -/
theorem TailData.slopes_zero_of_fixedPrime_error {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K)
    (cp : ℕ → ℕ → ℝ) (E : ℝ)
    (hsmall : ∀ᶠ p : ℕ in atTop, p.Prime →
      Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 0))
    (hcompare : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ᶠ n : ℕ in atTop,
        |cp n p - (n : ℝ) * φ ((n : ℝ) / p)| ≤ E * ((n : ℝ) / p) ^ 2)
    {r j : ℕ} (hr : r < td.P) (hj : j < td.pieces) :
    td.aLin r j + td.bQuad r j = 0 := by
  have h := tailSlope_zero_of_fixedPrime_error cp φ
    ((td.aLin r j : ℝ) + (td.bQuad r j : ℝ)) E hsmall hcompare (td.eventually_prime_samples hr hj)
  exact_mod_cast h

/-- Combined slope cancellation suffices for boundedness in the open tail pieces. -/
theorem TailData.bounded_of_cancelled_slopes {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K) (hK : 1 ≤ K)
    (hzero : ∀ r < td.P, ∀ j < td.pieces, td.aLin r j + td.bQuad r j = 0) :
    ∃ C : ℝ, ∀ k : ℕ, K ≤ k → ∀ j < td.pieces, ∀ t : ℝ,
      (td.g j : ℝ) < t → t < (td.g (j + 1) : ℝ) → |φ ((k : ℝ) + t)| ≤ C := by
  let B (r j : ℕ) : ℝ := |(td.aConst r j : ℝ)| + |(td.bConst r j : ℝ)| +
    2 * |(td.bLin r j : ℝ)| + 2 * |(td.bQuad r j : ℝ)|
  have hB (r j : ℕ) : 0 ≤ B r j := by unfold B; positivity
  refine ⟨∑ r ∈ Finset.range td.P, ∑ j ∈ Finset.range td.pieces, B r j, ?_⟩
  intro k hk j hj t ht₁ ht₂
  let r := k % td.P
  have hr : r < td.P := Nat.mod_lt _ td.P_pos
  have hg_mono (b : ℕ) : b ≤ td.pieces → ∀ a ≤ b, td.g a ≤ td.g b := by
    induction b with
    | zero =>
      intro _ a ha
      have hea : a = 0 := by omega
      subst a
      exact le_rfl
    | succ b ih =>
      intro hb a ha
      rcases ha.eq_or_lt with he | hlt
      · rw [he]
      · exact (ih (by omega) a (by omega)).trans (td.g_lt b (by omega)).le
  have ht0 : 0 ≤ t := (Rat.cast_nonneg.mpr (td.g_nonneg j hj.le)).trans ht₁.le
  have hg1 : td.g (j + 1) ≤ 1 := td.g_end ▸ hg_mono td.pieces le_rfl (j + 1) (by omega)
  have ht1 : t ≤ 1 := ht₂.le.trans (by exact_mod_cast hg1)
  let u := (k : ℝ) + t
  have hku : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK.trans hk
  have hu : 1 ≤ u := by unfold u; linarith
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  let A : ℝ := td.aConst r j
  let X : ℝ := td.bConst r j
  let Y : ℝ := td.bLin r j
  let Z : ℝ := td.bQuad r j
  have hlin : (td.aLin r j : ℝ) = -Z := by
    have h := hzero r hr j hj
    have hR : (td.aLin r j : ℝ) + (td.bQuad r j : ℝ) = 0 := by exact_mod_cast h
    linarith
  have he : φ u = A + Y - Z * t + (X - Y * t + Z * t ^ 2) / u := by
    have hcov := td.cov k hk j hj t ht₁ ht₂
    change φ u = A + (td.aLin r j : ℝ) * k + (X + Y * k + Z * (k : ℝ) ^ 2) / u at hcov
    rw [hcov, hlin]
    have hk' : (k : ℝ) = u - t := by unfold u; ring
    rw [hk']
    field_simp [hu₀.ne'] <;> ring
  have hz : |Z * t| ≤ |Z| := by
    rw [abs_mul, abs_of_nonneg ht0]
    simpa using mul_le_mul_of_nonneg_left ht1 (abs_nonneg Z)
  have hy : |Y * t| ≤ |Y| := by
    rw [abs_mul, abs_of_nonneg ht0]
    simpa using mul_le_mul_of_nonneg_left ht1 (abs_nonneg Y)
  have hz2 : |Z * t ^ 2| ≤ |Z| := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ht1 ht0]
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    simpa using mul_le_mul_of_nonneg_left ht2 (abs_nonneg Z)
  have hnum : |X - Y * t + Z * t ^ 2| ≤ |X| + |Y| + |Z| := by
    refine (abs_add_le _ _).trans ?_
    have hxy : |X - Y * t| ≤ |X| + |Y * t| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le X (-(Y * t))
    linarith
  have hdiv : |(X - Y * t + Z * t ^ 2) / u| ≤ |X| + |Y| + |Z| := by
    rw [abs_div, abs_of_pos hu₀]
    exact (div_le_self (abs_nonneg _) hu).trans hnum
  have hconst : |A + Y - Z * t| ≤ |A| + |Y| + |Z| := by
    have h := abs_add_le (A + Y) (-(Z * t))
    simp only [abs_neg, ← sub_eq_add_neg] at h
    linarith [abs_add_le A Y]
  have hφ : |φ u| ≤ B r j := by
    rw [he]
    apply (abs_add_le _ _).trans
    change _ ≤ |A| + |X| + 2 * |Y| + 2 * |Z|
    linarith
  calc
    _ ≤ B r j := hφ
    _ ≤ ∑ j' ∈ Finset.range td.pieces, B r j' :=
      Finset.single_le_sum (f := B r) (fun j' _ => hB r j') (Finset.mem_range.mpr hj)
    _ ≤ _ := Finset.single_le_sum (f := fun r' => ∑ j' ∈ Finset.range td.pieces, B r' j')
      (fun r' _ => Finset.sum_nonneg fun j' _ => hB r' j') (Finset.mem_range.mpr hr)

end CatalanCore.Uniform.Content.Generic.UR
