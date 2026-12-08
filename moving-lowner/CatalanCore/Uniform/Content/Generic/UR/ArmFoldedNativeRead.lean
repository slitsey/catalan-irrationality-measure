module

public import CatalanCore.Uniform.Content.Generic.UR.ArmFoldedPeriod
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- An actual endpoint at bounded distance from its nominal cut reads
the counted period bound on every retained residue. -/
theorem armFolded_endpoint_lt (q : ℚ) (actual p σ j : ℕ) (B : ℚ)
    (hp : 0 < p) (hB : 0 ≤ B) (h₀ : B < (σ : ℚ)) (h₁ : B < (p : ℚ) - σ)
    (hCut : B < |(σ : ℚ) - p * (q - (⌊q⌋ : ℤ))|)
    (hActual : |(actual : ℚ) - p * q| ≤ B) :
    σ + p * j < actual ↔
      j < (⌊q⌋ + if q - (⌊q⌋ : ℤ) < (σ : ℚ) / p then 0 else 1).toNat := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hw₀ : 0 < (σ : ℚ) / p := div_pos (hB.trans_lt h₀) hpQ
  have hw₁ : (σ : ℚ) / p < 1 := (div_lt_one hpQ).mpr (by linarith only [hB, h₁])
  have hAway : (σ : ℚ) / p ≠ q - (⌊q⌋ : ℤ) := by
    intro he
    have hh := (div_eq_iff hpQ.ne').mp he
    rw [mul_comm (p : ℚ), ← hh, sub_self, abs_zero] at hCut
    exact hCut.not_ge hB
  have hMargin := armFolded_period_margin q (σ : ℚ) (p : ℚ) B j 0 hpQ h₀ h₁ hCut
  simp only [Int.cast_zero, add_zero] at hMargin
  have hCmp := (armPhysical_compare_of_margin hActual hMargin).2
  have hScale : ((j : ℚ) + (σ : ℚ) / p) * p = (σ : ℚ) + p * j := by
    rw [add_mul, div_mul_cancel₀ _ hpQ.ne']
    ring
  have hNom : (σ : ℚ) + p * j < p * q ↔ (j : ℚ) + (σ : ℚ) / p < q := by
    rw [← hScale, mul_comm (p : ℚ), mul_lt_mul_iff_of_pos_right hpQ]
  calc
    σ + p * j < actual ↔ (σ : ℚ) + p * j < (actual : ℚ) := by exact_mod_cast Iff.rfl
    _ ↔ (σ : ℚ) + p * j < p * q := hCmp
    _ ↔ (j : ℚ) + (σ : ℚ) / p < q := hNom
    _ ↔ _ := armFolded_label_lt q ((σ : ℚ) / p) j hw₀ hw₁ hAway

/-- The suffix endpoint differs from its unrounded nominal value by at
most two spacings, independent of the shared rank. -/
theorem armMode_suffix_endpoint_error (M : TranslatedArmMode) {shifts : List ℚ}
    (hM : M.Covers shifts) (n : ℕ) :
    |((n + 2 * armModeSuffixAt M n : ℕ) : ℚ) - (1 + 2 * armModeRankSuffix M) * n| ≤ 2 := by
  have hF := Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM).le (by positivity : (0 : ℚ) ≤ n))
  have hF' := Nat.lt_floor_add_one (armModeRankSuffix M * (n : ℚ))
  change (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n at hF
  change armModeRankSuffix M * n < (armModeSuffixAt M n : ℚ) + 1 at hF'
  rw [abs_le]
  push_cast
  exact ⟨by linarith only [hF'], by linarith only [hF]⟩

/-- For a retained residue, whether the kth physical translated pole
precedes the node is the exact counted floor test. -/
theorem armFolded_native_pole_before (s g : ℚ) (n p u σ j k : ℕ)
    (hn : 0 < n) (hp : 0 < p) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hg : 0 ≤ g)
    (h₀ : (1 : ℚ) < σ) (h₁ : (1 : ℚ) < (p : ℚ) - σ)
    (hCut : (1 : ℚ) < |(σ : ℚ) - p *
      ((lownerLambdaPhase s u - g * (n : ℚ) / p) -
         (⌊lownerLambdaPhase s u - g * (n : ℚ) / p⌋ : ℤ))|) :
    let q := lownerLambdaPhase s u - g * (n : ℚ) / p
    (p : ℚ) * (lownerLambdaPhase s u + k) -
        (⌊g * (n : ℚ)⌋₊ : ℕ) - s < (σ + p * j : ℕ) ↔
      k < ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < (σ : ℚ) / p then 1 else 0).toNat := by
  let q := lownerLambdaPhase s u - g * (n : ℚ) / p
  let w := (σ : ℚ) / p
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hw₀ : 0 < w := div_pos (by linarith only [h₀]) hpQ
  have hw₁ : w < 1 := (div_lt_one hpQ).mpr (by linarith only [h₁])
  have hEq : ((lownerLambdaPhase s u + k) * ((p : ℚ) / n) - g) * n =
      (p : ℚ) * (q + (k : ℚ)) := by
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hnQ.ne']
    dsimp [q]
    field_simp
    <;> ring
  have hNode : (w + (j : ℚ)) * p = ((σ + p * j : ℕ) : ℚ) := by
    rw [add_mul, div_mul_cancel₀ _ hpQ.ne']
    push_cast
    ring
  have hMargin := armFolded_period_margin q (σ : ℚ) (p : ℚ) 1 j (k : ℤ) hpQ h₀ h₁ hCut
  simp only [Int.cast_natCast] at hMargin
  have hAway : (1 : ℚ) < |((σ + p * j : ℕ) : ℚ) -
      ((lownerLambdaPhase s u + k) * ((p : ℚ) / n) - g) * n| := by
    simpa only [hEq, Nat.cast_add, Nat.cast_mul] using hMargin
  change _ ↔ k < ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < w then 1 else 0).toNat
  rw [(armPhysical_pole_cut s g p u k n ((σ + p * j : ℕ) : ℚ) hs hs₁ hg hn hAway).1, hEq, ← hNode]
  rw [mul_comm (p : ℚ), mul_lt_mul_iff_of_pos_right hpQ, add_comm w]
  exact armFolded_period_lt q w k j hw₀ hw₁

/-- The actual translated prefix is the same rational period sum as the
counted formula. Its finite cap is the class period bound. -/
theorem armFolded_native_head_sum (s g c : ℚ) (label n p u σ j N e : ℕ)
    (hn : 0 < n) (hp : 0 < p) (hs : 0 < s) (hs₁ : s ≤ 1) (hg : 0 ≤ g)
    (hNum : |s.num| < (p : ℤ)) (hu : u.Coprime s.den) (hClass : p ≡ u [MOD s.den])
    (hEarly : ∀ i < ⌊g * (n : ℚ)⌋₊, ¬ lownerPoleAt p i s)
    (h₀ : (1 : ℚ) < σ) (h₁ : (1 : ℚ) < (p : ℚ) - σ)
    (hCut : (1 : ℚ) < |(σ : ℚ) - p *
      ((lownerLambdaPhase s u - g * (n : ℚ) / p) -
         (⌊lownerLambdaPhase s u - g * (n : ℚ) / p⌋ : ℤ))|)
    (hBound : (σ : ℚ) / p + j + g * (n : ℚ) / p < N) :
    let q := lownerLambdaPhase s u - g * (n : ℚ) / p
    let count := ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < (σ : ℚ) / p then 1 else 0).toNat
    (∑ i ∈ Finset.range (σ + p * j),
      lownerLambdaLeadingTerm p (⌊g * (n : ℚ)⌋₊ + i) e e s c) =
      ∑ k ∈ Finset.range (min N count), ((⟨label, lownerLambdaPhase s u, e, c⟩ :
        LownerHurwitzTerm).digit k).value := by
  let G := ⌊g * (n : ℚ)⌋₊
  let t := σ + p * j
  let q := lownerLambdaPhase s u - g * (n : ℚ) / p
  let w := (σ : ℚ) / p
  let η := w + j + g * (n : ℚ) / p
  let count := ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < w then 1 else 0).toNat
  have hNr : (η : ℝ) < N := by exact_mod_cast hBound
  have hN : 0 < N := by
    have hη₀ : 0 ≤ η := by
      dsimp [η, w]
      positivity
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.cast_zero] at hBound
    exact (not_lt_of_ge hη₀) hBound
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hw₀ : 0 < w := div_pos (by linarith only [h₀]) hpQ
  have hw₁ : w < 1 := (div_lt_one hpQ).mpr (by linarith only [h₁])
  have hNom (k : ℕ) : (lownerLambdaPhase s u : ℝ) + k < (η : ℝ) ↔ k < count := by
    have hQ : lownerLambdaPhase s u + (k : ℚ) < η ↔ k < count := by
      rw [← armFolded_period_lt q w k j hw₀ hw₁]
      dsimp [q, η]
      constructor <;> intro h <;> linarith only [h]
    exact_mod_cast hQ
  have hNz (i : ℕ) (_ : i < G + t) : (s.den : ℤ) * (i : ℤ) + s.num ≠ 0 := by
    have hn' := (Rat.num_pos).mpr hs
    positivity
  have hCutAt (k : ℕ) :
      (p : ℚ) * (lownerLambdaPhase s u + k) - s < G + t ↔
        (lownerLambdaPhase s u : ℝ) + k < (η : ℝ) := by
    rw [hNom]
    have he : (p : ℚ) * (lownerLambdaPhase s u + k) - s < G + t ↔
        (p : ℚ) * (lownerLambdaPhase s u + k) - (G : ℚ) - s < (t : ℚ) := by
      constructor <;> intro h <;> linarith only [h]
    exact he.trans (armFolded_native_pole_before s g n p u σ j k hn hp hs.le hs₁ hg h₀ h₁ hCut)
  have hSum := armPhysical_leading_period_sum (p := p) (u := u) (t := t)
    (G := G) (N := N) (e := e) (m := e) s c hNum hu hClass hN hNr hNz hEarly hCutAt
  simp only [eq_self, ite_true, hNom] at hSum
  rw [← Finset.sum_filter] at hSum
  have hSet : (Finset.range N).filter (fun k => k < count) =
      Finset.range (min N count) := by
    ext k
    simp [lt_min_iff]
  rw [hSet] at hSum
  change (∑ i ∈ Finset.range t, lownerLambdaLeadingTerm p (G + i) e e s c) = _
  refine hSum.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp [LownerHurwitzTerm.digit, div_eq_mul_inv, inv_pow]

#print axioms armFolded_endpoint_lt
#print axioms armMode_suffix_endpoint_error
#print axioms armFolded_native_pole_before
#print axioms armFolded_native_head_sum

end CatalanCore.Uniform.Content.Generic.UR
