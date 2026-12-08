module

public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeBulk
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

private theorem armNative_size (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {K : Type*} [Field K] (X : K) (n : ℕ) (deleted : List ℕ) :
    (armNativeFrame D M n deleted X).n ≤ n + armModeSuffixAt M n := by
  change (rowSet n (armModeSuffixAt M n) deleted).card ≤ _
  rw [rowSet_card, lownerLambda_core_card]
  exact Nat.add_le_add_right
    ((Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range n)) _

/-- The constant low part of the order-one class law is a valid price on
the native frame, uniformly in its paired deletions. -/
theorem armNative_simple_low (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hM : M.Covers D.shifts)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hOrder : ∀ a ∈ D.collectedTerms, a.2.1 ≤ 1) (deleted : List ℕ) :
    (⌊(-2 * (1 + (armModeRankSuffix M : ℝ))) * (n : ℝ)⌋ : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  let F := armNativeFrame D M n deleted (betaGaussX p)
  have hNative := armNative_bulk_trivial D M hn hLarge hOrder deleted
  have hSize := armNative_size D M (betaGaussX p) n deleted
  have hM' : (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n :=
    Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM).le (by positivity))
  have hRat : (F.n : ℚ) ≤ (1 + armModeRankSuffix M) * n := by
    have hs : (F.n : ℚ) ≤ (n : ℚ) + armModeSuffixAt M n := by exact_mod_cast hSize
    rw [add_mul, one_mul]
    exact hs.trans (add_le_add_right hM' _)
  have hReal : (F.n : ℝ) ≤ (1 + (armModeRankSuffix M : ℝ)) * n := by exact_mod_cast hRat
  refine le_trans ?_ hNative
  have hFloor : ⌊(-2 * (1 + (armModeRankSuffix M : ℝ))) * (n : ℝ)⌋ ≤ -((2 * F.n : ℕ) : ℤ) := by
    apply (Int.cast_le (R := ℝ)).mp
    refine (Int.floor_le _).trans ?_
    push_cast
    nlinarith only [hReal]
  exact_mod_cast hFloor

private theorem armFoldDen_dvd (s : ℚ) (shifts : List ℚ) (b : ℕ)
    (h : s.den ∣ b ∨ s ∈ shifts) :
    s.den ∣ shifts.foldl (fun a q => a.lcm q.den) b := by
  induction shifts generalizing b with
  | nil => simpa using h
  | cons t shifts ih =>
    apply ih
    rcases h with hd | hs
    · exact Or.inl (hd.trans (Nat.dvd_lcm_left _ _))
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inl (Nat.dvd_lcm_right _ _)
      · exact Or.inr hs

private theorem armPrimeClass_modEq (D : TranslatedArmDesign) (s : ℚ)
    (hs : s ∈ D.shifts) (p : ℕ) :
    p ≡ (p : ZMod (armConductor D)).val [MOD s.den] := by
  have h := armFoldDen_dvd s D.shifts 2 (Or.inr hs)
  change s.den ∣ armConductor D at h
  apply Nat.ModEq.of_dvd h
  rw [ZMod.val_natCast]
  exact (Nat.mod_modEq _ _).symm

private theorem armHead_mem (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (s : ℚ) (hs : s ∈ D.shifts) :
    ∃ i : ℕ, (⟨i + 2, s, (lownerLambdaPoleIndex s u : ℚ) / s.den, armModeRankMove M s⟩ :
      LownerArmHead) ∈ (lownerArmClass D M u).heads := by
  have hz : s ∈ D.shifts.zipIdx.map Prod.fst := by simpa only [List.zipIdx_map_fst]
  obtain ⟨⟨t, i⟩, hi, he⟩ := List.mem_map.mp hz
  change t = s at he
  subst t
  rw [lownerArmClass]
  exact ⟨i, List.mem_map.mpr ⟨(s, i), hi, rfl⟩⟩

private theorem armMaxFold_ge_start {α : Type*} (xs : List α) (f : α → ℚ) (b : ℚ) :
    b ≤ xs.foldl (fun a x => max a (f x)) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih => exact (le_max_left b (f a)).trans (ih _)

private theorem armMaxFold_ge {α : Type*} (xs : List α) (f : α → ℚ) (b : ℚ)
    (y : α) (hy : y ∈ xs) : f y ≤ xs.foldl (fun a x => max a (f x)) b := by
  induction xs generalizing b with
  | nil => simp at hy
  | cons a xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with he | hy'
    · subst y
      exact (le_max_right _ _).trans (armMaxFold_ge_start xs f _)
    · exact ih _ hy'

private theorem armHead_pole_start {s : ℚ} {p u i : ℕ}
    (hs : 0 < s) (hp : p.Prime) (hNum : |s.num| < (p : ℤ)) (hDen : ¬ p ∣ s.den)
    (hClass : p ≡ u [MOD s.den]) (hPole : lownerPoleAt p i s) :
    (p : ℚ) * ((lownerLambdaPoleIndex s u : ℚ) / s.den) ≤ (i : ℚ) + s := by
  have huv : u.Coprime s.den := by
    apply (ZMod.isUnit_iff_coprime u s.den).mp
    rw [← (ZMod.natCast_eq_natCast_iff p u s.den).mpr hClass]
    exact (ZMod.isUnit_iff_coprime p s.den).mpr ((hp.coprime_iff_not_dvd).mpr hDen)
  have hNz : (s.den : ℤ) * (i : ℤ) + s.num ≠ 0 := by
    have hPos : 0 < s.num := (Rat.num_pos).mpr hs
    positivity
  obtain ⟨k, hk⟩ := (lownerLambda_pole_iff_nat_lattice s hNum huv hClass hNz).mp hPole
  rw [lownerLambda_pole_position s hk]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Above the exact low endpoint the unshifted recentering prefix has no
polar increment. This is the same physical prefix used by the diagonal digit. -/
theorem armNative_early_no_pole (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hAbove : (lownerArmClass D M (p : ZMod (armConductor D)).val).lowerEnd < (p : ℚ) / n)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (j : ℕ)
    (hj : j < armModeMoveAt M n t.1) : ¬ lownerPoleAt p j t.1 := by
  let u := (p : ZMod (armConductor D)).val
  let s := t.1
  let g := armModeRankMove M s
  let phase := (lownerLambdaPoleIndex s u : ℚ) / s.den
  obtain ⟨hs, hs₁, _⟩ := hD.2.2.2.1 t ht
  have hShift : s ∈ D.shifts := by
    simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
      (List.mem_map.mpr ⟨t, ht, rfl⟩ : s ∈ D.collectedTerms.map Prod.fst)
  obtain ⟨k, hk⟩ := armHead_mem D M u s hShift
  have hStart : (s.den : ℚ) * g ≤ (lownerArmClass D M u).lowerEnd := by
    apply armMaxFold_ge _ (fun h : LownerArmHead => (h.shift.den : ℚ) * h.move) _
      _ hk
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hNg : (s.den : ℚ) * (g * n) < (p : ℚ) := by
    rw [← mul_assoc]
    exact (lt_div_iff₀ hnQ).mp (hStart.trans_lt hAbove)
  have hden : (0 : ℚ) < s.den := by exact_mod_cast s.den_pos
  have hPhase : (1 : ℚ) / s.den ≤ phase := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast (lownerLambdaPoleIndex_bounds s u).1) hden.le
  have hMove : (armModeMoveAt M n s : ℚ) ≤ g * n :=
    Nat.floor_le (mul_nonneg (armModeRankMove_nonneg M (hD.2.2.2.2.2 M hM) s) hnQ.le)
  have hJ : (j : ℚ) + s ≤ g * n := by
    have hj' : (j : ℚ) + 1 ≤ armModeMoveAt M n s := by exact_mod_cast hj
    exact (add_le_add_right hs₁ _).trans (hj'.trans hMove)
  intro hPole
  have hHeight := (armNative_prime_height D M hn hp hLarge).2 t ht
  have hpole := armHead_pole_start hs hp hHeight.1 hHeight.2.1
    (armPrimeClass_modEq D s hShift p) hPole
  have hlt : g * n < (p : ℚ) * phase := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hPhase hpQ.le)
    rw [mul_one_div]
    exact (lt_div_iff₀ hden).mpr (by simpa only [mul_comm (g * (n : ℚ))] using hNg)
  exact hlt.not_ge (hpole.trans hJ)

/-- The actual recentered Gauss probe is integral before normalization in
the body of an order-one class. -/
theorem armNative_centre_no_early (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hAbove : (lownerArmClass D M (p : ZMod (armConductor D)).val).lowerEnd < (p : ℚ) / n) :
    0 ≤ gaussVal p Unit (betaGaussX p - (armModeOffsetAt D M n : GaussK p Unit)) := by
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP : gaussVal p Unit (p : GaussK p Unit) = 1 := by
    rw [hpv.nat p hp.pos, Nat.Prime.multiplicity_self]
    rfl
  have hHeight := (armNative_prime_height D M hn hp hLarge).2
  have h := armNative_centre_integral D M (n := n) (e := 0) hpv hP (betaGaussX_nonneg p)
    (fun t ht => (hHeight t ht).2.2.1) (by
      intro t ht j hj
      have hunit := lownerShiftUnit hpv t.1 (hHeight t ht).2.1 j
        (armNative_early_no_pole D M hD hM hn hp hLarge hAbove t ht j hj)
      exact ⟨0, Or.inr (by simp [hunit]), by simp⟩)
  simpa only [pow_zero, one_mul] using h

private theorem armNative_upper_head (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (s : ℚ) (hs : s ∈ D.shifts) :
    (1 + 2 * armModeRankSuffix M + armModeRankMove M s) /
        ((lownerLambdaPoleIndex s u : ℚ) / s.den) ≤
      (lownerArmClass D M u).upperEnd := by
  obtain ⟨i, hi⟩ := armHead_mem D M u s hs
  rw [LownerArmClass.upperEnd]
  have h := armMaxFold_ge _ (fun h : LownerArmHead => ((lownerArmClass D M u).upper + h.move) / h.phase)
    0 _ hi
  have hUpper : (lownerArmClass D M u).upper = 1 + 2 * armModeRankSuffix M := by
    rw [LownerArmClass.upper, lownerArmClass]
    rfl
  simpa only [hUpper] using h

private theorem armNative_upper_no_pole (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hAbove : (lownerArmClass D M (p : ZMod (armConductor D)).val).upperEnd < (p : ℚ) / n)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (j : ℕ)
    (hj : j < armModeMoveAt M n t.1 + (n + 2 * armModeSuffixAt M n)) :
    ¬ lownerPoleAt p j t.1 := by
  let u := (p : ZMod (armConductor D)).val
  let s := t.1
  let lo := 1 + 2 * armModeRankSuffix M
  let g := armModeRankMove M s
  let phase := (lownerLambdaPoleIndex s u : ℚ) / s.den
  obtain ⟨hs, hs₁, _⟩ := hD.2.2.2.1 t ht
  have hM' := hD.2.2.2.2.2 M hM
  have hShift : s ∈ D.shifts := by
    simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
      (List.mem_map.mpr ⟨t, ht, rfl⟩ : s ∈ D.collectedTerms.map Prod.fst)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hDen : (0 : ℚ) < s.den := by exact_mod_cast s.den_pos
  have hPhase : 0 < phase := by
    exact div_pos (by exact_mod_cast (lownerLambdaPoleIndex_bounds s u).1) hDen
  have h := (armNative_upper_head D M u s hShift).trans_lt hAbove
  change (lo + g) / phase < (p : ℚ) / n at h
  have hEnd : (lo + g) * n < (p : ℚ) * phase := by
    have hh := (div_lt_iff₀ hPhase).mp h
    rw [div_mul_eq_mul_div] at hh
    exact (lt_div_iff₀ hnQ).mp hh
  have hMove : (armModeMoveAt M n s : ℚ) ≤ g * n :=
    Nat.floor_le (mul_nonneg (armModeRankMove_nonneg M hM' s) hnQ.le)
  have hSuffix : (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n :=
    Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM').le hnQ.le)
  change j < armModeMoveAt M n s + (n + 2 * armModeSuffixAt M n) at hj
  have hj' : (j : ℚ) + 1 ≤ (armModeMoveAt M n s : ℚ) + n + 2 * armModeSuffixAt M n := by
    have hNat : j + 1 ≤ armModeMoveAt M n s + n + 2 * armModeSuffixAt M n := by
      simpa only [Nat.add_assoc] using Nat.succ_le_of_lt hj
    exact_mod_cast hNat
  have hJ : (j : ℚ) + s ≤ (lo + g) * n := by
    dsimp [lo]
    linarith only [hj', hs₁, hMove, hSuffix]
  intro hPole
  have hHeight := (armNative_prime_height D M hn hp hLarge).2 t ht
  have hpole := armHead_pole_start hs hp hHeight.1 hHeight.2.1
    (armPrimeClass_modEq D s hShift p) hPole
  exact hEnd.not_ge (hpole.trans hJ)

private theorem armNative_upper_span (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} (hn : 0 < n)
    (hAbove : (lownerArmClass D M (p : ZMod (armConductor D)).val).upperEnd < (p : ℚ) / n) :
    n + 2 * armModeSuffixAt M n < p := by
  let u := (p : ZMod (armConductor D)).val
  have hM' := hD.2.2.2.2.2 M hM
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hD.2.1
  let s := t.1
  have hShift : s ∈ D.shifts := by
    simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
      (List.mem_map.mpr ⟨t, ht, rfl⟩ : s ∈ D.collectedTerms.map Prod.fst)
  let phase := (lownerLambdaPoleIndex s u : ℚ) / s.den
  have hDen : (0 : ℚ) < s.den := by exact_mod_cast s.den_pos
  obtain ⟨hp₁, hp₂⟩ := lownerLambdaPoleIndex_bounds s u
  have hPhase : 0 < phase := div_pos (by exact_mod_cast hp₁) hDen
  have hPhase₁ : phase ≤ 1 := (div_le_one hDen).mpr (by exact_mod_cast hp₂)
  have hMove := armModeRankMove_nonneg M hM' s
  have hSigma := armModeRankSuffix_pos M hM'
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have h := (armNative_upper_head D M u s hShift).trans_lt hAbove
  change (1 + 2 * armModeRankSuffix M + armModeRankMove M s) / phase < (p : ℚ) / n at h
  have h₁ : 1 + 2 * armModeRankSuffix M ≤
      (1 + 2 * armModeRankSuffix M + armModeRankMove M s) / phase := by
    apply (le_div_iff₀ hPhase).mpr
    exact (mul_le_of_le_one_right (by positivity) hPhase₁).trans (le_add_of_nonneg_right hMove)
  have hLength := mul_lt_mul_of_pos_right (h₁.trans_lt h) hnQ
  rw [div_mul_cancel₀ _ hnQ.ne'] at hLength
  have hSuffix : (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n :=
    Nat.floor_le (mul_nonneg hSigma.le hnQ.le)
  have he : (n : ℚ) + 2 * armModeSuffixAt M n < p := by
    linarith only [hLength, hSuffix]
  exact_mod_cast he

/-- Above the exact upper class endpoint every raw native entry is integral.
This uses the same translated prefixes and the actual recentered Gauss probe. -/
theorem armNative_upper_integral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hAbove : max (lownerArmClass D M (p : ZMod (armConductor D)).val).lowerEnd
      (lownerArmClass D M (p : ZMod (armConductor D)).val).upperEnd < (p : ℚ) / n)
    (deleted : List ℕ) :
    0 ≤ armNativeValuation D M n deleted p := by
  have hp : p.Prime := Fact.out
  let K := GaussK p Unit
  let v := gaussVal p Unit
  let m := armModeSuffixAt M n
  let data : RatData K := RatData.ofTerms (armModeTermsAt D M n)
  let centre : K := betaGaussX p - (armModeOffsetAt D M n : K)
  let F := frameOfCell data centre n m deleted
  have hpv : PAdicVal v p := gaussVal_padicVal p Unit
  have hlo := (le_max_left _ _).trans_lt hAbove
  have hhi := (le_max_right _ _).trans_lt hAbove
  have hSpan := armNative_upper_span D M hD hM hn hhi
  have hCentre : 0 ≤ v centre := armNative_centre_no_early D M hD hM hn hLarge hlo
  have hHeight := (armNative_prime_height D M hn hp hLarge).2
  have hTerm (a : RatTerm K) (ha : a ∈ data.terms) (j : ℕ) (hj : j < n + 2 * m) :
      0 ≤ v a.coeff ∧ v ((j : K) + a.shift) = 0 := by
    simp only [data, RatData.ofTerms, armModeTermsAt, List.map_map] at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    have he : (j : K) + ((t.1 + (armModeMoveAt M n t.1 : ℚ) : ℚ) : K) =
        ((j + armModeMoveAt M n t.1 : ℕ) : K) + (t.1 : K) := by
      push_cast
      ring
    have hNo := armNative_upper_no_pole D M hD hM hn hp hLarge hhi t ht
      (j + armModeMoveAt M n t.1) (by omega)
    refine ⟨lownerRatIntegral hpv _ (hHeight t ht).2.2.1, ?_⟩
    change v ((j : K) + ((t.1 + (armModeMoveAt M n t.1 : ℚ) : ℚ) : K)) = 0
    rw [he]
    exact lownerShiftUnit hpv t.1 (hHeight t ht).2.1 _ hNo
  have hR (j : ℕ) (hj : j < n + 2 * m) : 0 ≤ v (data.r (j : K)) := by
    rw [RatData.r]
    have hPoly : data.q = 0 := rfl
    rw [hPoly, Polynomial.eval_zero, add_zero]
    apply v_list_sum_nonneg
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc, hs⟩ := hTerm a ha j hj
    simpa [AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hs] using hc
  have hDr (j : ℕ) (hj : j < n + 2 * m) : 0 ≤ v (data.dr (j : K)) := by
    rw [RatData.dr]
    have hPoly : data.q = 0 := rfl
    rw [hPoly, Polynomial.derivative_zero, Polynomial.eval_zero, add_zero]
    apply v_list_sum_nonneg
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc, hs⟩ := hTerm a ha j hj
    simpa [AddValuation.map_mul, AddValuation.map_neg, AddValuation.map_inv, AddValuation.map_pow, hs]
      using add_nonneg (hpv.nat_nonneg a.ord) hc
  have hNode (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ t ∧ t < (n + 2 * m : ℕ) :=
    lownerLambda_node_bounds data centre n m deleted ht
  have hf (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ v (F.f t) := by
    obtain ⟨ht0, ht1⟩ := hNode t ht
    rw [← Int.toNat_of_nonneg ht0, frameOfCell_f]
    exact v.map_le_sum fun j hj => hR j ((Finset.mem_range.mp hj).trans (by omega))
  rw [armNativeValuation, dif_pos hp]
  change 0 ≤ v F.lowner.det
  apply v_det_nonneg
  intro i j
  have hI := CauchyFrame.xs_mem_nodes F i
  have hJ := CauchyFrame.ys_mem_nodes F j
  by_cases he : F.xs i = F.ys j
  · rw [CauchyFrame.lowner_apply_diag _ _ _ he]
    obtain ⟨ht0, ht1⟩ := hNode _ hI
    rw [← Int.toNat_of_nonneg ht0, frameOfCell_d, mul_one, sub_zero]
    exact (le_min hCentre (v.map_le_sum fun k hk =>
      hDr k ((Finset.mem_range.mp hk).trans (by omega)))).trans (v.map_add _ _)
  · have hGap : |F.ys j - F.xs i| < (p : ℤ) := by
      have hspan : ((n + 2 * m : ℕ) : ℤ) < p := by exact_mod_cast hSpan
      have hi := hNode _ hI
      have hj := hNode _ hJ
      rw [abs_lt]
      constructor <;> omega
    have hUnit := lownerIntVal_zero hpv (F.ys j - F.xs i) fun hd =>
      he (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hGap)).symm
    rw [CauchyFrame.lowner_apply_ne _ _ _ he, AddValuation.map_mul, AddValuation.map_inv,
      hUnit, neg_zero, zero_add]
    exact v.map_le_sub (hf _ hJ) (hf _ hI)

#print axioms armNative_simple_low
#print axioms armNative_early_no_pole
#print axioms armNative_centre_no_early
#print axioms armNative_upper_integral

end CatalanCore.Uniform.Content.Generic.UR
