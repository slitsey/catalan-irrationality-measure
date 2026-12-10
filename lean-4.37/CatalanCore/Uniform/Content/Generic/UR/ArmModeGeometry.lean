module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

private def spanFactor (M : TranslatedArmMode) : ℕ :=
  1 + 2 * (armModeRankSuffix M).num.natAbs

private def moveFactor (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  (D.shifts.map fun s => (armModeRankMove M s).num.natAbs).foldr max 0

private theorem rat_le_abs_num (q : ℚ) : q ≤ (q.num.natAbs : ℚ) := by
  have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    simpa only [Int.cast_natCast] using (Int.cast_mono (R := ℚ) (show q.num ≤ (q.num.natAbs : ℤ) from Int.le_natAbs))
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast (show 1 ≤ q.den from q.den_pos)
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ ≤ _ := (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr
      (hnum.trans (le_mul_of_one_le_right (by positivity : (0 : ℚ) ≤ q.num.natAbs) hd))

private theorem floor_mul_le (q : ℚ) (n : ℕ) :
    ⌊q * (n : ℚ)⌋₊ ≤ q.num.natAbs * n := by
  have h := Nat.floor_mono (mul_le_mul_of_nonneg_right (rat_le_abs_num q)
    (show (0 : ℚ) ≤ n by positivity))
  simpa only [← Nat.cast_mul, Nat.floor_natCast] using h

private theorem arm_span_le_end (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    spanFactor M ≤ armModePrimeEnd D M := by
  unfold armModePrimeEnd
  exact le_max_left _ _

private theorem arm_coeff_height (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {t : ℚ × ℕ × ℚ} (ht : t ∈ D.collectedTerms) :
    max t.2.2.den (t.1.num.natAbs + t.1.den * (moveFactor D M + spanFactor M)) ≤
      armModePrimeEnd D M := by
  unfold armModePrimeEnd
  apply le_trans _ (le_max_right _ _)
  exact HOL.le_foldr_max (List.mem_map.mpr ⟨t, ht, rfl⟩)

private theorem arm_move_num_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {s : ℚ} (hs : s ∈ D.shifts) :
    (armModeRankMove M s).num.natAbs ≤ moveFactor D M :=
  HOL.le_foldr_max (List.mem_map.mpr ⟨s, hs, rfl⟩)

private theorem mem_arm_shifts_iff (D : TranslatedArmDesign) (s : ℚ) :
    s ∈ D.shifts ↔ ∃ t ∈ D.collectedTerms, t.1 = s := by
  simp [TranslatedArmDesign.shifts, List.mem_map]

theorem armModeRankSuffix_pos (M : TranslatedArmMode) {heads : List ℚ} (hM : M.Covers heads) :
    0 < armModeRankSuffix M := by
  unfold armModeRankSuffix
  have h := hM.2.1
  exact div_pos hM.1 (by linarith)

theorem armModeRankMove_nonneg (M : TranslatedArmMode) {heads : List ℚ} (hM : M.Covers heads)
    (s : ℚ) : 0 ≤ armModeRankMove M s := by
  unfold armModeRankMove
  have h := hM.2.1
  exact div_nonneg (M.moveOf_nonneg hM s) (by linarith)

theorem armModeLast_bound (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    n + 2 * armModeSuffixAt M n ≤ armModePrimeEnd D M * n := by
  have hS := floor_mul_le (armModeRankSuffix M) n
  calc
    _ ≤ spanFactor M * n := by
      dsimp [spanFactor, armModeSuffixAt]
      rw [add_mul, one_mul, mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hS) _
    _ ≤ _ := Nat.mul_le_mul_right n (arm_span_le_end D M)

/-- The same physical height controls coefficient denominators and translated pole numerators. -/
theorem armModeHeight_bounds (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    (hn : 0 < n) (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
    let last := n + 2 * armModeSuffixAt M n
    let B := armModePrimeEnd D M * n
    t.2.2.den ≤ B ∧ t.1.num.natAbs + t.1.den * (armModeMoveAt M n t.1 + last) ≤ B := by
  dsimp only
  have hs : t.1 ∈ D.shifts := (mem_arm_shifts_iff D _).mpr ⟨t, ht, rfl⟩
  have hm : armModeMoveAt M n t.1 ≤ moveFactor D M * n :=
    (floor_mul_le _ _).trans (Nat.mul_le_mul_right _ (arm_move_num_le D M hs))
  have hlast : n + 2 * armModeSuffixAt M n ≤ spanFactor M * n := by
    dsimp [spanFactor, armModeSuffixAt]
    rw [add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (floor_mul_le _ _)) _
  have hc := arm_coeff_height D M ht
  refine ⟨(le_max_left _ _).trans (hc.trans (Nat.le_mul_of_pos_right _ hn)), ?_⟩
  calc
    _ ≤ t.1.num.natAbs * n + t.1.den * ((moveFactor D M + spanFactor M) * n) := by
      apply Nat.add_le_add (Nat.le_mul_of_pos_right _ hn)
      rw [add_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hm hlast)
    _ = (t.1.num.natAbs + t.1.den * (moveFactor D M + spanFactor M)) * n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((le_max_right _ _).trans hc)

private theorem max_foldl_ge_start {α : Type*} (f : α → ℚ) (as : List α) (b : ℚ) :
    b ≤ as.foldl (fun a s => max a (f s)) b := by
  induction as generalizing b with
  | nil => exact le_rfl
  | cons s as ih => exact (le_max_left _ _).trans (ih _)

private theorem max_foldl_le {α : Type*} (f : α → ℚ) (as : List α) (b B : ℚ)
    (hb : b ≤ B) (h : ∀ s ∈ as, f s ≤ B) :
    as.foldl (fun a s => max a (f s)) b ≤ B := by
  induction as generalizing b with
  | nil => exact hb
  | cons s as ih =>
    exact ih _ (max_le hb (h s List.mem_cons_self)) fun t ht => h t (List.mem_cons_of_mem s ht)

theorem armModeClass_domain (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hM : M.Covers D.shifts) :
    let a := lownerArmClass D M u
    0 < a.lowerEnd ∧ 0 ≤ a.upperEnd ∧ a.upperEnd ≤ (armModePrimeEnd D M : ℚ) := by
  have hs := armModeRankSuffix_pos M hM
  have hB : (0 : ℚ) ≤ armModePrimeEnd D M := by positivity
  have hσ : 1 + 2 * armModeRankSuffix M ≤ (spanFactor M : ℚ) := by
    unfold spanFactor
    push_cast
    linarith only [rat_le_abs_num (armModeRankSuffix M)]
  simp only [lownerArmClass, LownerArmClass.lowerEnd, LownerArmClass.upperEnd,
    LownerArmClass.upper]
  refine ⟨hs.trans_le (max_foldl_ge_start _ _ _), max_foldl_ge_start _ _ _, ?_⟩
  apply max_foldl_le _ _ _ _ hB
  intro head hm
  obtain ⟨⟨s, i⟩, hi, rfl⟩ := List.mem_map.mp hm
  have hss : s ∈ D.shifts := by
    have hw : s ∈ (D.shifts.zipIdx).map Prod.fst :=
      List.mem_map.mpr ⟨(s, i), hi, rfl⟩
    simpa only [List.zipIdx_map_fst] using hw
  obtain ⟨t, ht, he⟩ := (mem_arm_shifts_iff D s).mp hss
  have hM' : armModeRankMove M s ≤ (moveFactor D M : ℚ) :=
    (rat_le_abs_num _).trans (by exact_mod_cast arm_move_num_le D M hss)
  obtain ⟨hP, _⟩ := lownerLambdaPoleIndex_bounds s u
  have hp : (0 : ℚ) < lownerLambdaPoleIndex s u := by exact_mod_cast hP
  have hp₁ : (1 : ℚ) ≤ lownerLambdaPoleIndex s u := by exact_mod_cast hP
  have hq : (0 : ℚ) < s.den := by exact_mod_cast s.den_pos
  have hH : (s.den : ℚ) * ((moveFactor D M : ℚ) + spanFactor M) ≤ armModePrimeEnd D M := by
    have hh := (le_max_right t.2.2.den _).trans (arm_coeff_height D M ht)
    rw [he] at hh
    have ht' : s.den * (moveFactor D M + spanFactor M) ≤ armModePrimeEnd D M :=
      (Nat.le_add_left _ _).trans hh
    exact_mod_cast ht'
  have hR :
      (1 + 2 * armModeRankSuffix M + armModeRankMove M s) * (s.den : ℚ) ≤
          (armModePrimeEnd D M : ℚ) * lownerLambdaPoleIndex s u := by
    calc
      _ ≤ ((spanFactor M : ℚ) + moveFactor D M) * (s.den : ℚ) :=
        mul_le_mul_of_nonneg_right (add_le_add hσ hM') hq.le
      _ ≤ (armModePrimeEnd D M : ℚ) := by simpa [mul_comm, add_comm] using hH
      _ ≤ _ := le_mul_of_one_le_right hB hp₁
  change (1 + 2 * armModeRankSuffix M + armModeRankMove M s) /
      ((lownerLambdaPoleIndex s u : ℚ) / s.den) ≤ armModePrimeEnd D M
  rw [div_div_eq_mul_div]
  exact (div_le_iff₀ hp).mpr hR

theorem armModeClass_lowerEnd_le (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hM : M.Covers D.shifts) :
    (lownerArmClass D M u).lowerEnd ≤ (armModePrimeEnd D M : ℚ) := by
  have hSpan : (spanFactor M : ℚ) ≤ armModePrimeEnd D M := by
    exact_mod_cast arm_span_le_end D M
  have hσ : armModeRankSuffix M ≤ (spanFactor M : ℚ) := by
    unfold spanFactor
    push_cast
    linarith only [rat_le_abs_num (armModeRankSuffix M),
      Nat.cast_nonneg (α := ℚ) (armModeRankSuffix M).num.natAbs]
  simp only [lownerArmClass, LownerArmClass.lowerEnd]
  apply max_foldl_le _ _ _ _ (hσ.trans hSpan)
  intro h hh
  obtain ⟨⟨s, i⟩, hi, rfl⟩ := List.mem_map.mp hh
  have hss : s ∈ D.shifts := by
    have hw : s ∈ (D.shifts.zipIdx).map Prod.fst :=
      List.mem_map.mpr ⟨(s, i), hi, rfl⟩
    simpa only [List.zipIdx_map_fst] using hw
  obtain ⟨t, ht, he⟩ := (mem_arm_shifts_iff D s).mp hss
  have hR : armModeRankMove M s ≤ (moveFactor D M : ℚ) :=
    (rat_le_abs_num _).trans (by exact_mod_cast arm_move_num_le D M hss)
  have hH := (le_max_right t.2.2.den _).trans (arm_coeff_height D M ht)
  rw [he] at hH
  change ((s.den : ℚ) * armModeRankMove M s) ≤ _
  calc
    _ ≤ (s.den : ℚ) * ((moveFactor D M : ℚ) + spanFactor M) :=
      mul_le_mul_of_nonneg_left (hR.trans (le_add_of_nonneg_right (by positivity))) (by positivity)
    _ ≤ _ := by
      exact_mod_cast (Nat.le_add_left _ _).trans hH

#print axioms armModeHeight_bounds
#print axioms armModeClass_domain
#print axioms armModeClass_lowerEnd_le

end CatalanCore.Uniform.Content.Generic.UR
