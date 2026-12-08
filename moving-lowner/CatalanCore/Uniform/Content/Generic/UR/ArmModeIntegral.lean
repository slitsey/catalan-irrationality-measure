module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationBadPrimes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Set HOL MeasureTheory

private theorem arm_lcm_fold_pos (shifts : List ℚ) (q : ℕ) (hq : 0 < q) :
    0 < shifts.foldl (fun q s => q.lcm s.den) q := by
  induction shifts generalizing q with
  | nil => exact hq
  | cons s shifts ih =>
    exact ih _ (Nat.lcm_pos hq s.den_pos)

theorem armConductor_pos (D : TranslatedArmDesign) : 0 < armConductor D :=
  arm_lcm_fold_pos D.shifts 2 (by decide)

private theorem arm_units_as_set (D : TranslatedArmDesign) :
    (lownerArmUnits D.shifts).toFinset =
      (range (armConductor D)).filter fun u => (armConductor D).Coprime u := by
  ext u
  simp [lownerArmUnits, armConductor, Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]

private theorem arm_units_nodup (D : TranslatedArmDesign) :
    (lownerArmUnits D.shifts).Nodup := by
  unfold lownerArmUnits
  exact List.nodup_range.filter _

theorem arm_units_length (D : TranslatedArmDesign) :
    (lownerArmUnits D.shifts).length = (armConductor D).totient := by
  rw [← List.toFinset_card_of_nodup (arm_units_nodup D), arm_units_as_set,
    Nat.totient_eq_card_coprime]

private theorem arm_sum_units (D : TranslatedArmDesign) [NeZero (armConductor D)]
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ u ∈ unitClasses (armConductor D), f u.val = ((lownerArmUnits D.shifts).map f).sum := by
  rw [← List.sum_toFinset _ (arm_units_nodup D), arm_units_as_set]
  refine Finset.sum_nbij' (fun u => u.val) (fun u => (u : ZMod (armConductor D))) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_unitClasses] at hu
    rw [mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt u, ?_⟩
    have hv : IsUnit ((u.val : ℕ) : ZMod (armConductor D)) := by
      rwa [ZMod.natCast_zmod_val]
    exact ((ZMod.isUnit_iff_coprime u.val _).mp hv).symm
  · intro u hu
    rw [mem_filter, Finset.mem_range] at hu
    rw [mem_unitClasses]
    exact (ZMod.isUnit_iff_coprime u _).mpr hu.2.symm
  · intro u _
    exact ZMod.natCast_zmod_val u
  · intro u hu
    rw [mem_filter, Finset.mem_range] at hu
    exact ZMod.val_cast_of_lt hu.1
  · intro u _
    rfl

private theorem arm_interval_value_div (t : GuardedAffineInterval) (d : ℚ) :
    ({ t with intercept := t.intercept / d, slope := t.slope / d } :
      GuardedAffineInterval).value .direct = t.value .direct / d := by
  unfold GuardedAffineInterval.value rootSumInterval
  split
  · simp only [GuardedCoordinate.primitive]
    ring
  · simp

private theorem arm_class_value_div (ts : List GuardedAffineInterval) (d : ℚ) :
    guardedAffineValue .direct (ts.map fun t =>
      { t with intercept := t.intercept / d, slope := t.slope / d }) =
      guardedAffineValue .direct ts / d := by
  induction ts with
  | nil => simp [guardedAffineValue]
  | cons t ts ih =>
    simp only [guardedAffineValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [arm_interval_value_div, ih, add_div]

private theorem arm_average_value (units : List ℕ) (f : ℕ → List GuardedAffineInterval)
    (d : ℚ) :
    guardedAffineValue .direct (units.flatMap fun u => (f u).map fun t =>
      { t with intercept := t.intercept / d, slope := t.slope / d }) =
      (units.map fun u => guardedAffineValue .direct (f u)).sum / d := by
  induction units with
  | nil => simp [guardedAffineValue]
  | cons u units ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    have hAppend (as bs : List GuardedAffineInterval) :
        guardedAffineValue .direct (as ++ bs) =
          guardedAffineValue .direct as + guardedAffineValue .direct bs := by
      simp [guardedAffineValue]
    rw [hAppend, arm_class_value_div, ih, add_div]

theorem arm_mode_value (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    guardedAffineValue .direct (translatedArmModeTerms D M) =
      ((lownerArmUnits D.shifts).map fun u =>
        guardedAffineValue .direct (armModeClassTerms D M u)).sum / (armConductor D).totient := by
  have hTerms : translatedArmModeTerms D M =
      lownerArmUnitAverage (lownerArmUnits D.shifts) (armModeClassTerms D M) := by
    unfold translatedArmModeTerms
    by_cases hs : D.collectedTerms.all (fun t => t.2.1 == 1) = true
    · simp only [hs, if_true, translatedArmSimpleModeTerms]
      congr 1
      funext u
      simp [armModeClassTerms, hs]
    · simp only [if_neg hs, translatedArmHigherModeTerms]
      congr 1
      funext u
      simp [armModeClassTerms, hs]
  rw [hTerms, lownerArmUnitAverage, arm_average_value, arm_units_length]

private theorem arm_integral_class (ts : List GuardedAffineInterval) (X : ℚ)
    (hEnds : ∀ t ∈ ts, 0 ≤ t.lower ∧ t.upper ≤ X) :
    (∫ x in Ioo 0 (X : ℝ), guardedAffineDensity .direct ts x) =
      (guardedAffineValue .direct ts : ℝ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (guardedAffine_integrable_eval .direct ts (by simp)).2
  · intro x hx
    unfold guardedAffineDensity
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    have hlo : (0 : ℝ) ≤ a.lower := by exact_mod_cast (hEnds a ha).1
    have hhi : (a.upper : ℝ) ≤ X := by exact_mod_cast (hEnds a ha).2
    by_cases hl : a.lower < a.upper
    · simp only [GuardedAffineInterval.density, GuardedCoordinate.physicalWindow, if_pos hl]
      apply Set.indicator_of_notMem
      intro h
      change (a.lower : ℝ) < x ∧ x < (a.upper : ℝ) at h
      exact hx ⟨hlo.trans_lt h.1, h.2.trans_le hhi⟩
    · simp [GuardedAffineInterval.density, hl]

/-- The exact signed mode value is the average of the physical class integrals. -/
theorem arm_mode_integral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    [NeZero (armConductor D)] (X : ℚ)
    (hEnds : ∀ u ∈ lownerArmUnits D.shifts, ∀ t ∈ armModeClassTerms D M u,
      0 ≤ t.lower ∧ t.upper ≤ X) :
    ((armConductor D).totient : ℝ)⁻¹ *
      (∑ u ∈ unitClasses (armConductor D), ∫ x in Ioo 0 (X : ℝ), armModeDensity D M u x) =
        (guardedAffineValue .direct (translatedArmModeTerms D M) : ℝ) := by
  have hu (u : ZMod (armConductor D)) (h : u ∈ unitClasses (armConductor D)) :
      u.val ∈ lownerArmUnits D.shifts := by
    have : IsUnit ((u.val : ℕ) : ZMod (armConductor D)) := by
      rw [ZMod.natCast_zmod_val]
      exact (mem_unitClasses _ _).mp h
    rw [← List.mem_toFinset, arm_units_as_set, mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ((ZMod.isUnit_iff_coprime _ _).mp this).symm⟩
  rw [arm_mode_value]
  simp only [Rat.cast_div, Rat.cast_natCast]
  have hSum :
      (∑ u ∈ unitClasses (armConductor D), ∫ x in Ioo 0 (X : ℝ), armModeDensity D M u x) =
        ∑ u ∈ unitClasses (armConductor D),
          (guardedAffineValue .direct (armModeClassTerms D M u.val) : ℝ) := by
    apply Finset.sum_congr rfl
    intro u hm
    exact arm_integral_class _ _ (hEnds u.val (hu u hm))
  rw [hSum, arm_sum_units D
    (fun u => (guardedAffineValue .direct (armModeClassTerms D M u) : ℝ))]
  rw [div_eq_mul_inv, mul_comm ((armConductor D).totient : ℝ)⁻¹]
  congr 1
  simpa [List.map_map, Function.comp_def] using
    (map_list_sum (Rat.castHom ℝ) ((lownerArmUnits D.shifts).map fun u =>
      guardedAffineValue .direct (armModeClassTerms D M u))).symm

#print axioms arm_mode_integral

end CatalanCore.Uniform.Content.Generic.UR
