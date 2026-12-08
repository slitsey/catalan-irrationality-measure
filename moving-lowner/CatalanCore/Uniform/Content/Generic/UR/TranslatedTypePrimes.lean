module

public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeCompile
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeC04
public import CatalanCore.Uniform.Content.Machine.C04Contract

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL Filter
open scoped Topology

/-- A single physical denominator height for all modes of the descriptor. -/
def translatedPrimeEnd (D : TranslatedArmDesign) : ℕ :=
  (D.modes.map (armModePrimeEnd D)).foldr max 1

private theorem foldMax_ge {a : ℕ} (xs : List ℕ) (b : ℕ) (ha : a ∈ xs) :
    a ≤ xs.foldr max b := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact (ih ha).trans (le_max_right _ _)

theorem translatedPrimeEnd_pos (D : TranslatedArmDesign) : 0 < translatedPrimeEnd D := by
  have h (xs : List ℕ) : 1 ≤ xs.foldr max 1 := by
    induction xs with
    | nil => exact le_rfl
    | cons a xs ih => exact ih.trans (le_max_right _ _)
  exact h _

theorem translatedPrimeEnd_mode (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) : armModePrimeEnd D M ≤ translatedPrimeEnd D :=
  foldMax_ge _ _ (List.mem_map.mpr ⟨M,hM,rfl⟩)

/-- The integer C04 witness common to every member, including every deletion list. -/
def translatedEntryPrice (D : TranslatedArmDesign) (n p : ℕ) : ℤ :=
  cauchyEntryPrice (armModeEntryOrder D) (translatedPrimeEnd D) n p
    (translatedPrimeEnd D * n)

theorem translatedEntryPrice_mode (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) (n p : ℕ) :
    translatedEntryPrice D n p ≤ armEntryPrice D M n p := by
  have h := translatedPrimeEnd_mode D M hM
  unfold translatedEntryPrice armEntryPrice cauchyEntryPrice
  apply neg_le_neg
  exact_mod_cast Nat.mul_le_mul
    (Nat.mul_le_mul_left (armModeEntryOrder D) (Nat.mul_le_mul_right n h))
    (Nat.log_mono_right (b := p) (Nat.mul_le_mul_right n h))

private theorem foldValuation_lower {α : Type*} (xs : List α)
    (v : α → WithTop ℤ) (w : WithTop ℤ) (h : ∀ a ∈ xs, w ≤ v a) :
    w ≤ xs.foldr (fun a b => min (v a) b) ⊤ := by
  induction xs with
  | nil => exact le_top
  | cons a xs ih =>
    exact le_min (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem translatedEntryPrice_below (D : TranslatedArmDesign) (n p : ℕ)
    [Fact p.Prime] (hn : 0 < n) :
    (translatedEntryPrice D n p : WithTop ℤ) ≤ translatedValuation D n p := by
  apply foldValuation_lower
  intro member hmember
  obtain ⟨M,hM,hm⟩ := List.mem_flatMap.mp hmember
  obtain ⟨del,hdel,he⟩ := List.mem_map.mp hm
  cases he
  obtain ⟨hsub,hlen⟩ := List.mem_filter.mp hdel
  have hLength : del.length ≤ D.depth := by simpa only [decide_eq_true_eq] using hlen
  have hValid : ∀ t ∈ del, t < n := fun t ht =>
    List.mem_range.mp ((List.mem_sublists.mp hsub).subset ht)
  exact (WithTop.coe_le_coe.mpr (translatedEntryPrice_mode D M hM n p)).trans
    (arm_native_entry_bound D M hM n p hn del hLength hValid)

/-- Each native mode is integral beyond its physical denominator window. -/
theorem translatedMode_exterior (D : TranslatedArmDesign) (_ : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) (n p : ℕ) (deleted : List ℕ)
    (hn : 0 < n) (hp : p.Prime) (hlen : deleted.length ≤ D.depth)
    (hvalid : ∀ t ∈ deleted, t < n) (hout : n * armModePrimeEnd D M < p) :
    0 ≤ armNativeValuation D M n deleted p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p (armModePrimeEnd D M * n) = 0 :=
    Nat.log_eq_zero_iff.mpr (Or.inl (by simpa only [Nat.mul_comm] using hout))
  simpa only [armEntryPrice,cauchyEntryPrice,hlog,mul_zero,Nat.cast_zero,
    neg_zero,WithTop.coe_zero] using
    arm_native_entry_bound D M hM n p hn deleted hlen hvalid

/-- T5 exterior, for the valuation of the complete finite member family. -/
theorem translatedExterior (D : TranslatedArmDesign) (hD : D.Covers) (k p : ℕ)
    (hp : p.Prime)
    (hout : (armScale D k : ℝ) * (translatedWindow D : ℝ) < p) :
    0 ≤ translatedValuation D (armScale D k) p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : 0 < armScale D k := Nat.mul_pos hD.1 (Nat.succ_pos k)
  have hlt : translatedPrimeEnd D * armScale D k < p := by
    have hreal : (translatedPrimeEnd D : ℝ) * (armScale D k : ℝ) < p := by
      simpa only [translatedWindow,translatedPrimeEnd,Rat.cast_natCast,mul_comm] using hout
    exact_mod_cast hreal
  have hlog : Nat.log p (translatedPrimeEnd D * armScale D k) = 0 :=
    Nat.log_eq_zero_iff.mpr (Or.inl hlt)
  simpa only [translatedEntryPrice,cauchyEntryPrice,hlog,mul_zero,Nat.cast_zero,
    neg_zero,WithTop.coe_zero] using translatedEntryPrice_below D (armScale D k) p hn

/-- T5 small and exceptional primes, with one explicit C04 witness for all members. -/
theorem translatedExceptional (D : TranslatedArmDesign) (_ : D.Covers) :
    GuardedFormulaExceptional (armScale D) (translatedWindow D)
      (armConductor D).primeFactors (translatedValuation D) := by
  let H := translatedPrimeEnd D
  let A := armModeEntryOrder D
  let C : ℝ := (A : ℝ) * H * (Real.log H / Real.log 2 + 1)
  let Cbad : ℝ := (A : ℝ) * H
  have hH : 0 < H := translatedPrimeEnd_pos D
  have hLog : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  refine ⟨H,C,Cbad,by dsimp [C]; positivity,by dsimp [Cbad]; positivity,?_⟩
  intro k p hp hn
  dsimp only
  intro _ _
  letI : Fact p.Prime := hp
  obtain ⟨_,hlog,hlinear⟩ := cauchyEntryPrice_bounds A H H (armScale D k) p
    (H * armScale D k) hH hn hp.out le_rfl
  refine ⟨translatedEntryPrice D (armScale D k) p,
    translatedEntryPrice_below D _ _ hn,hlog,fun hlarge => ?_⟩
  apply hlinear
  exact_mod_cast hlarge

end CatalanCore.Uniform.Content.Generic.UR
