module

public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSparsePrimes
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeIntegral
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeSelection
public import CatalanCore.Uniform.Content.Generic.UR.DensityTailSample
public import CatalanCore.Uniform.Content.Generic.UR.GuardedFormulaContent

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset HOL MeasureTheory Set
open scoped Topology

def armModeEntryOrder (D : TranslatedArmDesign) : ℕ :=
  ((D.collectedTerms.map fun t => t.2.1).foldr max 0) + 2

def armEntryPrice (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) : ℤ :=
  let H := armModePrimeEnd D M
  cauchyEntryPrice (armModeEntryOrder D) H n p (H * n)

/-- The finite, all-prime C04 debit of the native translated frame. -/
def ArmNativeEntryBound (D : TranslatedArmDesign) : Prop :=
  ∀ M ∈ D.modes, ∀ (n p : ℕ) [Fact p.Prime],
    0 < n → ∀ deleted : List ℕ, deleted.length ≤ D.depth →
      (∀ t ∈ deleted, t < n) → (armEntryPrice D M n p : WithTop ℤ) ≤
        armNativeValuation D M n deleted p

/-- Every emitted class term is supported in the physical prime window. -/
def ArmFormulaSupport (D : TranslatedArmDesign) : Prop :=
  ∀ M ∈ D.modes, ∀ u ∈ lownerArmUnits D.shifts, ∀ t ∈ armModeClassTerms D M u,
    0 ≤ t.lower ∧ t.upper ≤ (armModePrimeEnd D M : ℚ)

private theorem armPrimeEnd_pos (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    0 < armModePrimeEnd D M := by
  let span := 1 + 2 * (armModeRankSuffix M).num.natAbs
  have hspan : 0 < span := by dsimp [span]; omega
  exact hspan.trans_le (show span ≤ armModePrimeEnd D M from le_max_left _ _)

private theorem arm_scale_tendsto (D : TranslatedArmDesign) (hD : D.Covers) :
    Tendsto (armScale D) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  exact ⟨b, fun k hk => hk.trans ((Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hD.1))⟩

private theorem arm_scale_pos (D : TranslatedArmDesign) (hD : D.Covers) (k : ℕ) :
    0 < armScale D k := Nat.mul_pos hD.1 (Nat.succ_pos _)

private theorem arm_mode_density_bounded (D : TranslatedArmDesign) (M : TranslatedArmMode)
    [NeZero (armConductor D)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r x, |armModeDensity D M r x| ≤ C := by
  let f (r : ZMod (armConductor D)) : ℝ :=
    guardedAffineDensityBound .direct (armModeClassTerms D M r.val)
  have hf (r : ZMod (armConductor D)) : 0 ≤ f r :=
    Rat.cast_nonneg.mpr (guardedAffineDensityBound_nonneg _ _)
  refine ⟨∑ r, f r, sum_nonneg fun r _ => hf r, fun r x => ?_⟩
  exact (guardedAffineDensity_le_bound _ _ x).trans
    (Finset.single_le_sum (f := f) (fun s _ => hf s) (Finset.mem_univ r))

/-- The C04 datum is asymptotically zero at every fixed prime. -/
theorem armEntryPrice_rate_zero (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (p : ℕ) (hp : p.Prime) :
    Tendsto (fun n : ℕ => (armEntryPrice D M n p : ℝ) / (n : ℝ)^2) atTop (𝓝 0) := by
  apply fixedPrime_rate_zero hp
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (cauchyEntryPrice_bounds (armModeEntryOrder D) (armModePrimeEnd D M)
    (armModePrimeEnd D M) n p (armModePrimeEnd D M * n) (armPrimeEnd_pos D M)
    (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero) hp le_rfl).2.1

/-- One mode of the arm content theorem, using the native finite entry bound and the
bulk witness contract. The deletion schedule may depend on the common rank. -/
theorem arm_content_mode_of_entry (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hEntry : ArmNativeEntryBound D) (hSupport : ArmFormulaSupport D) (hBulk : ArmBulkBound D)
    (deleted : ℕ → List ℕ)
    (hDel : ∀ k, (deleted (armScale D k)).length ≤ D.depth)
    (hNode : ∀ k t, t ∈ deleted (armScale D k) → t < armScale D k) :
    ((guardedAffineValue .direct (translatedArmModeTerms D M) : ℝ) : EReal) ≤
      liminf (fun k : ℕ =>
        let n := armScale D k
        masterIntContent (armNativeValuation D M n (deleted n))
          (primeWindow (armModePrimeEnd D M : ℝ)⁻¹ n) 0 n) atTop := by
  classical
  let Q := armConductor D
  let H := armModePrimeEnd D M
  let X : ℝ := H
  let Φ := armModeDensity D M
  let V := fun n : ℕ => armNativeValuation D M n (deleted n)
  let special := armConductorPrimes D
  letI : NeZero Q := ⟨(armConductor_pos D).ne'⟩
  have hH : 0 < H := armPrimeEnd_pos D M
  have hX : 0 < X := Nat.cast_pos.mpr hH
  obtain ⟨C₀, hC₀, hΦ⟩ := arm_mode_density_bounded D M
  obtain ⟨offset, L, Berr, hL, hB, hArith⟩ := hBulk M hM
  let bad := armFormulaBad D M offset
  obtain ⟨K, _, hMass⟩ := armFormulaBad_log_mass D M offset
  have hb : GuardedFormulaBulkBound (armScale D) X Φ bad special V := by
    refine ⟨L, Berr, hL, hB, fun k p hp hk hsp hb hlarge hwindow => ?_⟩
    letI : Fact p.Prime := hp
    exact hArith k p hk hlarge hwindow hsp hb _ (hDel k) (hNode k)
  have he : GuardedFormulaExceptional (armScale D) X special V := by
    let A := armModeEntryOrder D
    let C : ℝ := (A : ℝ) * H * (Real.log H / Real.log 2 + 1)
    let Cbad : ℝ := (A : ℝ) * H
    have hLog : 0 ≤ Real.log (H : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hH.ne')
    refine ⟨X, C, Cbad, by dsimp [C]; positivity, by dsimp [Cbad]; positivity,
      fun k p hp hk _ _ => ?_⟩
    letI : Fact p.Prime := hp
    let n := armScale D k
    have hv := hEntry M hM n p hk (deleted n) (hDel k) (hNode k)
    obtain ⟨_, hlog, hlinear⟩ := cauchyEntryPrice_bounds A H H n p (H * n) hH hk hp.out le_rfl
    refine ⟨armEntryPrice D M n p, hv, hlog, fun hlarge => ?_⟩
    change (H : ℝ) * (n : ℝ) < (p : ℝ)^2 at hlarge
    exact hlinear (by exact_mod_cast hlarge)
  have hSpecial (p : ℕ) (hp : p ∈ special) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hc (p : ℕ) (hp : p.Prime) (hd : p ∣ Q) : p ∈ special :=
    hp.mem_primeFactors hd (armConductor_pos D).ne'
  have hbelow (k p : ℕ) (hp : p ∈ special) (_ : (p : ℝ) ≤ (armScale D k : ℝ) * X) :
      ((armEntryPrice D M (armScale D k) p : ℝ) : EReal) ≤
        valE (intValQ (V (armScale D k) p)) := by
    letI : Fact p.Prime := ⟨hSpecial p hp⟩
    have hv := hEntry M hM (armScale D k) p (arm_scale_pos D hD k) _ (hDel k) (hNode k)
    simpa only [Function.comp_apply, valE_int, V] using valE_int_monotone hv
  apply guarded_formula_content Q (armScale D) (arm_scale_tendsto D hD) hX Φ
    (fun r _ => guardedAffineDensity_cellData .direct (armModeClassTerms D M r.val))
    hC₀ (fun r x _ _ => hΦ r x) bad hMass special hSpecial hc
    (fun n p => (armEntryPrice D M n p : ℝ)) (fun _ => 0)
    (fun p hp => armEntryPrice_rate_zero D M p (hSpecial p hp)) V hbelow hb he
  simpa only [zero_mul, Finset.sum_const_zero, add_zero, Q, X, Φ, Rat.cast_natCast] using
    arm_mode_integral D M (H : ℚ) (hSupport M hM)

/-- The public signed arm value bounds content along any schedule of the declared modes.
The two finite checks, native entry debit and geometric support, are supplied separately. -/
theorem arm_content_of_entry (D : TranslatedArmDesign) (hD : D.Covers)
    (hEntry : ArmNativeEntryBound D) (hSupport : ArmFormulaSupport D) (hBulk : ArmBulkBound D)
    {e : ClosedExpr} (he : armLambdaFormula D = some e)
    (mode : ℕ → TranslatedArmMode) (hMode : ∀ k, mode k ∈ D.modes)
    (deleted : ℕ → List ℕ)
    (hDel : ∀ k, (deleted (armScale D k)).length ≤ D.depth)
    (hNode : ∀ k t, t ∈ deleted (armScale D k) → t < armScale D k) :
    (e.eval : EReal) ≤ liminf (fun k : ℕ =>
      let n := armScale D k
      let M := mode k
      masterIntContent (armNativeValuation D M n (deleted n))
        (primeWindow (armModePrimeEnd D M : ℝ)⁻¹ n) 0 n) atTop := by
  classical
  let F (M : TranslatedArmMode) (k : ℕ) : EReal :=
    let n := armScale D k
    masterIntContent (armNativeValuation D M n (deleted n))
      (primeWindow (armModePrimeEnd D M : ℝ)⁻¹ n) 0 n
  change (e.eval : EReal) ≤ liminf (fun k => F (mode k) k) atTop
  rw [le_liminf_iff]
  intro b hb
  have hAll : ∀ᶠ k in atTop, ∀ M ∈ D.modes.toFinset, b < F M k := by
    rw [eventually_all_finset]
    intro M hm
    have hM := List.mem_toFinset.mp hm
    have hModeBound := arm_content_mode_of_entry D hD M hM hEntry hSupport hBulk deleted hDel hNode
    have hLeast : (e.eval : EReal) ≤
        ((guardedAffineValue .direct (translatedArmModeTerms D M) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (armLambdaFormula_le_mode D hD M hM he)
    exact eventually_lt_of_lt_liminf (hb.trans_le (hLeast.trans hModeBound))
  filter_upwards [hAll] with k hk
  exact hk (mode k) (List.mem_toFinset.mpr (hMode k))

#print axioms arm_content_mode_of_entry
#print axioms arm_content_of_entry

end CatalanCore.Uniform.Content.Generic.UR
