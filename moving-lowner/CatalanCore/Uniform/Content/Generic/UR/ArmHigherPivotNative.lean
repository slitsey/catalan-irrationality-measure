module

import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherVirtualPrefix
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherTypeMass
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientCross
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedGauss
public import CatalanCore.Uniform.Content.Generic.UR.RowL4Gauss
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedValuation
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import CatalanCore.Uniform.Content.Generic.UR.ArmResidueError
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherGExprC15Assignment
import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPolar

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL
open scoped BigOperators

/-- Uniform bound on the number of periods on the pivot admission range.
It uses only integer numerators and denominators of the design's rational rays. -/
def armHigherPivotPeriodBound (M : TranslatedArmMode) : ℕ :=
  100 + 9 * (armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M).num.natAbs *
    (armModeRankSuffix M).den

/-- Computable rank-independent debit for rounding, the typed mass errors
and the finitely many discarded residue strips. -/
def armHigherPivotDebit (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  100 * (armHigherOrder D + 1) * armHigherPivotPeriodBound M *
    (armHigherResidualCountError D M + D.depth + 55)
/-- Membership in the formula list supplies exactly its outer support guards. -/
theorem armHigherPivots_guard (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) {Q : ArmHigherPivotShape} (hQ : Q ∈ armHigherPivots D M u x) :
    armHigherStructuredSupport D ∧ armHigherModeGuard D M ∧
      0 < x ∧ x ≤ armHigherSupportEnd D M u := by
  unfold armHigherPivots at hQ
  split at hQ
  · assumption
  · simp only [List.not_mem_nil] at hQ

/-- Every occurring Q lies above the fixed positive folded cutoff. -/
theorem armHigherPivots_lower (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) {Q : ArmHigherPivotShape} (hQ : Q ∈ armHigherPivots D M u x) :
    armModeRankSuffix M / 9 < x := by
  have hM := (armHigherPivots_guard D M u x hQ).2.1
  have hs := armModeRankSuffix_pos M hM
  unfold armHigherPivots at hQ
  split at hQ
  · dsimp only at hQ
    by_cases hregular : max (armHigherCountedLow D M)
        (max (2 * armModeRankSuffix M) (1 / 12)) < x
    · have hbound : 2 * armModeRankSuffix M ≤ max (armHigherCountedLow D M)
          (max (2 * armModeRankSuffix M) (1 / 12)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith only [hs, hbound, hregular]
    · simp only [if_neg hregular, List.nil_append] at hQ
      split at hQ
      · rename_i hfold
        exact hfold.2.2.2.1
      · simp only [List.not_mem_nil] at hQ
  · simp only [List.not_mem_nil] at hQ

private theorem armHigherRat_le_abs_num (q : ℚ) : q ≤ (q.num.natAbs : ℚ) := by
  by_cases hq : 0 ≤ q
  · have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
    have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
      simpa only [Int.cast_natCast] using
        (Int.cast_mono (R := ℚ) (show q.num ≤ (q.num.natAbs : ℤ) from Int.le_natAbs))
    have hrep : (q.num : ℚ) = q * (q.den : ℚ) :=
      (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q)
    nlinarith only [hq, hd, hnum, hrep]
  · exact (le_of_not_ge hq).trans (Nat.cast_nonneg _)

/-- The admission cutoff bounds the physical period count by the named
computable constant, independently of n and p. -/
theorem armHigherPhysicalPeriods_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) {x : ℚ} (hx : armModeRankSuffix M / 9 < x) :
    ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 20 ≤
      armHigherPivotPeriodBound M := by
  let s := armModeRankSuffix M
  let extent := armModeRankMove M 1 + 1 + 2 * s
  have hs : 0 < s := armModeRankSuffix_pos M hM
  have hxpos : 0 < x := by linarith only [hs, hx]
  have hg := armModeRankMove_nonneg M hM 1
  have hextent : 0 ≤ extent := by dsimp only [extent]; linarith only [hg, hs]
  have hrep : (s.num : ℚ) = s * (s.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast s.den_ne_zero : (s.den : ℚ) ≠ 0)).mp (Rat.num_div_den s)
  have hnumpos : 0 < s.num := by
    exact_mod_cast (show (0 : ℚ) < s.num from by rw [hrep]; exact mul_pos hs (Nat.cast_pos.mpr s.den_pos))
  have hnumone : (1 : ℚ) ≤ s.num := by exact_mod_cast (show 1 ≤ s.num by omega)
  have hsx : s < 9 * x := by linarith only [hx]
  have hscale : (1 : ℚ) ≤ 9 * x * s.den := by
    have hm := mul_lt_mul_of_pos_right hsx (Nat.cast_pos.mpr s.den_pos : (0 : ℚ) < s.den)
    linarith only [hm, hrep, hnumone]
  have hm := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg extent.num.natAbs :
    (0 : ℚ) ≤ extent.num.natAbs)
  have htarget : extent ≤ ((9 * extent.num.natAbs * s.den : ℕ) : ℚ) * x := by
    have he := armHigherRat_le_abs_num extent
    push_cast
    nlinarith only [hm, he]
  have hratio := (div_le_iff₀ hxpos).mpr htarget
  have hfloor := Nat.floor_le (div_nonneg hextent hxpos.le)
  have hperiod : ⌊extent / x⌋₊ ≤ 9 * extent.num.natAbs * s.den := by
    exact_mod_cast hfloor.trans hratio
  change ⌊extent / x⌋₊ + 20 ≤ 100 + 9 * extent.num.natAbs * s.den
  omega
/-- Every formula pivot uses at most the named number of periods, including
its alternating or folded extension. -/
theorem armHigherPivotPeriods_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) {Q : ArmHigherPivotShape} (hQ : Q ∈ armHigherPivots D M u x) :
    Q.principalPeriods + Q.alternatingPeriods ≤ armHigherPivotPeriodBound M := by
  have hguard := armHigherPivots_guard D M u x hQ
  have hM := hguard.2.1
  have hxpos := hguard.2.2.1
  have hlower := armHigherPivots_lower D M u x hQ
  have hs := armModeRankSuffix_pos M hM
  have hphysical := armHigherPhysicalPeriods_le D M hM hlower
  let principal := ⌊(armModeRankMove M 1 + 1) / x⌋₊ + 1
  let stop := ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1
  have hmain : principal ≤ stop := by
    apply Nat.add_le_add_right
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hxpos.le
    linarith only [hs]
  have hfoldCount : ⌊(2 * armModeRankSuffix M) / x⌋₊ ≤ 18 := by
    have hf := Nat.floor_le (div_nonneg (by linarith only [hs]) hxpos.le :
      (0 : ℚ) ≤ (2 * armModeRankSuffix M) / x)
    have hratio : (2 * armModeRankSuffix M) / x ≤ (18 : ℚ) :=
      (div_le_iff₀ hxpos).mpr (by linarith only [hlower])
    exact_mod_cast hf.trans hratio
  have hfoldTail := Nat.div_mul_le_self ⌊(2 * armModeRankSuffix M) / x⌋₊ 2
  have htail := Nat.div_mul_le_self (stop - principal + 1) 2
  have hphysical' : stop + 19 ≤ armHigherPivotPeriodBound M := by
    dsimp only [stop]
    omega
  unfold armHigherPivots at hQ
  split at hQ
  · dsimp only at hQ
    rcases List.mem_append.mp hQ with hregular | hfolded
    · split at hregular
      · rcases List.mem_append.mp hregular with hprincipal | hextra
        · simp only [List.mem_singleton] at hprincipal
          subst Q
          change principal + 0 ≤ armHigherPivotPeriodBound M
          omega
        · split at hextra
          · rcases List.mem_append.mp hextra with hdegree | halt
            · simp only [List.mem_singleton] at hdegree
              subst Q
              change 2 + 0 ≤ armHigherPivotPeriodBound M
              omega
            · split at halt
              · simp only [List.mem_singleton] at halt
                subst Q
                change principal + 2 * ((stop - principal + 1) / 2) ≤ armHigherPivotPeriodBound M
                omega
              · simp only [List.not_mem_nil] at halt
          · simp only [List.not_mem_nil] at hextra
      · simp only [List.not_mem_nil] at hregular
    · split at hfolded
      · simp only [List.mem_singleton] at hfolded
        subst Q
        change principal + 2 * (⌊(2 * armModeRankSuffix M) / x⌋₊ / 2) ≤ armHigherPivotPeriodBound M
        omega
      · simp only [List.not_mem_nil] at hfolded
  · contradiction

/-- The finite crossing-root formula retains every genuine crossing in its
positive closed band. The integer index is bounded using the endpoint values. -/
theorem armHigherCutCrossings_complete {lo hi x : ℚ} (hlo : 0 < lo)
    (hlox : lo ≤ x) (hxhi : x ≤ hi) (a b : ℚ × ℚ) (hneq : a.1 - b.1 ≠ 0)
    (k : ℤ) (hcross : (a.1 - b.1) / x + (a.2 - b.2) = (k : ℚ)) :
    x ∈ armHigherCutCrossings lo hi a b := by
  let c := a.1 - b.1
  let d := a.2 - b.2
  let first := ⌈min (c / lo + d) (c / hi + d)⌉
  let last := ⌊max (c / lo + d) (c / hi + d)⌋
  have hx : 0 < x := hlo.trans_le hlox
  have hhi : 0 < hi := hx.trans_le hxhi
  have hvalue : c / x + d = (k : ℚ) := hcross
  have hmin : min (c / lo + d) (c / hi + d) ≤ (k : ℚ) := by
    by_cases hc : 0 ≤ c
    · apply (min_le_right _ _).trans
      rw [← hvalue]
      exact add_le_add ((div_le_div_iff₀ hhi hx).mpr (by nlinarith only [hc, hxhi])) le_rfl
    · apply (min_le_left _ _).trans
      rw [← hvalue]
      exact add_le_add ((div_le_div_iff₀ hlo hx).mpr (by nlinarith only [hc, hlox])) le_rfl
  have hmax : (k : ℚ) ≤ max (c / lo + d) (c / hi + d) := by
    by_cases hc : 0 ≤ c
    · apply le_trans _ (le_max_left _ _)
      rw [← hvalue]
      exact add_le_add ((div_le_div_iff₀ hx hlo).mpr (by nlinarith only [hc, hlox])) le_rfl
    · apply le_trans _ (le_max_right _ _)
      rw [← hvalue]
      exact add_le_add ((div_le_div_iff₀ hx hhi).mpr (by nlinarith only [hc, hxhi])) le_rfl
  have hfirst : first ≤ k := Int.ceil_le.mpr hmin
  have hlast : k ≤ last := Int.le_floor.mpr hmax
  let i := (k - first).toNat
  have hiRange : i < (last - first + 1).toNat := by dsimp only [i]; omega
  have hki : first + (i : ℤ) = k := by dsimp only [i]; omega
  have hcmul : c = ((k : ℚ) - d) * x :=
    (div_eq_iff hx.ne').mp (by linarith only [hvalue])
  have hk : (k : ℚ) ≠ d := by
    intro heq
    apply hneq
    change c = 0
    rw [heq, sub_self, zero_mul] at hcmul
    exact hcmul
  have hroot : c / ((k : ℚ) - d) = x :=
    (div_eq_iff (sub_ne_zero.mpr hk)).mpr (by simpa only [mul_comm] using hcmul)
  unfold armHigherCutCrossings
  rw [if_neg hneq]
  apply List.mem_filterMap.mpr
  refine ⟨(i : ℤ), ?_, ?_⟩
  · simp only [bind_pure_comp]
    change (i : ℤ) ∈ (List.range (last - first + 1).toNat).map (Nat.cast : ℕ → ℤ)
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hiRange, rfl⟩
  ·
    change (if ((first + (i : ℤ) : ℤ) : ℚ) = d then none else
      let root := c / (((first + (i : ℤ) : ℤ) : ℚ) - d)
      if lo ≤ root ∧ root ≤ hi then some root else none) = some x
    rw [hki, if_neg hk, hroot, if_pos ⟨hlox, hxhi⟩]

/-- The leading prefix is independent of the scale, class and residue
inside a period: every highest-order term is on the shared unit coset. -/
theorem armHigherLeadingPrefix_const (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (u v : ℕ) {x y r s : ℚ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hrx : r < x) (hs : 0 < s) (hsy : s < y)
    (period : ℕ) (derivative : Bool) :
    armHigherPrefixDigit D M u x r period false derivative =
      armHigherPrefixDigit D M v y s period false derivative := by
  have hcountX : ⌊((period : ℚ) * x + r) / x⌋ = (period : ℤ) := by
    simpa only [zero_mul, zero_add, one_mul, add_zero] using
      (armHigherPrefixCount_between (lo := 0) (hi := x) (residue := r) (shift := 0)
        (count := 0) hx period hr hrx (by simp) (by simp))
  have hcountY : ⌊((period : ℚ) * y + s) / y⌋ = (period : ℤ) := by
    simpa only [zero_mul, zero_add, one_mul, add_zero] using
      (armHigherPrefixCount_between (lo := 0) (hi := y) (residue := s) (shift := 0)
        (count := 0) hy period hs hsy (by simp) (by simp))
  unfold armHigherPrefixDigit
  dsimp only
  congr 1
  apply List.map_congr_left
  intro t ht
  have htmem := (List.mem_filter.mp ht).1
  have horder : t.2.1 = armHigherOrder D := by simpa using (List.mem_filter.mp ht).2
  have hunit : t.1 = 1 := by
    rcases hSupport.2.2 t htmem with hunit | ⟨hH, _, hfirst⟩
    · exact hunit
    · omega
  simp only [hunit, armHigherUnitPhase, sub_add_cancel, add_sub_cancel_right]
  rw [hcountX, hcountY]

/-- Leading polynomial entries at every actual residue interval equal
those at one universal unit-period reference interval. -/
theorem armHigherLeadingEntry_const (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (u : ℕ) {x : ℚ} (hx : 0 < x)
    (Q : ArmHigherPivotShape) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) (i j : ℕ) :
    armHigherPivotEntry D M u x Q I false i j =
      armHigherPivotEntry D M 0 1 Q ⟨0, 1⟩ false i j := by
  obtain ⟨hlo, hwidth, hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hmidlo : 0 < armHigherCellMid I := by
    unfold armHigherCellMid
    linarith only [hlo, hwidth]
  have hmidhi : armHigherCellMid I < x := by
    unfold armHigherCellMid
    linarith only [hwidth, hhi]
  have hprefix (period : ℕ) (derivative : Bool) :
      armHigherPrefixDigit D M u x (armHigherCellMid I) period false derivative =
        armHigherPrefixDigit D M 0 1 (armHigherCellMid ⟨0, 1⟩) period false derivative :=
    armHigherLeadingPrefix_const D M hSupport u 0 hx (by norm_num) hmidlo hmidhi
      (by norm_num [armHigherCellMid]) (by norm_num [armHigherCellMid]) period derivative
  unfold armHigherPivotEntry
  dsimp only
  simp only [hprefix]

/-- The admitted leading pivot determinant has no residue-chamber dependence.
Only its finite period counts, probe choice and orientation remain. -/
theorem armHigherLeadingDet_const (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (u : ℕ) {x : ℚ} (hx : 0 < x)
    (Q : ArmHigherPivotShape) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) (parity : Bool) :
    armHigherPivotDet D M u x Q I parity =
      armHigherPivotDet D M 0 1 Q ⟨0, 1⟩ parity := by
  unfold armHigherPivotDet armHigherLocalPivot
  dsimp only
  congr 1
  funext i j
  exact armHigherLeadingEntry_const D M hSupport u hx Q hI _ _

#print axioms armHigherLeadingPrefix_const
#print axioms armHigherLeadingEntry_const
#print axioms armHigherLeadingDet_const
private theorem armHigherPivots_probeDegree (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) {Q : ArmHigherPivotShape} (hQ : Q ∈ armHigherPivots D M u x) :
    Q.probeDegree ≤ 1 := by
  exact (armHigherPivots_shape D M u x hQ).1

/-- Bounded period counts give a uniform finite height for all leading
pivot coefficients. Leading invariance removes the scale and residue variables. -/
private theorem armHigherLeadingCoeff_bounded (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hSupport : armHigherStructuredSupport D) :
    ∃ C : ℕ, ∀ (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape),
      0 < x → Q.principalPeriods + Q.alternatingPeriods ≤ armHigherPivotPeriodBound M →
      Q.probeDegree ≤ 1 → ∀ I : ArmHigherResidueCell,
      I ∈ armHigherResidueCells D M u x → ∀ (parity : Bool) (i : ℕ),
      (armHigherPivotDet D M u x Q I parity).coeff i ≠ 0 →
      ((armHigherPivotDet D M u x Q I parity).coeff i).num.natAbs < C ∧
        ((armHigherPivotDet D M u x Q I parity).coeff i).den < C := by
  classical
  let P := armHigherPivotPeriodBound M
  let Choices := Fin (P + 1) × Fin (P + 1) × Fin 2 × Bool
  let poly (z : Choices) : Polynomial ℚ :=
    armHigherPivotDet D M 0 1
      ⟨.principal, z.1.val, z.2.1.val, z.2.2.1.val⟩ ⟨0, 1⟩ z.2.2.2
  let rationals : Finset ℚ := Finset.univ.biUnion fun z : Choices =>
    (poly z).support.image (poly z).coeff
  refine ⟨rationals.sup (fun q => q.num.natAbs + q.den) + 1, ?_⟩
  intro u x Q hx hSpan hProbe I hI parity i hi
  have hspan : Q.principalPeriods + Q.alternatingPeriods ≤ P := hSpan
  let z : Choices := ⟨⟨Q.principalPeriods, by omega⟩,
    ⟨Q.alternatingPeriods, by omega⟩, ⟨Q.probeDegree, by omega⟩, parity⟩
  have hpoly : poly z = armHigherPivotDet D M 0 1 Q ⟨0, 1⟩ parity := by rfl
  have hdet : armHigherPivotDet D M u x Q I parity = poly z :=
    (armHigherLeadingDet_const D M hSupport u hx Q hI parity).trans hpoly.symm
  let q := (armHigherPivotDet D M u x Q I parity).coeff i
  have hmem : q ∈ rationals := by
    apply Finset.mem_biUnion.mpr
    refine ⟨z, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, ?_, ?_⟩⟩
    · rw [← hdet]
      exact Polynomial.mem_support_iff.mpr hi
    · exact congrArg (fun f : Polynomial ℚ => f.coeff i) hdet.symm
  have hBound : q.num.natAbs + q.den ≤ rationals.sup (fun q => q.num.natAbs + q.den) :=
    Finset.le_sup (f := fun q : ℚ => q.num.natAbs + q.den) hmem
  change q.num.natAbs < _ ∧ q.den < _
  constructor <;> omega
/-- A retained residual label receives its formula variable. A label in a
rounding strip receives the full integral-entry debit. -/
def armHigherResidualDebit {d n : ℕ} (h : ℕ) (debits : List ℕ)
    (types : Fin d → Option (Fin n)) (i : Fin d) : ℕ :=
  ((types i).map fun j => debits.getD j.val 0).getD h

/-- Feasibility of the formula variables certifies every assignment of
physical residual labels. The strip labels use integrality alone. -/
theorem armHigherPivotFeasible_det {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (ur uc : List ℕ) (hFeasible : armHigherFeasible D M u x Q ur uc)
    {d : ℕ} (A : Matrix (Fin d) (Fin d) K)
    (rowType : Fin d → Option (Fin (armHigherPivotTypes D M u x Q).1.length))
    (colType : Fin d → Option (Fin (armHigherPivotTypes D M u x Q).2.length))
    (hIntegral : ∀ i j, 0 ≤ v (A i j))
    (hEdge : ∀ (i j : Fin d) a b, rowType i = some a → colType j = some b →
      (((armHigherOrder D + 1 : ℕ) : ℤ) -
        (armHigherPivotWeight D M u x Q ((armHigherPivotTypes D M u x Q).1.get a)
          ((armHigherPivotTypes D M u x Q).2.get b) : ℤ) : WithTop ℤ) ≤ v (A i j)) :
    let h := armHigherOrder D + 1
    (((h : ℤ) * d
      - (∑ i, (armHigherResidualDebit h ur rowType i : ℤ))
      - (∑ j, (armHigherResidualDebit h uc colType j : ℤ))) : WithTop ℤ) ≤ v A.det := by
  classical
  let h := armHigherOrder D + 1
  let R (i : Fin d) : ℤ := h - (armHigherResidualDebit h ur rowType i : ℤ)
  let C (j : Fin d) : ℤ := -(armHigherResidualDebit h uc colType j : ℤ)
  change (((h : ℤ) * d - (∑ i, (armHigherResidualDebit h ur rowType i : ℤ)) -
    (∑ j, (armHigherResidualDebit h uc colType j : ℤ))) : WithTop ℤ) ≤ v A.det
  have hrc (i j : Fin d) : ((R i + C j : ℤ) : WithTop ℤ) ≤ v (A i j) := by
    cases hRow : rowType i with
    | none =>
      apply le_trans _ (hIntegral i j)
      apply WithTop.coe_le_coe.mpr
      simp only [R, C, armHigherResidualDebit, hRow, Option.map_none, Option.getD_none]
      omega
    | some a =>
      cases hCol : colType j with
      | none =>
        apply le_trans _ (hIntegral i j)
        apply WithTop.coe_le_coe.mpr
        simp only [R, C, armHigherResidualDebit, hCol, Option.map_none, Option.getD_none]
        omega
      | some b =>
        apply le_trans _ (hEdge i j a b hRow hCol)
        apply WithTop.coe_le_coe.mpr
        have hweight : armHigherPivotWeight D M u x Q
            ((armHigherPivotTypes D M u x Q).1.get a)
            ((armHigherPivotTypes D M u x Q).2.get b) ≤
            ur.getD a.val 0 + uc.getD b.val 0 := hFeasible.2.2.2.2 a b
        simp only [R, C, armHigherResidualDebit, hRow, hCol, Option.map_some, Option.getD_some]
        omega
  have hAssign := lownerTranslated_assignment_bound v A R C hrc
  have hsum : (∑ i, R i) + (∑ j, C j) =
      (h : ℤ) * d - (∑ i, (armHigherResidualDebit h ur rowType i : ℤ)) -
        (∑ j, (armHigherResidualDebit h uc colType j : ℤ)) := by
    simp only [R, C, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum] at hAssign
  exact hAssign

theorem armHigherPivotNative_dimension (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) {K : Type*} [Field K] (y : K) :
    (armNativeFrame D M n deleted y).n ≤ n + armModeSuffixAt M n := by
  change (rowSet n (armModeSuffixAt M n) deleted).card ≤ n + armModeSuffixAt M n
  rw [rowSet_card]
  apply Nat.add_le_add_right
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range n))



private theorem armHigherRat_unit {K : Type*} [Field K] [CharZero K]
    {v : AddValuation K (WithTop ℤ)} {p : ℕ} (hpv : PAdicVal v p) (q : ℚ)
    (hd : ¬ p ∣ q.den) (hn : ¬ p ∣ q.num.natAbs) : v (q : K) = 0 := by
  have hnum : v (q.num : K) = 0 := by
    apply translatedLownerInt_unit hpv
    intro hh
    exact hn (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hh))
  have hden : v (q.den : K) = 0 := lownerNatUnitVal hpv hd
  rw [Rat.cast_def, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv,
    hnum, hden, neg_zero, zero_add]

/-- Coefficient integrality and one unit coefficient imply that a polynomial
at the Gauss indeterminate is a unit. No chosen specialization is involved. -/
private theorem armHigherPolynomialGauss_unit (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ)
    (hIntegral : ∀ i, 0 ≤ GaussField.gaussVal p Unit (P.coeff i : GaussField.GaussK p Unit))
    (hUnit : ∃ i, GaussField.gaussVal p Unit (P.coeff i : GaussField.GaussK p Unit) = 0) :
    GaussField.gaussVal p Unit
      (P.eval₂ (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p)) = 0 := by
  let Pp := P.map (algebraMap ℚ ℚ_[p])
  let f := algebraMap ℚ_[p] (GaussField.GaussK p Unit)
  have hScalar : f.comp (algebraMap ℚ ℚ_[p]) = algebraMap ℚ (GaussField.GaussK p Unit) := by
    ext q
    exact (IsScalarTower.algebraMap_apply ℚ ℚ_[p] (GaussField.GaussK p Unit) q).symm
  have hEval : Pp.eval₂ f (betaGaussX p) =
      P.eval₂ (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p) := by
    rw [Polynomial.eval₂_map, hScalar]
  have hCoeff (i : ℕ) : Padic.addValuation (Pp.coeff i) =
      GaussField.gaussVal p Unit (P.coeff i : GaussField.GaussK p Unit) := by
    calc
      _ = GaussField.gaussVal p Unit (f (Pp.coeff i)) :=
        (GaussField.gaussVal_algebraMap p Unit (Pp.coeff i)).symm
      _ = _ := by
        dsimp only [Pp]
        rw [Polynomial.coeff_map]
        change GaussField.gaussVal p Unit (f (P.coeff i : ℚ_[p])) =
          GaussField.gaussVal p Unit (P.coeff i : GaussField.GaussK p Unit)
        exact congrArg (GaussField.gaussVal p Unit) (map_ratCast f (P.coeff i))
  rw [← hEval]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hUnit
    have hBound := (translatedLownerGauss_univariate p Pp
      (GaussField.gaussVal p Unit (Pp.eval₂ f (betaGaussX p)))).mp le_rfl i
    exact hBound.trans_eq ((hCoeff i).trans hi)
  · apply (translatedLownerGauss_univariate p Pp 0).mpr
    intro i
    rw [hCoeff]
    exact hIntegral i

/-- Outside the formula's fixed exceptional primes, every admitted sampled
leading pivot polynomial is a Gauss unit. Chamber transport is a separate step. -/
theorem armHigherSamplePivotGauss_unit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (parity : Bool)
    (hu : u ∈ lownerArmUnits D.shifts) (hx : x ∈ armHigherPivotSamples D M u)
    (hQ : Q ∈ armHigherPivots D M u x) (hI : I ∈ armHigherResidueCells D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x Q) {offset n p : ℕ} [Fact p.Prime]
    (hgood : p ∉ armHigherBad D M offset n) :
    GaussField.gaussVal p Unit
      ((armHigherPivotDet D M u x Q I parity).eval₂
        (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p)) = 0 := by
  let P := armHigherPivotDet D M u x Q I parity
  have hcoeff (i : ℕ) (hi : P.coeff i ≠ 0) : P.coeff i ∈ armHigherFixedRationals D M :=
    armHigherPivotDet_coeff_mem_fixed D M u x Q I parity hu hx hQ hI i hi
  have hpv := gaussVal_padicVal p Unit
  apply armHigherPolynomialGauss_unit p P
  · intro i
    by_cases hi : P.coeff i = 0
    · simp only [hi, Rat.cast_zero, AddValuation.map_zero, le_top]
    · exact lownerRatIntegral hpv (P.coeff i) (armHigherBad_units hgood Fact.out (hcoeff i hi)).1
  · have hP : P ≠ 0 := (hAdmit I hI parity).2
    have hSome : ∃ i, P.coeff i ≠ 0 := by
      by_contra! hzero
      apply hP
      ext i
      simpa only [Polynomial.coeff_zero] using hzero i
    obtain ⟨i, hi⟩ := hSome
    have hUnits := armHigherBad_units hgood Fact.out (hcoeff i hi)
    refine ⟨i, armHigherRat_unit hpv (P.coeff i) hUnits.1 (hUnits.2 ?_)⟩
    intro hnum
    exact hi (Rat.num_eq_zero.mp hnum)

/-- A single proof-only prime threshold makes every nonzero leading pivot
with bounded periods a Gauss unit, at every scale and residue interval. -/
theorem armHigherLeadingGauss_eventually_unit
    (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) :
    ∃ C : ℕ, ∀ (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape),
      0 < x → Q.principalPeriods + Q.alternatingPeriods ≤ armHigherPivotPeriodBound M →
      Q.probeDegree ≤ 1 → ∀ I : ArmHigherResidueCell,
      I ∈ armHigherResidueCells D M u x → ∀ (parity : Bool) (p : ℕ) [Fact p.Prime],
      C < p → armHigherPivotDet D M u x Q I parity ≠ 0 →
      GaussField.gaussVal p Unit
        ((armHigherPivotDet D M u x Q I parity).eval₂
          (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p)) = 0 := by
  classical
  obtain ⟨C, hC⟩ := armHigherLeadingCoeff_bounded D M hSupport
  refine ⟨C, ?_⟩
  intro u x Q hx hSpan hProbe I hI parity p inst hp hDet
  let P := armHigherPivotDet D M u x Q I parity
  have hpv := gaussVal_padicVal p Unit
  have hCoeffUnit (i : ℕ) (hi : P.coeff i ≠ 0) :
      GaussField.gaussVal p Unit (P.coeff i : GaussField.GaussK p Unit) = 0 := by
    have hBound := hC u x Q hx hSpan hProbe I hI parity i hi
    have hNum : (P.coeff i).num ≠ 0 := fun he => hi (Rat.num_eq_zero.mp he)
    have hDen : ¬ p ∣ (P.coeff i).den := by
      intro hd
      exact (not_le_of_gt (hBound.2.trans hp)) (Nat.le_of_dvd (P.coeff i).den_pos hd)
    have hNumerator : ¬ p ∣ (P.coeff i).num.natAbs := by
      intro hn
      exact (not_le_of_gt (hBound.1.trans hp))
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hNum) hn)
    exact armHigherRat_unit hpv (P.coeff i) hDen hNumerator
  apply armHigherPolynomialGauss_unit p P
  · intro i
    by_cases hi : P.coeff i = 0
    · simp only [hi, Rat.cast_zero, AddValuation.map_zero, le_top]
    · exact (hCoeffUnit i hi).ge
  · have hSome : ∃ i, P.coeff i ≠ 0 := by
      by_contra! hzero
      apply hDet
      ext i
      simpa only [Polynomial.coeff_zero] using hzero i
    obtain ⟨i, hi⟩ := hSome
    exact ⟨i, hCoeffUnit i hi⟩

#print axioms armHigherLeadingCoeff_bounded
#print axioms armHigherLeadingGauss_eventually_unit
#print axioms armHigherPivots_guard
#print axioms armHigherPivots_lower
#print axioms armHigherPhysicalPeriods_le
#print axioms armHigherPivotPeriods_le
#print axioms armHigherCutCrossings_complete
#print axioms armHigherPivotFeasible_det
#print axioms armHigherPolynomialGauss_unit
#print axioms armHigherSamplePivotGauss_unit
#print axioms armHigherPivotBadResidues_card
#print axioms armHigherPivotRoundedCuts

private theorem armHigherNativePrefix_from_terms {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u period ω : ℕ) (x residue : ℚ) (derivative : Bool)
    (hTerms : ∀ t ∈ D.collectedTerms, (2 : WithTop ℤ) ≤ v
      ((p : K)^(armHigherOrder D+if derivative then 1 else 0)*
        (armHigherNativePrefixTerm M n derivative (period*p+ω) t : K) -
        (armHigherPrefixTermDigit D M u x residue period false derivative t : K) -
        (p : K)*(armHigherPrefixTermDigit D M u x residue period true derivative t : K))) :
    (2 : WithTop ℤ) ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0)*
      (armHigherNativePrefix D M n derivative (period*p+ω) : K) -
      (armHigherPrefixDigit D M u x residue period false derivative : K) -
      (p : K)*(armHigherPrefixDigit D M u x residue period true derivative : K)) := by
  let term (t : ℚ × ℕ × ℚ) : K :=
    (p : K)^(armHigherOrder D+if derivative then 1 else 0)*
      (armHigherNativePrefixTerm M n derivative (period*p+ω) t : K) -
      (armHigherPrefixTermDigit D M u x residue period false derivative t : K) -
      (p : K)*(armHigherPrefixTermDigit D M u x residue period true derivative t : K)
  have hsum : (p : K)^(armHigherOrder D+if derivative then 1 else 0)*
      (armHigherNativePrefix D M n derivative (period*p+ω) : K) -
      (armHigherPrefixDigit D M u x residue period false derivative : K) -
      (p : K)*(armHigherPrefixDigit D M u x residue period true derivative : K) =
      (D.collectedTerms.map term).sum := by
    rw [armHigherNativePrefix_sum_terms,armHigherPrefixDigit_sum_terms,
      armHigherPrefixDigit_sum_terms]
    generalize D.collectedTerms = ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
      dsimp only [Function.comp_apply,term] at ih ⊢
      rw [← ih]
      ring
  rw [hsum]
  apply virtual_list_sum_bound v
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact hTerms t ht
#print axioms armHigherNativePrefix_from_terms
set_option maxHeartbeats 1600000 in
theorem armHigherNativePrefix_digits (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (B : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p % armConductor D
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ (deleted : List ℕ) (I : ArmHigherResidueCell) (ω j : ℕ),
        I ∈ armHigherResidueCells D M u x → ω < p →
        (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted →
        I.lo < (ω : ℚ)/n → (ω : ℚ)/n < I.hi →
        j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
        ∀ derivative : Bool,
          (2 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
            ((p : GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
              (armHigherNativePrefix D M n derivative (j*p+ω) : GaussField.GaussK p Unit) -
              (armHigherPrefixDigit D M u x (armHigherCellMid I) j false derivative : GaussField.GaussK p Unit) -
              (p : GaussField.GaussK p Unit)*
                (armHigherPrefixDigit D M u x (armHigherCellMid I) j true derivative : GaussField.GaussK p Unit)) := by
  have hMode : M.Covers D.shifts := hD.2.2.2.2.2 M hM
  let C := 8*(armModePrimeEnd D M+B+2)
  let L : ℝ := max ((C : ℝ)^2) (2*(armModeRankMove M 1 : ℝ)+10)
  have hCpos : 0 < C := by dsimp only [C]; omega
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity : (0 : ℝ) < (C : ℝ)^2) (le_max_left _ _)
  refine ⟨L,hLpos,?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted I ω j hI hω hGood hlo hhi hSpan derivative
  let n := armScale D k
  let u := p % armConductor D
  let x : ℚ := (p : ℚ)/n
  have hp : p.Prime := Fact.out
  have hRealBulk : (C : ℝ)^2*n < (p : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)).trans_lt hLarge
  have hNatBulk : C^2*n < p^2 := by exact_mod_cast hRealBulk
  have hVirtualBulk : (2*(armModeRankMove M 1 : ℝ)+10)*n < (p : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n)).trans_lt hLarge
  obtain ⟨_,_,hp2⟩ := armHigherPrefixBulk_arithmetic (armModePrimeEnd D M) B n p hn hNatBulk
  have hpodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hu : u.Coprime 2 := armHigherPrimeClass_two D p hpodd
  have hpv := gaussVal_padicVal p Unit
  have hpi : Irreducible p := hp
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit) = 1 := by
    rw [hpv.nat _ hp.pos,hpi.multiplicity_self]
    rfl
  apply armHigherNativePrefix_from_terms (GaussField.gaussVal p Unit) D M n p u j ω x (armHigherCellMid I) derivative
  intro t ht
  by_cases hz : 0 ≤ ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1
  · have h := armHigherNativePositiveTerm_at (GaussField.gaussVal p Unit) D M hMode hSupport
      n p ω j B deleted hn hp hpv hP hNatBulk hω hGood I hI hlo hhi hSpan t ht hz derivative
    simpa only [armHigherNativePrefixTerm,armHigherPrefixTermDigit_signed,
      Bool.false_eq_true,ite_false,Nat.sub_zero,Bool.true_eq,ite_true,apply_ite,Rat.cast_zero] using h
  · rcases hSupport.2.2 t ht with hunit | ⟨hH,hhalf,horder⟩
    · exfalso
      apply hz
      rw [hunit]
      omega
    · have hVirtual : ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n (1/2) < 0 := by
        rw [← hhalf]
        exact lt_of_not_ge hz
      have hv := armHigherNativeVirtualHalf_at (GaussField.gaussVal p Unit) D M hMode hSupport offset n p hp hpv hP hn hVirtualBulk hBad
        deleted I ω j hI hω hGood hlo hhi hVirtual t ht hhalf derivative
      rw [armHigherPrefixTermDigit_half D M u hu x (armHigherCellMid I) j false derivative t hhalf horder hH,
        armHigherPrefixTermDigit_half D M u hu x (armHigherCellMid I) j true derivative t hhalf horder hH]
      simpa only [armHigherNativePrefixTerm,Bool.false_eq_true,ite_false,Bool.true_eq,ite_true,
        Rat.cast_zero,sub_zero] using hv
#print axioms armHigherNativePrefix_digits


theorem armHigherNativePrefix_leading (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (B : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p % armConductor D
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 →
      ∀ (ω j : ℕ), ω < p →
        j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
        ∀ derivative : Bool,
          (1 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
            ((p : GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
              (armHigherNativePrefix D M n derivative (j*p+ω) : GaussField.GaussK p Unit)-
              (armHigherPrefixDigit D M u x ((ω : ℚ)/n) j false derivative : GaussField.GaussK p Unit)) ∧
          0 ≤ GaussField.gaussVal p Unit
            ((p : GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0)*
              (armHigherNativePrefix D M n derivative (j*p+ω) : GaussField.GaussK p Unit)) := by
  let C := 8*(armModePrimeEnd D M+B+2)
  have hCpos : 0 < C := by dsimp only [C]; omega
  refine ⟨(C : ℝ)^2, by positivity, ?_⟩
  intro k p inst
  dsimp only
  intro hn hLarge ω j hω hSpan derivative
  let n := armScale D k
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hpi : Irreducible p := hp
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit) = 1 := by
    rw [hpv.nat _ hp.pos,hpi.multiplicity_self]
    rfl
  have hNat : C^2*n < p^2 := by exact_mod_cast hLarge
  have hx : (0 : ℚ) < (p : ℚ)/n := div_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  have hr : (0 : ℚ) ≤ (ω : ℚ)/n := div_nonneg (Nat.cast_nonneg ω) (Nat.cast_nonneg n)
  have hrx : (ω : ℚ)/n < (p : ℚ)/n :=
    div_lt_div_of_pos_right (by exact_mod_cast hω) (by exact_mod_cast hn)
  exact armHigherNativePrefix_leading_at (GaussField.gaussVal p Unit) D M hSupport
    n p ω j B hn hp hpv hP hNat hω hSpan (p % armConductor D)
    ((p : ℚ)/n) ((ω : ℚ)/n) hx hr hrx derivative
#print axioms armHigherNativePrefix_leading

private noncomputable def armHigherEvenLocalMatrix (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (kind : ArmHigherPivotKind) (κ m probe : ℕ)
    (I : ArmHigherResidueCell) (parity : Bool) :
    Matrix (Fin (κ+m)) (Fin (κ+m)) (Polynomial ℚ) :=
  (armHigherLocalPivot D M u x ⟨kind,κ,2*m,probe⟩ I parity).leading.submatrix
    (finCongr (armHigherFoldPeriods_length κ m parity).1.symm)
    (finCongr (armHigherFoldPeriods_length κ m parity).1.symm)

private theorem armHigherEvenLocalMatrix_det (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (kind : ArmHigherPivotKind) (κ m probe : ℕ)
    (I : ArmHigherResidueCell) (parity : Bool) :
    (armHigherEvenLocalMatrix D M u x kind κ m probe I parity).det =
      armHigherPivotDet D M u x ⟨kind,κ,2*m,probe⟩ I parity := by
  unfold armHigherEvenLocalMatrix armHigherPivotDet
  exact Matrix.det_submatrix_equiv_self (finCongr (armHigherFoldPeriods_length κ m parity).1.symm)
    (armHigherLocalPivot D M u x ⟨kind,κ,2*m,probe⟩ I parity).leading

private theorem armHigherEvenLocalMatrix_apply (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (kind : ArmHigherPivotKind) (κ m probe : ℕ)
    (I : ArmHigherResidueCell) (parity : Bool) (i j : Fin (κ+m)) :
    armHigherEvenLocalMatrix D M u x kind κ m probe I parity i j =
      armHigherPivotEntry D M u x ⟨kind,κ,2*m,probe⟩ I false
        ((armHigherPivotPeriods ⟨kind,κ,2*m,probe⟩ parity).1.getD i.val 0)
        ((armHigherPivotPeriods ⟨kind,κ,2*m,probe⟩ parity).2.getD j.val 0) := by
  let e := finCongr (armHigherFoldPeriods_length κ m parity).1.symm
  change armHigherPivotEntry D M u x ⟨kind,κ,2*m,probe⟩ I false
    ((armHigherPivotPeriods ⟨kind,κ,2*m,probe⟩ parity).1.get (e i))
    ((armHigherPivotPeriods ⟨kind,κ,2*m,probe⟩ parity).2.getD (e j).val 0) = _
  change armHigherPivotEntry D M u x ⟨kind,κ,2*m,probe⟩ I false
    ((armHigherPivotPeriods ⟨kind,κ,2*m,probe⟩ parity).1[(e i).val])
    ((armHigherPivotPeriods ⟨kind,κ,2*m,probe⟩ parity).2.getD (e j).val 0) = _
  rw [List.getElem_eq_getD 0]
  rfl

private theorem armHigherEvenLocalMatrix_map_det {K : Type*} [CommRing K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (kind : ArmHigherPivotKind) (κ m probe : ℕ) (I : ArmHigherResidueCell) (parity : Bool)
    (f : Polynomial ℚ →+* K) :
    ((armHigherEvenLocalMatrix D M u x kind κ m probe I parity).map f).det =
      f (armHigherPivotDet D M u x ⟨kind,κ,2*m,probe⟩ I parity) := by
  change (f.mapMatrix (armHigherEvenLocalMatrix D M u x kind κ m probe I parity)).det = _
  rw [← RingHom.map_det,armHigherEvenLocalMatrix_det]

private theorem armHigherEvenNative_unit_of_blocks {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (kind : ArmHigherPivotKind) (κ m probe : ℕ) (z : K)
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (B : Fin p → Matrix (Fin (κ+m)) (Fin (κ+m)) K)
    (hAmbient : ∀ w ∈ armHigherBorderedPivotLabels M n p ⟨kind,κ,2*m,probe⟩ true,
      ∀ t ∈ armHigherBorderedPivotLabels M n p ⟨kind,κ,2*m,probe⟩ false,
        0 ≤ v (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ z w t))
    (hDiff : ∀ a b : Fin (κ+m) × Fin p,
      (1 : WithTop ℤ) ≤ v
        (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ z
          (armHigherFoldResidueNode κ m p ((n+armModeMoveAt M n 1)%2==0) true a)
          (armHigherFoldResidueNode κ m p ((n+armModeMoveAt M n 1)%2==0) false b) -
          Matrix.blockDiagonal B a b))
    (hUnit : ∀ ω, v (B ω).det = 0) :
    v (armHigherBorderedPivotMatrix D M n p ⟨kind,κ,2*m,probe⟩ z).det = 0 := by
  let rowParity := (n+armModeMoveAt M n 1)%2==0
  have hR := armHigherBorderedPivotLabels_nodup M n p ⟨kind,κ,2*m,probe⟩ true
  have hC := armHigherBorderedPivotLabels_nodup M n p ⟨kind,κ,2*m,probe⟩ false
  change ((⟨0,κ,2*m,rowParity,0⟩ : TranslatedLownerPivot).labels p true).Nodup at hR
  change ((⟨0,κ,2*m,rowParity,0⟩ : TranslatedLownerPivot).labels p false).Nodup at hC
  have hSquare := (armHigherFoldNative_labels_length κ m p rowParity false hp hpodd hC).trans
    (armHigherFoldNative_labels_length κ m p rowParity true hp hpodd hR).symm
  exact armHigherFoldNative_pivot_unit_of_blocks v κ m p rowParity hp hpodd hR hC hSquare
    (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ z) B hAmbient hDiff hUnit
#print axioms armHigherEvenLocalMatrix_det
#print axioms armHigherEvenLocalMatrix_apply
#print axioms armHigherEvenLocalMatrix_map_det
#print axioms armHigherEvenNative_unit_of_blocks
private theorem armHigherEvenLocalMatrix_node_entry (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (kind : ArmHigherPivotKind) (κ m probe p : ℕ)
    (I : ArmHigherResidueCell) (rowParity : Bool) (hp : 0 < p)
    (ω : Fin p) (i j : Fin (κ+m)) :
    armHigherEvenLocalMatrix D M u x kind κ m probe I ((ω.val%2==0) != rowParity) i j =
      armHigherPivotEntry D M u x ⟨kind,κ,2*m,probe⟩ I false
        (armHigherFoldResidueNode κ m p rowParity true (i,ω)/p)
        (armHigherFoldResidueNode κ m p rowParity false (j,ω)/p) := by
  rw [armHigherEvenLocalMatrix_apply,
    armHigherFoldResidueNode_div κ m p rowParity true hp (i,ω),
    armHigherFoldResidueNode_div κ m p rowParity false hp (j,ω)]
  apply congrArg₂ (armHigherPivotEntry D M u x ⟨kind,κ,2*m,probe⟩ I false)
  · exact (List.getElem_eq_getD 0).symm
  · exact (List.getElem_eq_getD 0).symm

private theorem armHigherLeadingEntry_point (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (u : ℕ) (x r : ℚ)
    (hx : 0 < x) (hr : 0 ≤ r) (hrx : r < x) (Q : ArmHigherPivotShape) (i j : ℕ) :
    armHigherPivotEntry D M u x Q ⟨r,r⟩ false i j =
      armHigherPivotEntry D M 0 1 Q ⟨0,1⟩ false i j := by
  have hLeading (period : ℕ) (derivative : Bool) :
      armHigherPrefixDigit D M u x r period false derivative =
        armHigherPrefixDigit D M 0 1 (1/2) period false derivative :=
    (armHigherLeadingPrefix_as_sum_nonneg D M hSupport u x r hx hr hrx period derivative).trans
      (armHigherLeadingPrefix_as_sum_nonneg D M hSupport 0 1 (1/2)
        (by norm_num) (by norm_num) (by norm_num) period derivative).symm
  unfold armHigherPivotEntry
  dsimp only [armHigherCellMid]
  have hmid : (r+r)/2 = r := by ring
  simp only [hmid,zero_add,hLeading]

private theorem armHigherLeadingLoad_integral {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (S L : K)
    (hS : 0 ≤ v S) (hError : (1 : WithTop ℤ) ≤ v (S-L)) : 0 ≤ v L := by
  have h := v.map_le_sub hS ((by norm_num : (0 : WithTop ℤ) ≤ 1).trans hError)
  convert h using 1 <;> congr 1 <;> ring

private theorem armHigherOffResidue_leading_of_cross {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (P A Lrow Lcol den : K)
    (hP : v P = 1) (hRow : 0 ≤ v Lrow) (hCol : 0 ≤ v Lcol) (hDen : v den = 0)
    (hError : (2 : WithTop ℤ) ≤ v (A-P*(Lcol-Lrow)/den)) :
    (1 : WithTop ℤ) ≤ v A := by
  have hCorrection : (1 : WithTop ℤ) ≤ v (P*(Lcol-Lrow)/den) := by
    rw [div_eq_mul_inv,AddValuation.map_mul,AddValuation.map_mul,hP,
      AddValuation.map_inv,hDen,neg_zero,add_zero]
    exact le_add_of_nonneg_right (v.map_le_sub hCol hRow)
  have he : (1 : WithTop ℤ) ≤ v (A-P*(Lcol-Lrow)/den) := le_trans (by norm_num) hError
  have h := (le_min he hCorrection).trans (v.map_add _ _)
  convert h using 1 <;> congr 1 <;> ring
#print axioms armHigherEvenLocalMatrix_node_entry
#print axioms armHigherLeadingEntry_point
#print axioms armHigherLeadingLoad_integral
#print axioms armHigherOffResidue_leading_of_cross

private theorem armHigherEvenNative_unit_of_leading {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (kind : ArmHigherPivotKind) (κ m probe : ℕ) (z : K)
    (hn : 0 < n) (hp : 0 < p) (hpodd : p % 2 = 1)
    (hSupport : armHigherStructuredSupport D)
    (hAmbient : ∀ w ∈ armHigherBorderedPivotLabels M n p ⟨kind,κ,2*m,probe⟩ true,
      ∀ t ∈ armHigherBorderedPivotLabels M n p ⟨kind,κ,2*m,probe⟩ false,
        0 ≤ v (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ z w t))
    (hSame : ∀ (ω i j : ℕ), ω < p → i < κ+2*m → j < κ+2*m →
      (1 : WithTop ℤ) ≤ v
        (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ z (i*p+ω) (j*p+ω) -
          (armHigherPivotEntry D M u ((p : ℚ)/n) ⟨kind,κ,2*m,probe⟩
            ⟨(ω : ℚ)/n,(ω : ℚ)/n⟩ false i j).eval₂ (algebraMap ℚ K) z))
    (hOff : ∀ (ω ν i j : ℕ), ω < p → ν < p → ω ≠ ν → i < κ+2*m → j < κ+2*m →
      (1 : WithTop ℤ) ≤ v
        (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ z (i*p+ω) (j*p+ν)))
    (hLocal : ∀ parity : Bool,
      v ((armHigherPivotDet D M 0 1 ⟨kind,κ,2*m,probe⟩ ⟨0,1⟩ parity).eval₂ (algebraMap ℚ K) z) = 0) :
    v (armHigherBorderedPivotMatrix D M n p ⟨kind,κ,2*m,probe⟩ z).det = 0 := by
  classical
  let rowParity := (n+armModeMoveAt M n 1)%2==0
  let ev : Polynomial ℚ →+* K := Polynomial.eval₂RingHom (algebraMap ℚ K) z
  let B : Fin p → Matrix (Fin (κ+m)) (Fin (κ+m)) K := fun ω =>
    (armHigherEvenLocalMatrix D M 0 1 kind κ m probe ⟨0,1⟩
      ((ω.val%2==0) != rowParity)).map ev
  apply armHigherEvenNative_unit_of_blocks v D M n p kind κ m probe z hp hpodd B hAmbient
  · rintro ⟨i,ω⟩ ⟨j,ν⟩
    by_cases hων : ω = ν
    · subst ν
      rw [Matrix.blockDiagonal_apply_eq]
      change (1 : WithTop ℤ) ≤ v
        (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ z
          (armHigherFoldResidueNode κ m p rowParity true (i,ω))
          (armHigherFoldResidueNode κ m p rowParity false (j,ω)) -
          ev (armHigherEvenLocalMatrix D M 0 1 kind κ m probe ⟨0,1⟩
            ((ω.val%2==0) != rowParity) i j))
      rw [armHigherEvenLocalMatrix_node_entry D M 0 1 kind κ m probe p ⟨0,1⟩ rowParity hp ω i j]
      have hs := hSame ω.val
        (armHigherFoldResidueNode κ m p rowParity true (i,ω)/p)
        (armHigherFoldResidueNode κ m p rowParity false (j,ω)/p) ω.isLt
        (armHigherFoldResidueNode_period_lt κ m p rowParity true hp (i,ω))
        (armHigherFoldResidueNode_period_lt κ m p rowParity false hp (j,ω))
      rw [armHigherFoldResidueNode_recompose,armHigherFoldResidueNode_recompose] at hs
      have hx : (0 : ℚ) < (p : ℚ)/n := div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
      have hr : (0 : ℚ) ≤ (ω.val : ℚ)/n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hrx : (ω.val : ℚ)/n < (p : ℚ)/n :=
        div_lt_div_of_pos_right (by exact_mod_cast ω.isLt) (by exact_mod_cast hn)
      rw [armHigherLeadingEntry_point D M hSupport u ((p : ℚ)/n) ((ω.val : ℚ)/n)
        hx hr hrx] at hs
      exact hs
    · rw [Matrix.blockDiagonal_apply_ne B i j hων,sub_zero]
      have hvne : ω.val ≠ ν.val := fun h => hων (Fin.ext h)
      have hs := hOff ω.val ν.val
        (armHigherFoldResidueNode κ m p rowParity true (i,ω)/p)
        (armHigherFoldResidueNode κ m p rowParity false (j,ν)/p) ω.isLt ν.isLt hvne
        (armHigherFoldResidueNode_period_lt κ m p rowParity true hp (i,ω))
        (armHigherFoldResidueNode_period_lt κ m p rowParity false hp (j,ν))
      rw [armHigherFoldResidueNode_recompose,armHigherFoldResidueNode_recompose] at hs
      exact hs
  · intro ω
    dsimp only [B]
    rw [armHigherEvenLocalMatrix_map_det]
    exact hLocal _
#print axioms armHigherEvenNative_unit_of_leading


private theorem armHigherPivotLabels_lt (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (side : Bool) (w : ℕ)
    (hw : w ∈ armHigherBorderedPivotLabels M n p Q side) :
    w < (Q.principalPeriods+Q.alternatingPeriods)*p := by
  unfold armHigherBorderedPivotLabels TranslatedLownerPivot.labels at hw
  dsimp only [armHigherNativePivot] at hw
  simp only [zero_mul,zero_add] at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have hi' := List.mem_range.mp hi
    rw [add_mul]
    omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
    have hi' := List.mem_range.mp hi
    rw [add_mul]
    omega

set_option maxHeartbeats 2000000 in
theorem armHigherPivot_native_unit (D : TranslatedArmDesign) (hD : D.Covers) :
    ∀ M ∈ D.modes, ∃ L : ℝ, 0 < L ∧ ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p % armConductor D
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 →
      ∀ Q ∈ armHigherPivots D M u x, armHigherPivotAdmitted D M u x Q →
        GaussField.gaussVal p Unit
          (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0 := by
  intro M hM
  by_cases hSupport : armHigherStructuredSupport D
  · obtain ⟨C,hC⟩ := armHigherLeadingGauss_eventually_unit D M hSupport
    let B := armHigherPivotPeriodBound M
    obtain ⟨L0,hL0,hLeading⟩ := armHigherNativePrefix_leading D hD M hM hSupport B
    let T := C+B+3
    let L : ℝ := max L0 ((T : ℝ)^2)
    refine ⟨L,lt_of_lt_of_le hL0 (le_max_left _ _),?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge Q hQ hAdmit
    let n := armScale D k
    let u := p % armConductor D
    let x : ℚ := (p : ℚ)/n
    let v := GaussField.gaussVal p Unit
    have hp : p.Prime := Fact.out
    have hpv := gaussVal_padicVal p Unit
    have hpi : Irreducible p := hp
    have hP : v (p : GaussField.GaussK p Unit) = 1 := by
      rw [hpv.nat _ hp.pos,hpi.multiplicity_self]
      rfl
    have hLarge0 : L0*n < (p : ℝ)^2 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)).trans_lt hLarge
    have hLargeT : (T : ℝ)^2*n < (p : ℝ)^2 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n)).trans_lt hLarge
    have hNat : T^2*n < p^2 := by exact_mod_cast hLargeT
    have hTp : T < p := by
      have ht := Nat.le_mul_of_pos_right (T^2) hn
      nlinarith only [ht,hNat]
    have hCp : C < p := by dsimp only [T] at hTp; omega
    have hBp : B < p := by dsimp only [T] at hTp; omega
    have hpodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by dsimp only [T] at hTp; omega)
    have hx : 0 < x := (armHigherPivots_guard D M u x hQ).2.2.1
    have hQSpan : Q.principalPeriods+Q.alternatingPeriods ≤ B := armHigherPivotPeriods_le D M u x hQ
    obtain ⟨hProbe,m,hAlt⟩ := armHigherPivots_shape D M u x hQ
    rcases Q with ⟨kind,κ,alt,probe⟩
    dsimp only at hProbe hAlt hQSpan
    subst alt
    have hData := hLeading k p hn hLarge0
    have hPeriodSpan (r ω : ℕ) (hr : r < B) (hω : ω < p) :
        r*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p := by
      have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hr)
      have hle : r*p+ω ≤ B*p := by nlinarith only [hm,hω]
      omega
    have hRaw := armHigherAmbientCross_native D M n p ⟨kind,κ,2*m,probe⟩ B hSupport hProbe
      (fun ω r derivative hω _ hSpan => (hData ω r hω hSpan derivative).1)
    obtain ⟨I,hI⟩ := armHigherFoldResidueCells_nonempty D M u hx
    have hLocal (parity : Bool) : v
        ((armHigherPivotDet D M 0 1 ⟨kind,κ,2*m,probe⟩ ⟨0,1⟩ parity).eval₂
          (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p)) = 0 := by
      have hu := hC u x ⟨kind,κ,2*m,probe⟩ hx hQSpan hProbe I hI parity p hCp
        ((hAdmit I hI parity).2)
      rw [armHigherLeadingDet_const D M hSupport u hx ⟨kind,κ,2*m,probe⟩ hI parity] at hu
      exact hu
    have hAmbient : ∀ w ∈ armHigherBorderedPivotLabels M n p ⟨kind,κ,2*m,probe⟩ true,
      ∀ t ∈ armHigherBorderedPivotLabels M n p ⟨kind,κ,2*m,probe⟩ false,
        0 ≤ v (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ (betaGaussX p) w t) := by
      intro w hw t ht
      apply armHigherAmbient_integral_in_periods v D M n p B ⟨kind,κ,2*m,probe⟩ (betaGaussX p)
        hSupport hp hpv hP (translatedLownerGaussProbe_beta p).1 hBp.le
      · intro r hr ω hω derivative
        exact (hData ω r hω (hPeriodSpan r ω hr hω) derivative).2
      · exact (armHigherPivotLabels_lt M n p _ true w hw).trans_le (Nat.mul_le_mul_right p hQSpan)
      · exact (armHigherPivotLabels_lt M n p _ false t ht).trans_le (Nat.mul_le_mul_right p hQSpan)
    apply armHigherEvenNative_unit_of_leading v D M n p u kind κ m probe (betaGaussX p)
      hn hp.pos hpodd hSupport hAmbient
    · intro ω i j hω hi hj
      exact hRaw.1 ω i j hω ((hi.trans_le hQSpan).trans hBp) ((hj.trans_le hQSpan).trans hBp)
        (hPeriodSpan i ω (hi.trans_le hQSpan) hω) (hPeriodSpan j ω (hj.trans_le hQSpan) hω)
    · intro ω ν i j hω hν hων hi hj
      have hSi := hPeriodSpan i ω (hi.trans_le hQSpan) hω
      have hSj := hPeriodSpan j ν (hj.trans_le hQSpan) hν
      have hRow := hData ω i hω hSi false
      have hCol := hData ν j hν hSj false
      simp only [Bool.false_eq_true,ite_false,add_zero] at hRow hCol
      have hLrow := armHigherLeadingLoad_integral v _ _ hRow.2 hRow.1
      have hLcol := armHigherLeadingLoad_integral v _ _ hCol.2 hCol.1
      have hres : (i*p+ω)%p ≠ (j*p+ν)%p := by
        simpa [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hω,Nat.mod_eq_of_lt hν] using hων
      have hDen := ambient_node_unit v hpv (i*p+ω) (j*p+ν) hres
      have hCross := hRaw.2 ω ν i j hω hν hων
        ((hi.trans_le hQSpan).trans hBp) ((hj.trans_le hQSpan).trans hBp) hSi hSj
      exact armHigherOffResidue_leading_of_cross v (p : GaussField.GaussK p Unit)
        (armHigherBorderedAmbient D M n p ⟨kind,κ,2*m,probe⟩ (betaGaussX p) (i*p+ω) (j*p+ν))
        (armHigherPrefixDigit D M u x ((ω : ℚ)/n) i false false : GaussField.GaussK p Unit)
        (armHigherPrefixDigit D M u x ((ν : ℚ)/n) j false false : GaussField.GaussK p Unit)
        (((j*p+ν : ℕ) : GaussField.GaussK p Unit)-((i*p+ω : ℕ) : GaussField.GaussK p Unit))
        hP hLrow hLcol hDen hCross
    · exact hLocal
  · refine ⟨1,by norm_num,?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge Q hQ hAdmit
    exact (hSupport (armHigherPivots_guard D M (p%armConductor D) ((p : ℚ)/armScale D k) hQ).1).elim
#print axioms armHigherPivot_native_unit

end CatalanCore.Uniform.Content.Generic.UR
