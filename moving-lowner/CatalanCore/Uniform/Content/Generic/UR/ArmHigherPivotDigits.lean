module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.ArmResidueError
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedData
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPencil
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaDigitMatch
import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPolar
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL Copied
open scoped BigOperators

/-- Inserting one formula cut preserves exactly the old cuts and that cut. -/
theorem armHigherInsertCut_mem (a z : ℚ) (cuts : List ℚ) :
    z ∈ armHigherInsertCut a cuts ↔ z = a ∨ z ∈ cuts := by
  induction cuts with
  | nil => simp [armHigherInsertCut]
  | cons b bs ih =>
    simp only [armHigherInsertCut]
    split_ifs with hlt heq
    · simp only [List.mem_cons] <;> tauto
    · subst a
      simp only [List.mem_cons] <;> tauto
    · simp only [List.mem_cons, ih] <;> tauto

/-- The formula's insertion operation preserves strict cut order. -/
theorem armHigherInsertCut_pairwise (a : ℚ) (cuts : List ℚ)
    (hs : cuts.Pairwise (· < ·)) :
    (armHigherInsertCut a cuts).Pairwise (· < ·) := by
  induction cuts with
  | nil => simp [armHigherInsertCut]
  | cons b bs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    simp only [armHigherInsertCut]
    split_ifs with hlt heq
    · apply List.pairwise_cons.mpr
      refine ⟨?_, List.pairwise_cons.mpr ⟨hhead, htail⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hlt
      · exact hlt.trans (hhead z hz)
    · exact List.pairwise_cons.mpr ⟨hhead, htail⟩
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ih htail⟩
      intro z hz
      rcases (armHigherInsertCut_mem a z bs).mp hz with rfl | hz
      · exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      · exact hhead z hz

/-- Consecutive formula intervals have endpoints in the source cut list. -/
theorem armHigherConsecutiveCells_endpoints {cuts : List ℚ} {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherConsecutiveCells cuts) : I.lo ∈ cuts ∧ I.hi ∈ cuts := by
  induction cuts generalizing I with
  | nil => simp [armHigherConsecutiveCells] at hI
  | cons a rest ih =>
    cases rest with
    | nil => simp [armHigherConsecutiveCells] at hI
    | cons b tail =>
      change I ∈ ⟨a, b⟩ :: armHigherConsecutiveCells (b :: tail) at hI
      rcases List.mem_cons.mp hI with rfl | hI
      · simp
      · obtain ⟨hlo, hhi⟩ := ih hI
        exact ⟨List.mem_cons_of_mem a hlo, List.mem_cons_of_mem a hhi⟩

/-- No source cut lies strictly inside a consecutive interval of a strictly
ordered list. This is formula geometry, independent of any prime. -/
theorem armHigherConsecutiveCells_no_cut {cuts : List ℚ} {I : ArmHigherResidueCell}
    (hs : cuts.Pairwise (· < ·)) (hI : I ∈ armHigherConsecutiveCells cuts)
    {cut : ℚ} (hcut : cut ∈ cuts) : cut ≤ I.lo ∨ I.hi ≤ cut := by
  induction cuts generalizing I with
  | nil => simp at hcut
  | cons a rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    cases rest with
    | nil => simp [armHigherConsecutiveCells] at hI
    | cons b tail =>
      change I ∈ ⟨a, b⟩ :: armHigherConsecutiveCells (b :: tail) at hI
      rcases List.mem_cons.mp hI with rfl | hRestI
      · rcases List.mem_cons.mp hcut with rfl | hcut
        · exact Or.inl le_rfl
        · rcases List.mem_cons.mp hcut with rfl | hcut
          · exact Or.inr le_rfl
          · exact Or.inr ((List.pairwise_cons.mp htail).1 cut hcut).le
      · rcases List.mem_cons.mp hcut with rfl | hcut
        · exact Or.inl (hhead I.lo (armHigherConsecutiveCells_endpoints hRestI).1).le
        · exact ih htail hRestI hcut
/-- The rational residue representative lies in one half-open period. -/
theorem armHigherResidue_bounds {x : ℚ} (hx : 0 < x) (a : ℚ) :
    0 ≤ armHigherResidue x a ∧ armHigherResidue x a < x := by
  have hlo := (le_div_iff₀ hx).mp (Int.floor_le (a / x))
  have hhi := (div_lt_iff₀ hx).mp (Int.lt_floor_add_one (a / x))
  unfold armHigherResidue
  constructor <;> nlinarith only [hlo, hhi]

private theorem armHigherFoldCuts_mem (cuts seed : List ℚ) (z : ℚ) :
    z ∈ cuts.foldr armHigherInsertCut seed ↔ z ∈ cuts ∨ z ∈ seed := by
  induction cuts with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, armHigherInsertCut_mem, ih, List.mem_cons]
    tauto

private theorem armHigherFoldCuts_pairwise (cuts seed : List ℚ)
    (hs : seed.Pairwise (· < ·)) :
    (cuts.foldr armHigherInsertCut seed).Pairwise (· < ·) := by
  induction cuts with
  | nil => exact hs
  | cons a rest ih =>
    exact armHigherInsertCut_pairwise a _ ih

private theorem armHigherConsecutiveCells_lt {cuts : List ℚ} {I : ArmHigherResidueCell}
    (hs : cuts.Pairwise (· < ·)) (hI : I ∈ armHigherConsecutiveCells cuts) : I.lo < I.hi := by
  induction cuts generalizing I with
  | nil => simp [armHigherConsecutiveCells] at hI
  | cons a rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    cases rest with
    | nil => simp [armHigherConsecutiveCells] at hI
    | cons b tail =>
      change I ∈ ⟨a, b⟩ :: armHigherConsecutiveCells (b :: tail) at hI
      rcases List.mem_cons.mp hI with rfl | hI
      · exact hhead b (List.mem_cons_self ..)
      · exact ih htail hI

/-- Every emitted formula residue interval has positive width and endpoints
in the closed period, regardless of the conductor class. -/
theorem armHigherResidueCells_bounds (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) :
    0 ≤ I.lo ∧ I.lo < I.hi ∧ I.hi ≤ x := by
  have hcells : I ∈ armHigherConsecutiveCells
      ((armHigherResidueCuts D M x).foldr armHigherInsertCut [0, x]) := by
    simpa only [armHigherResidueCells, if_neg (not_le.mpr hx)] using hI
  have hsorted := armHigherFoldCuts_pairwise (armHigherResidueCuts D M x) [0, x]
    (by simpa using hx)
  have hbound (z : ℚ) (hz : z ∈ (armHigherResidueCuts D M x).foldr armHigherInsertCut [0, x]) :
      0 ≤ z ∧ z ≤ x := by
    rcases (armHigherFoldCuts_mem _ _ z).mp hz with hz | hz
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
      exact ⟨(armHigherResidue_bounds hx a).1, (armHigherResidue_bounds hx a).2.le⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨le_rfl, hx.le⟩
      · have hz' : z = x := by simpa only [List.mem_singleton] using hz
        subst z
        exact ⟨hx.le, le_rfl⟩
  obtain ⟨hlo, hhi⟩ := armHigherConsecutiveCells_endpoints hcells
  exact ⟨(hbound I.lo hlo).1, armHigherConsecutiveCells_lt hsorted hcells, (hbound I.hi hhi).2⟩

/-- Every listed residue cut lies outside every emitted open formula interval. -/
theorem armHigherResidueCells_no_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) {cut : ℚ}
    (hcut : cut ∈ armHigherResidueCuts D M x) : cut ≤ I.lo ∨ I.hi ≤ cut := by
  have hcells : I ∈ armHigherConsecutiveCells
      ((armHigherResidueCuts D M x).foldr armHigherInsertCut [0, x]) := by
    simpa only [armHigherResidueCells, if_neg (not_le.mpr hx)] using hI
  apply armHigherConsecutiveCells_no_cut
    (armHigherFoldCuts_pairwise (armHigherResidueCuts D M x) [0, x]
      (by simpa using hx)) hcells
  exact (armHigherFoldCuts_mem _ _ cut).mpr (Or.inl hcut)
private theorem armHigherFloor_le_no_cut {x lo hi r s a : ℚ} (hx : 0 < x)
    (hrlo : lo < r) (hrhi : r < hi) (hslo : lo < s) (hshi : s < hi)
    (hcut : ∀ k : ℤ, (k : ℚ) * x + a ≤ lo ∨ hi ≤ (k : ℚ) * x + a) :
    ⌊(r - a) / x⌋ ≤ ⌊(s - a) / x⌋ := by
  by_contra hnot
  have hstep : ⌊(s - a) / x⌋ + 1 ≤ ⌊(r - a) / x⌋ := by omega
  have hstepQ : (⌊(s - a) / x⌋ : ℚ) + 1 ≤ (⌊(r - a) / x⌋ : ℚ) := by
    exact_mod_cast hstep
  have hbelow := (le_div_iff₀ hx).mp (Int.floor_le ((r - a) / x))
  have habove := (div_lt_iff₀ hx).mp (Int.lt_floor_add_one ((s - a) / x))
  have hmul := mul_le_mul_of_nonneg_right hstepQ hx.le
  have hseam := hcut (⌊(s - a) / x⌋ + 1)
  push_cast at hseam
  rcases hseam with hleft | hright
  · linarith only [habove, hslo, hleft]
  · linarith only [hbelow, hmul, hrhi, hright]

/-- Avoiding every translated threshold on an open interval makes the
corresponding integer count constant there. -/
theorem armHigherFloor_eq_no_cut {x lo hi r s a : ℚ} (hx : 0 < x)
    (hrlo : lo < r) (hrhi : r < hi) (hslo : lo < s) (hshi : s < hi)
    (hcut : ∀ k : ℤ, (k : ℚ) * x + a ≤ lo ∨ hi ≤ (k : ℚ) * x + a) :
    ⌊(r - a) / x⌋ = ⌊(s - a) / x⌋ :=
  le_antisymm (armHigherFloor_le_no_cut hx hrlo hrhi hslo hshi hcut)
    (armHigherFloor_le_no_cut hx hslo hshi hrlo hrhi hcut)
private theorem armHigherResidue_add_intMul {x : ℚ} (hx : 0 < x) (a : ℚ) (k : ℤ) :
    armHigherResidue x (a + (k : ℚ) * x) = armHigherResidue x a := by
  have hquot : (a + (k : ℚ) * x) / x = a / x + (k : ℚ) := by
    field_simp [hx.ne']
    <;> ring
  unfold armHigherResidue
  rw [hquot, Int.floor_add_intCast]
  push_cast
  ring

private theorem armHigherResidue_eq_self {x a : ℚ} (hx : 0 < x)
    (ha : 0 ≤ a) (hax : a < x) : armHigherResidue x a = a := by
  have hfloor : ⌊a / x⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa only [Int.cast_zero] using div_nonneg ha hx.le
    · simpa only [Int.cast_zero, zero_add] using
        ((div_lt_iff₀ hx).mpr (by simpa only [one_mul] using hax))
  simp only [armHigherResidue, hfloor, Int.cast_zero, zero_mul, sub_zero]

/-- A prefix threshold listed modulo x controls all its translated periods.
The origin threshold is covered by the interval endpoint bounds. -/
theorem armHigherResidueCells_floor_const (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) {a r s : ℚ}
    (hcut : armHigherResidue x a = 0 ∨ armHigherResidue x a ∈ armHigherResidueCuts D M x)
    (hrlo : I.lo < r) (hrhi : r < I.hi) (hslo : I.lo < s) (hshi : s < I.hi) :
    ⌊(r - a) / x⌋ = ⌊(s - a) / x⌋ := by
  obtain ⟨hlo, _, hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hno : armHigherResidue x a ≤ I.lo ∨ I.hi ≤ armHigherResidue x a := by
    rcases hcut with hzero | hcut
    · exact Or.inl (hzero.symm ▸ hlo)
    · exact armHigherResidueCells_no_cut D M u hx hI hcut
  apply armHigherFloor_eq_no_cut hx hrlo hrhi hslo hshi
  intro k
  by_cases hleft : (k : ℚ) * x + a ≤ I.lo
  · exact Or.inl hleft
  · apply Or.inr
    by_contra hright
    have hinsideLo : 0 ≤ a + (k : ℚ) * x := by linarith only [hlo, hleft]
    have hinsideHi : a + (k : ℚ) * x < x := by linarith only [hhi, hright]
    have hrepresentative : armHigherResidue x a = a + (k : ℚ) * x :=
      (armHigherResidue_add_intMul hx a k).symm.trans
        (armHigherResidue_eq_self hx hinsideLo hinsideHi)
    rw [hrepresentative] at hno
    rcases hno with hbefore | hafter
    · linarith only [hbefore, hleft]
    · linarith only [hafter, hright]
/-- A strict residue interval between two consecutive prefix thresholds has
one prefix count. The interval endpoints may themselves be thresholds. -/
theorem armHigherPrefixCount_between {x lo hi residue shift : ℚ} (hx : 0 < x)
    {count : ℤ} (period : ℕ) (hlo : lo < residue) (hhi : residue < hi)
    (hleft : (count : ℚ) * x ≤ lo + shift)
    (hright : hi + shift ≤ ((count : ℚ) + 1) * x) :
    ⌊((period : ℚ) * x + residue + shift) / x⌋ = (period : ℤ) + count := by
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hx).mpr
    push_cast
    nlinarith only [hleft, hlo]
  · apply (div_lt_iff₀ hx).mpr
    push_cast
    nlinarith only [hright, hhi]

/-- Comparing prefix counts suffices to compare either coefficient and either
its value or its derivative. This is an internal arithmetic identity; the
native bound will obtain the counts from the design's residue cuts. -/
theorem armHigherPrefixDigit_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x y residue other : ℚ) (period : ℕ) (first derivative : Bool)
    (hcount : ∀ t ∈ D.collectedTerms,
      ⌊((period : ℚ) * x + residue - armModeRankMove M 1 + armModeRankMove M t.1) / x +
        1 - (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den⌋ =
      ⌊((period : ℚ) * y + other - armModeRankMove M 1 + armModeRankMove M t.1) / y +
        1 - (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den⌋) :
    armHigherPrefixDigit D M u x residue period first derivative =
      armHigherPrefixDigit D M u y other period first derivative := by
  unfold armHigherPrefixDigit
  dsimp only
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [hcount t (List.mem_filter.mp ht).1]

private theorem armHigherUnitPhase (u : ℕ) :
    (lownerLambdaPoleIndex 1 u : ℚ) / (1 : ℚ).den = 1 := by
  obtain ⟨hpos, hle⟩ := lownerLambdaPoleIndex_bounds (1 : ℚ) u
  have hle' : lownerLambdaPoleIndex 1 u ≤ 1 := by simpa only [Rat.den_one] using hle
  have hindex : lownerLambdaPoleIndex 1 u = 1 := by omega
  norm_num [hindex]

private theorem armHigherHalfPhase (u : ℕ) (hu : u.Coprime 2) :
    (lownerLambdaPoleIndex (1 / 2) u : ℚ) / (1 / 2 : ℚ).den = 1 / 2 := by
  obtain ⟨hpos, hle⟩ := lownerLambdaPoleIndex_bounds (1 / 2 : ℚ) u
  have hle' : lownerLambdaPoleIndex (1 / 2) u ≤ 2 := by norm_num at hle ⊢; exact hle
  have hden : (1 / 2 : ℚ).den = 2 := by norm_num
  have hcop : u.Coprime (1 / 2 : ℚ).den := by rw [hden]; exact hu
  have hspec := lownerLambdaPoleIndex_spec (1 / 2 : ℚ) hcop
  have hnum : (1 / 2 : ℚ).num = 1 := by norm_num
  simp only [hnum] at hspec
  letI : Fact (1 < (1 / 2 : ℚ).den) := ⟨by rw [hden]; decide⟩
  have htwoCast : ((2 : ℕ) : ZMod (1 / 2 : ℚ).den) = 0 := by
    calc
      ((2 : ℕ) : ZMod (1 / 2 : ℚ).den) =
          ((1 / 2 : ℚ).den : ZMod (1 / 2 : ℚ).den) :=
        congrArg (fun j : ℕ => (j : ZMod (1 / 2 : ℚ).den)) hden.symm
      _ = 0 := ZMod.natCast_self _
  have hindex : lownerLambdaPoleIndex (1 / 2) u = 1 := by
    by_contra hne
    have htwo : lownerLambdaPoleIndex (1 / 2) u = 2 := by omega
    rw [htwo, htwoCast, mul_zero, Int.cast_one] at hspec
    exact zero_ne_one hspec
  norm_num [hindex]

/-- On the structured support, every prefix threshold is either the period
origin or the half-pole cut already emitted by the formula. Reduced prime
parity is essential to identify the half phase. -/
theorem armHigherPrefixThreshold_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hu : u.Coprime 2) (hSupport : armHigherStructuredSupport D) (x : ℚ)
    {t : ℚ × ℕ × ℚ} (ht : t ∈ D.collectedTerms) (hx : 0 < x) :
    let a := armModeRankMove M 1 - armModeRankMove M t.1 +
      ((lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den) * x
    armHigherResidue x a = 0 ∨ armHigherResidue x a ∈ armHigherResidueCuts D M x := by
  dsimp only
  rcases hSupport.2.2 t ht with hunit | ⟨_, hhalf, _⟩
  · apply Or.inl
    rw [hunit, armHigherUnitPhase]
    have ha : armModeRankMove M 1 - armModeRankMove M 1 + 1 * x = x := by ring
    rw [ha]
    simp only [armHigherResidue, div_self hx.ne', Int.floor_one, Int.cast_one, one_mul, sub_self]
  · apply Or.inr
    have hshift : (1 / 2 : ℚ) ∈ D.shifts := by
      apply List.mem_eraseDups.mpr
      exact List.mem_map.mpr ⟨t, ht, hhalf⟩
    have ha : armModeRankMove M 1 - armModeRankMove M t.1 +
        ((lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den) * x =
        x / 2 + armModeRankMove M 1 - armModeRankMove M (1 / 2) := by
      rw [hhalf, armHigherHalfPhase u hu]
      ring
    rw [ha]
    unfold armHigherResidueCuts
    apply List.mem_map.mpr
    refine ⟨x / 2 + armModeRankMove M 1 - armModeRankMove M (1 / 2), ?_, rfl⟩
    apply List.mem_append_right
    have hcontains : D.shifts.contains (1 / 2) = true := List.contains_iff_mem.mpr hshift
    simp only [hcontains, Bool.true_eq, if_true, List.mem_singleton]

/-- The termwise floor-count identity used by the aggregate digit constancy. -/
private theorem armHigherPrefixCount_in_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hu : u.Coprime 2) (hSupport : armHigherStructuredSupport D)
    {x : ℚ} (hx : 0 < x) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) {r s : ℚ}
    (hrlo : I.lo < r) (hrhi : r < I.hi) (hslo : I.lo < s) (hshi : s < I.hi)
    (period : ℕ) (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
    ⌊((period : ℚ)*x+r-armModeRankMove M 1+armModeRankMove M t.1)/x+1-
      (lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den⌋ =
    ⌊((period : ℚ)*x+s-armModeRankMove M 1+armModeRankMove M t.1)/x+1-
      (lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den⌋ := by
  let a := armModeRankMove M 1 - armModeRankMove M t.1 +
    ((lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den) * x
  have hfloor := armHigherResidueCells_floor_const D M u hx hI
    (armHigherPrefixThreshold_cut D M u hu hSupport x ht hx) hrlo hrhi hslo hshi
  have hform (z : ℚ) :
      ((period : ℚ) * x + z - armModeRankMove M 1 + armModeRankMove M t.1) / x +
        1 - (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den =
      (z - a) / x + (((period : ℤ) + 1 : ℤ) : ℚ) := by
    dsimp only [a]
    push_cast
    field_simp [hx.ne']
    <;> ring
  rw [hform r, hform s, Int.floor_add_intCast, Int.floor_add_intCast, hfloor]

/-- The actual prefix formula is constant throughout every emitted residue
interval, for both coefficients and both derivative choices. -/
theorem armHigherPrefixDigit_in_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hu : u.Coprime 2) (hSupport : armHigherStructuredSupport D)
    {x : ℚ} (hx : 0 < x) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) {r s : ℚ}
    (hrlo : I.lo < r) (hrhi : r < I.hi) (hslo : I.lo < s) (hshi : s < I.hi)
    (period : ℕ) (first derivative : Bool) :
    armHigherPrefixDigit D M u x r period first derivative =
      armHigherPrefixDigit D M u x s period first derivative := by
  apply armHigherPrefixDigit_congr
  intro t ht
  exact armHigherPrefixCount_in_cell D M u hu hSupport hx hI
    hrlo hrhi hslo hshi period t ht
/-- Once the two prefix coefficients and derivatives agree at corresponding
cell midpoints, the polynomial pivot entry agrees, including the probe. -/
theorem armHigherPivotEntry_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x y : ℚ) (Q : ArmHigherPivotShape) (I J : ArmHigherResidueCell)
    (hDigit : ∀ period first derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid I) period first derivative =
        armHigherPrefixDigit D M u y (armHigherCellMid J) period first derivative)
    (first : Bool) (i j : ℕ) :
    armHigherPivotEntry D M u x Q I first i j =
      armHigherPivotEntry D M u y Q J first i j := by
  unfold armHigherPivotEntry
  dsimp only
  simp only [hDigit]

/-- Corresponding residue cells have identical leading determinant
polynomials when all their prefix counts agree. Endpoints need not agree. -/
theorem armHigherPivotDet_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x y : ℚ) (Q : ArmHigherPivotShape) (I J : ArmHigherResidueCell)
    (hDigit : ∀ period first derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid I) period first derivative =
        armHigherPrefixDigit D M u y (armHigherCellMid J) period first derivative)
    (parity : Bool) :
    armHigherPivotDet D M u x Q I parity = armHigherPivotDet D M u y Q J parity := by
  unfold armHigherPivotDet armHigherLocalPivot
  dsimp only
  congr 1
  funext i j
  exact armHigherPivotEntry_congr D M u x y Q I J hDigit false _ _

/-- Every rational retained at one sampled pivot block is among the fixed
specialization data. This does not assert chamber correspondence. -/
private theorem armHigherLocalRationals_mem_fixed (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (parity : Bool)
    (hu : u ∈ lownerArmUnits D.shifts) (hx : x ∈ armHigherPivotSamples D M u)
    (hQ : Q ∈ armHigherPivots D M u x) (hI : I ∈ armHigherResidueCells D M u x)
    {q : ℚ} (hq : q ∈ armHigherLocalRationals D M u x Q I parity) :
    q ∈ armHigherFixedRationals D M := by
  apply List.mem_toFinset.mpr
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨u, hu, List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨Q, hQ,
    List.mem_flatMap.mpr ⟨I, hI, List.mem_flatMap.mpr ⟨parity, ?_, hq⟩⟩⟩⟩⟩
  cases parity <;> simp

/-- Both sampled prefix coefficients, with or without differentiation,
are retained in the fixed prime-exception data. -/
theorem armHigherPrefixDigit_mem_fixed (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell)
    (hu : u ∈ lownerArmUnits D.shifts) (hx : x ∈ armHigherPivotSamples D M u)
    (hQ : Q ∈ armHigherPivots D M u x) (hI : I ∈ armHigherResidueCells D M u x)
    (period : ℕ) (hperiod : period <
      max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
        (Q.principalPeriods + Q.alternatingPeriods)) (first derivative : Bool) :
    armHigherPrefixDigit D M u x (armHigherCellMid I) period first derivative ∈
      armHigherFixedRationals D M := by
  have hdigit : armHigherPrefixDigit D M u x (armHigherCellMid I) period first derivative ∈
      (List.range (max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
        (Q.principalPeriods + Q.alternatingPeriods))).flatMap (fun j =>
        [false, true].flatMap (fun f => [false, true].map (fun d =>
          armHigherPrefixDigit D M u x (armHigherCellMid I) j f d))) := by
    apply List.mem_flatMap.mpr
    refine ⟨period, List.mem_range.mpr hperiod, List.mem_flatMap.mpr ⟨first, ?_, ?_⟩⟩
    · cases first <;> simp
    · apply List.mem_map.mpr
      refine ⟨derivative, ?_, rfl⟩
      cases derivative <;> simp
  apply armHigherLocalRationals_mem_fixed D M u x Q I false hu hx hQ hI
  simp only [armHigherLocalRationals, List.mem_append]
  tauto

/-- Each nonzero leading determinant coefficient at a sampled block is in
the fixed specialization data, independently of a choice of witness coefficient. -/
theorem armHigherPivotDet_coeff_mem_fixed (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (parity : Bool)
    (hu : u ∈ lownerArmUnits D.shifts) (hx : x ∈ armHigherPivotSamples D M u)
    (hQ : Q ∈ armHigherPivots D M u x) (hI : I ∈ armHigherResidueCells D M u x)
    (i : ℕ) (hi : (armHigherPivotDet D M u x Q I parity).coeff i ≠ 0) :
    (armHigherPivotDet D M u x Q I parity).coeff i ∈ armHigherFixedRationals D M := by
  have hcoeff : (armHigherPivotDet D M u x Q I parity).coeff i ∈
      armHigherPolynomialRationals (armHigherPivotDet D M u x Q I parity) := by
    apply List.mem_map.mpr
    exact ⟨i, Finset.mem_toList.mpr (Polynomial.mem_support_iff.mpr hi), rfl⟩
  apply armHigherLocalRationals_mem_fixed D M u x Q I parity hu hx hQ hI
  simp only [armHigherLocalRationals, List.mem_append]
  exact Or.inr hcoeff

/-- Residues at which the fixed cut geometry may differ from the physical
one, together with the residues of the shifted paired deletions. -/
noncomputable def armHigherPivotBadResidues (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (deleted : List ℕ) : Finset ℤ :=
  let x : ℚ := (p : ℚ) / n
  let cuts := (0 :: x :: armHigherResidueCuts D M x).toFinset
  let G := armModeMoveAt M n 1
  armResidueBad cuts n p 4 (deleted.map (· + G))

theorem armHigherPivotBadResidues_card (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (deleted : List ℕ) :
    (armHigherPivotBadResidues D M n p deleted).card ≤ 54 + deleted.length := by
  unfold armHigherPivotBadResidues
  apply (armResidueBad_card _ _ _ _ _).trans
  have hcuts := armHigherResidueCuts_length D M ((p : ℚ) / n)
  have hset := List.toFinset_card_le (0 :: ((p : ℚ) / n) :: armHigherResidueCuts D M ((p : ℚ) / n))
  simp only [List.length_cons] at hset
  simp only [List.length_map]
  omega

/-- The physical pivot labels are shifted by the integer unit move. The
three interval endpoints differ from their fixed affine cuts by at most
one, one and three labels respectively. -/
theorem armHigherPivotRoundedCuts (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (hM : M.Covers D.shifts) :
    let G := armModeMoveAt M n 1
    let S := armModeSuffixAt M n
    let g := armModeRankMove M 1
    let s := armModeRankSuffix M
    |(G : ℚ) - n * g| ≤ 1 ∧
      |((G + n : ℕ) : ℚ) - n * (g + 1)| ≤ 1 ∧
      |((G + n + 2 * S : ℕ) : ℚ) - n * (g + 1 + 2 * s)| ≤ 3 := by
  dsimp only
  have hg : 0 ≤ armModeRankMove M 1 * (n : ℚ) :=
    mul_nonneg (armModeRankMove_nonneg M hM 1) (Nat.cast_nonneg n)
  have hs : 0 ≤ armModeRankSuffix M * (n : ℚ) :=
    mul_nonneg (armModeRankSuffix_pos M hM).le (Nat.cast_nonneg n)
  have hglo := Nat.floor_le hg
  have hghi := Nat.lt_floor_add_one (armModeRankMove M 1 * (n : ℚ))
  have hslo := Nat.floor_le hs
  have hshi := Nat.lt_floor_add_one (armModeRankSuffix M * (n : ℚ))
  change (armModeMoveAt M n 1 : ℚ) ≤ _ at hglo
  change armModeRankMove M 1 * (n : ℚ) < (armModeMoveAt M n 1 : ℚ) + 1 at hghi
  change (armModeSuffixAt M n : ℚ) ≤ _ at hslo
  change armModeRankSuffix M * (n : ℚ) < (armModeSuffixAt M n : ℚ) + 1 at hshi
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, abs_le, mul_add, mul_one]
  constructor
  · constructor <;> linarith only [hglo, hghi]
  constructor
  · constructor <;> linarith only [hglo, hghi]
  · constructor <;> linarith only [hglo, hghi, hslo, hshi]

/-- A wide enough cut margin preserves the strict classification and its
closed complement under physical rounding. -/
theorem armHigherPivotRoundedCut_lt {w cut physical B : ℚ}
    (hr : |physical - cut| ≤ B) (hw : B < |w - cut|) :
    w < physical ↔ w < cut := by
  obtain ⟨hrlo, hrhi⟩ := abs_le.mp hr
  by_cases h : w < cut
  · rw [abs_of_neg (sub_neg.mpr h)] at hw
    exact ⟨fun _ => h, fun _ => by linarith only [hrlo, hw]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hw
    exact ⟨fun H => False.elim (by linarith only [H, hrhi, hw]), fun H => (h H).elim⟩

/-- The residue margin also protects every translated period of that cut.
For the two adjacent periods, the margins at the origin and period endpoint
give the protection. -/
theorem armHigherPivotPeriod_margin {p w cut B : ℚ} (period : ℤ)
    (hp : 0 < p) (hB : 0 ≤ B) (hlo : B < w) (hhi : w + B < p)
    (hcut : B < |w - (cut - (⌊cut / p⌋ : ℚ) * p)|) :
    B < |(period : ℚ) * p + w - cut| := by
  let j := ⌊cut / p⌋
  have hjlo : (j : ℚ) * p ≤ cut := (le_div_iff₀ hp).mp (Int.floor_le (cut / p))
  have hjhi : cut < ((j : ℚ) + 1) * p := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (cut / p))
  rcases lt_trichotomy period j with hbefore | hsame | hafter
  · have hstep : ((period : ℚ) + 1) ≤ (j : ℚ) := by exact_mod_cast (show period + 1 ≤ j by omega)
    have hmul := mul_le_mul_of_nonneg_right hstep hp.le
    have ht : (period : ℚ) * p + w - cut < 0 := by nlinarith only [hmul, hjlo, hhi, hB]
    rw [abs_of_neg ht]
    nlinarith only [hmul, hjlo, hhi]
  · subst period
    convert hcut using 2 <;> ring
  · have hstep : (j : ℚ) + 1 ≤ (period : ℚ) := by exact_mod_cast (show j + 1 ≤ period by omega)
    have hmul := mul_le_mul_of_nonneg_right hstep hp.le
    have ht : 0 ≤ (period : ℚ) * p + w - cut := by nlinarith only [hmul, hjhi, hlo, hB]
    rw [abs_of_nonneg ht]
    nlinarith only [hmul, hjhi, hlo]

/-- Scaling the rational residue cut by the common rank yields exactly the
representative of the scaled cut modulo the prime period. -/
theorem armHigherPivotScale_cut {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (cut : ℚ) :
    (n : ℚ) * (cut - (⌊cut / ((p : ℚ) / n)⌋ : ℚ) * ((p : ℚ) / n)) =
      (n : ℚ) * cut - (⌊((n : ℚ) * cut) / p⌋ : ℚ) * (p : ℚ) := by
  have hN : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hP : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hquot : cut / ((p : ℚ) / n) = ((n : ℚ) * cut) / p := by
    field_simp
    <;> ring
  rw [hquot]
  field_simp
  <;> ring



/-- The actual unshifted-origin signed prefix at a translated label.
Negative endpoints occur only in the virtual portion of a pivot. -/
def armHigherNativePrefix (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (derivative : Bool) (w : ℕ) : ℚ :=
  (D.collectedTerms.map fun (t : ℚ × ℕ × ℚ) =>
    let j := t.2.1
    translatedLownerPrefix t.1 (if derivative then -(j : ℚ) * t.2.2 else t.2.2)
      (j + if derivative then 1 else 0)
      ((w : ℤ) - (armModeMoveAt M n 1 : ℤ) + (armModeMoveAt M n t.1 : ℤ))).sum

/-- At a physical label the signed native prefix is exactly the existing
translated physical prefix. Deletions affect labels, not this identity. -/
private theorem armHigherNativePrefix_physical (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (derivative : Bool) (t : ℕ) :
    armHigherNativePrefix D M n derivative (t + armModeMoveAt M n 1) =
      translatedLownerPhysicalPrefix (armNativePolarSource D) (armNativePolarParams D M n)
        0 derivative t := by
  let f (a : ℚ × ℕ × ℚ) : ℚ :=
    translatedLownerPrefix a.1 (if derivative then -(a.2.1 : ℚ) * a.2.2 else a.2.2)
      (a.2.1 + if derivative then 1 else 0)
      (((t + armModeMoveAt M n 1 : ℕ) : ℤ) - (armModeMoveAt M n 1 : ℤ) +
        (armModeMoveAt M n a.1 : ℤ))
  unfold armHigherNativePrefix translatedLownerPhysicalPrefix
  rw [native_geometry]
  dsimp only [armNativePolarSource]
  change (D.collectedTerms.map f).sum = (D.collectedTerms.zipIdx.map _).sum
  congr 1
  calc
    _ = D.collectedTerms.zipIdx.map (f ∘ Prod.fst) := by
      rw [← List.map_map, List.zipIdx_map_fst]
    _ = _ := by
      apply List.map_congr_left
      rintro ⟨a, i⟩ ha
      dsimp only [f, Function.comp_apply]
      rw [native_move D M n ha]
      congr 1
      omega

/-- Convert the list prefix convention to a finite interval sum. -/
private theorem armHigherRange_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  simpa only [List.toFinset_range] using
    (List.sum_toFinset f (List.nodup_range (n := n))).symm

/-- Reflection of a half-shifted signed prefix, including endpoint zero. -/
private theorem armHigherHalfPrefix_reflect (c : ℚ) (degree n : ℕ) :
    translatedLownerPrefix (1/2) c degree (-(n : ℤ)) =
      -((-1 : ℚ)^degree * translatedLownerPrefix (1/2) c degree n) := by
  by_cases hn : n = 0
  · subst n
    simp [translatedLownerPrefix]
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hneg : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
  unfold translatedLownerPrefix
  rw [if_neg hneg, if_pos (Int.natCast_nonneg n)]
  simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.toNat_natCast,
    bind_pure_comp, List.map_map, Function.comp_apply]
  change -(((List.range n).map fun i : ℕ => (i : ℚ)).map
    (fun m : ℚ => c / (m + (-(n : ℤ) : ℤ) + 1/2)^degree)).sum =
    -((-1 : ℚ)^degree * (((List.range n).map fun i : ℕ => (i : ℚ)).map
      (fun m : ℚ => c / (m+1/2)^degree)).sum)
  simp only [List.map_map, Function.comp_apply]
  rw [armHigherRange_sum, armHigherRange_sum]
  dsimp only [Function.comp_apply]
  congr 1
  rw [← Finset.sum_range_reflect (fun i : ℕ => c / ((i : ℚ) + 1/2)^degree) n,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hr : ((n - 1 - i : ℕ) : ℚ) + 1/2 = -((i : ℚ) + (-(n : ℤ) : ℤ) + 1/2) := by
    push_cast
    rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [hr, neg_pow ((i : ℚ) + (-(n : ℤ) : ℤ) + 1/2) degree]
  have hunit : ((-1 : ℚ)^degree) * ((-1 : ℚ)^degree) = 1 := by
    rw [← mul_pow]
    norm_num
  have hunitInv : (((-1 : ℚ)^degree)⁻¹) = (-1 : ℚ)^degree := by
    rw [← inv_pow, inv_neg, inv_one]
  simp only [div_eq_mul_inv, mul_inv_rev, hunitInv]
  calc
    _ = (((-1 : ℚ)^degree) * ((-1 : ℚ)^degree)) *
        (c * (((i : ℚ) + (-(n : ℤ) : ℤ) + 1/2)^degree)⁻¹) := by simp only [hunit, one_mul, one_div]
    _ = _ := by ring

/-- The exact pole digit is the leading-term sum at the same pole order. -/
private theorem armHigherPoleDigit_leading (a c : ℚ) (p degree n : ℕ) :
    poleDigit a c p degree n =
      ∑ i ∈ Finset.range n, lownerLambdaLeadingTerm p i degree degree a c := by
  unfold poleDigit
  rw [armHigherRange_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold lownerLambdaLeadingTerm lownerPoleAt poleNumerator
  simp only [true_and]
  split_ifs
  · simp only [div_pow, div_div_eq_mul_div, mul_div_assoc]
  · rfl

/-- A prescribed pole count identifies the exact finite rational digit. -/
private theorem armHigherPoleDigit_count (a c : ℚ) (p u degree n count : ℕ)
    (hp : |a.num| < (p : ℤ)) (hu : u.Coprime a.den) (hpu : p ≡ u [MOD a.den])
    (hnz : ∀ i < n, (a.den : ℤ) * i + a.num ≠ 0)
    (hcut : ∀ k : ℕ, (p : ℚ) * (lownerLambdaPhase a u + k) - a < n ↔ k < count) :
    poleDigit a c p degree n =
      ((List.range count).map fun (k : ℕ) => c / (lownerLambdaPhase a u + (k : ℚ))^degree).sum := by
  have hphase := lownerLambdaPhase_bounds a u
  have hphaseR : (0 : ℝ) < lownerLambdaPhase a u ∧
      (lownerLambdaPhase a u : ℝ) ≤ 1 := by exact_mod_cast hphase
  have hwindow (k : ℕ) :
      (lownerLambdaPhase a u : ℝ) + k <
        (lownerLambdaPhase a u : ℝ)/2 + count ↔ k < count := by
    constructor
    · intro h
      by_contra hn
      have hk : (count : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_not_gt hn)
      linarith only [h, hk, hphaseR.1]
    · intro h
      have hk : (k : ℝ) + 1 ≤ count := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith only [hk, hphaseR.1, hphaseR.2]
  rw [armHigherPoleDigit_leading]
  have hs := lownerLambda_leading_period_sum a c (p := p) (u := u) (t := n)
    (j := count) (e := degree) (m := degree) (w := (lownerLambdaPhase a u : ℝ)/2)
    hp hu hpu (by linarith only [hphaseR.2]) hnz
    (fun k => (hcut k).trans (hwindow k).symm)
  simp only [ite_true, hwindow] at hs
  rw [hs, Finset.sum_range_succ]
  simp only [lt_self_iff_false, ite_false, add_zero]
  rw [armHigherRange_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [if_pos (Finset.mem_range.mp hk), div_eq_mul_inv, inv_pow]

#print axioms armHigherPoleDigit_count
#print axioms armHigherHalfPrefix_reflect
#print axioms armHigherPoleDigit_leading
#print axioms armHigherNativePrefix_physical
/-- Truncate an integral finite polar expansion after its leading and first
coefficients. Every remaining term has valuation at least two. -/
private theorem armHigherTwoDigitExpansion {K : Type*} [Field K] [CharZero K]
    {v : AddValuation K (WithTop ℤ)} {p : ℕ} (hp : p.Prime) (hP : v (p : K) = 1)
    (H extra : ℕ) (hH : 2 ≤ H) (E : K) (digit : ℕ → K)
    (hE : 0 ≤ v E) (hDigit : ∀ j ≤ H, 0 ≤ v (digit j)) :
    (2 : WithTop ℤ) ≤ v ((p : K) ^ (H + extra) *
      (E + ∑ j ∈ Finset.range (H + 1), digit j / (p : K) ^ (j + extra)) -
        digit H - (p : K) * digit (H - 1)) := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hscale (j : ℕ) (hj : j ≤ H) :
      (p : K) ^ (H + extra) * (digit j / (p : K) ^ (j + extra)) =
        (p : K) ^ (H - j) * digit j := by
    rw [show H + extra = (H - j) + (j + extra) by omega, pow_add]
    field_simp [hp0] <;> ring
  have hExpand : (p : K) ^ (H + extra) *
      (E + ∑ j ∈ Finset.range (H + 1), digit j / (p : K) ^ (j + extra)) =
      (p : K) ^ (H + extra) * E +
        ∑ j ∈ Finset.range (H + 1), (p : K) ^ (H - j) * digit j := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact hscale j (by have hh := Finset.mem_range.mp hj; omega)
  have hRange : Finset.range H = Finset.range (H - 1 + 1) :=
    congrArg Finset.range (by omega)
  have hsum : (∑ j ∈ Finset.range (H + 1), (p : K) ^ (H - j) * digit j) =
      (∑ j ∈ Finset.range (H - 1), (p : K) ^ (H - j) * digit j) +
        (p : K) * digit (H - 1) + digit H := by
    rw [Finset.sum_range_succ, hRange, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul, show H - (H - 1) = 1 by omega, pow_one]
  have hRemainder : (p : K) ^ (H + extra) *
      (E + ∑ j ∈ Finset.range (H + 1), digit j / (p : K) ^ (j + extra)) -
        digit H - (p : K) * digit (H - 1) =
      (p : K) ^ (H + extra) * E +
        ∑ j ∈ Finset.range (H - 1), (p : K) ^ (H - j) * digit j := by
    rw [hExpand, hsum]
    ring
  rw [hRemainder]
  have hEbound : (2 : WithTop ℤ) ≤ v ((p : K) ^ (H + extra) * E) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one]
    apply le_trans _ (le_add_of_nonneg_right hE)
    exact_mod_cast (show 2 ≤ H + extra by omega)
  have hSumBound : (2 : WithTop ℤ) ≤
      v (∑ j ∈ Finset.range (H - 1), (p : K) ^ (H - j) * digit j) := by
    apply AddValuation.map_le_sum v
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one]
    apply le_trans _ (le_add_of_nonneg_right (hDigit j (by omega)))
    exact_mod_cast (show 2 ≤ H - j by omega)
  exact (le_min hEbound hSumBound).trans (v.map_add _ _)

/-- The existing physical polar decomposition supplies both actual prefix
coefficients with an error of valuation two, for values and derivatives. -/
private theorem armHigherPhysical_two_digits {K : Type*} [Field K] [CharZero K]
    {v : AddValuation K (WithTop ℤ)} {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (S : CauchyScheme) (P : Copied.CauchyRankParams)
    (k H t : ℕ) (d : Bool) (hH : 2 ≤ H) (hCover : P.Covers S)
    (hShare : translatedLownerSharedMoves S P (P.geometryAt k).commonRank (P.geometryAt k).mode)
    (hOrders : ∀ a ∈ lownerActiveTerms S, a.2 ≤ H)
    (hUnits : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ a.1.den ∧ ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hLarge : P.heightFactor S * (P.geometryAt k).commonRank < p ^ 2)
    (ht : t ≤ (P.geometryAt k).commonRank + 2 * (P.geometryAt k).suffix) :
    (2 : WithTop ℤ) ≤ v ((p : K) ^ (H + if d then 1 else 0) *
        (translatedLownerPhysicalPrefix S P k d t : K) -
      (translatedLownerPolarDigit S P k p H d (t : ℤ) : K) -
        (p : K) * (translatedLownerPolarDigit S P k p (H - 1) d (t : ℤ) : K)) := by
  obtain ⟨E, hE, hEq, hDigits⟩ := physical_polar_split_of hp hpv S P k H t d
    hCover hShare hOrders hUnits hLarge ht
  rw [hEq]
  simpa only [powerFor] using armHigherTwoDigitExpansion hp hP H (if d then 1 else 0)
    hH E (fun j => (translatedLownerPolarDigit S P k p j d (t : ℤ) : K)) hE hDigits

#print axioms armHigherTwoDigitExpansion
#print axioms armHigherPhysical_two_digits
#print axioms armHigherResidueCells_bounds
#print axioms armHigherResidueCells_no_cut
#print axioms armHigherResidueCells_floor_const
#print axioms armHigherPrefixDigit_in_cell
#print axioms armHigherPrefixDigit_mem_fixed
#print axioms armHigherPivotDet_coeff_mem_fixed
#print axioms armHigherPrefixCount_between
#print axioms armHigherPrefixDigit_congr
#print axioms armHigherPivotEntry_congr
#print axioms armHigherPivotDet_congr


private theorem armHigherSignedPrefix_formula (a c : ℚ) (degree : ℕ) (z : ℤ) :
    (if z < 0 then (-1 : ℚ) else 1) *
      ((List.range z.natAbs).map fun (k : ℕ) =>
        c / (a + ((min 0 z + (k : ℤ) : ℤ) : ℚ))^degree).sum =
    translatedLownerPrefix a c degree z := by
  by_cases h0 : 0 ≤ z
  · rw [if_neg (not_lt_of_ge h0), one_mul, min_eq_left h0]
    unfold translatedLownerPrefix
    rw [if_pos h0]
    have hAbs : z.natAbs = z.toNat := by omega
    rw [hAbs]
    simp only [zero_add, Int.cast_natCast, bind_pure_comp]
    change ((List.range z.toNat).map (fun k : ℕ => c / (a + (k : ℚ))^degree)).sum =
      (((List.range z.toNat).map fun k : ℕ => (k : ℚ)).map
        (fun k : ℚ => c / (k+a)^degree)).sum
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp_apply, add_comm]
  · have hn : z < 0 := lt_of_not_ge h0
    rw [if_pos hn, neg_one_mul, min_eq_right hn.le]
    unfold translatedLownerPrefix
    rw [if_neg h0]
    simp only [bind_pure_comp]
    congr 1
    change ((List.range z.natAbs).map (fun k : ℕ =>
      c / (a + ((z + (k : ℤ) : ℤ) : ℚ))^degree)).sum =
      (((List.range z.natAbs).map fun k : ℕ => (k : ℚ)).map
        (fun k : ℚ => c / (k + (z : ℚ)+a)^degree)).sum
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    dsimp only [Function.comp_apply]
    rw [Int.cast_add, Int.cast_natCast]
    congr 2
    ring

#print axioms armHigherSignedPrefix_formula

private theorem armHigherCount_threshold (z : ℚ) (k : ℤ) (hne : z ≠ (k : ℚ)) :
    k < ⌊z+1⌋ ↔ (k : ℚ) < z := by
  rw [Int.lt_floor_iff]
  push_cast
  constructor
  · intro h
    have hk : (k : ℚ) ≤ z := by linarith only [h]
    exact lt_of_le_of_ne hk (Ne.symm hne)
  · intro h
    linarith only [h]

/-- Two rounded displacements and the original source shift give at most
    two labels of error in a translated pole threshold. -/
private theorem armHigherActualPoleCut_close (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hM : M.Covers D.shifts) (n p : ℕ)
    (a phase : ℚ) (k : ℤ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    |((p : ℚ)*(phase+(k : ℚ)) - a + armModeMoveAt M n 1 - armModeMoveAt M n a) -
      ((p : ℚ)*(phase+(k : ℚ)) + n*(armModeRankMove M 1-armModeRankMove M a))| ≤ 2 := by
  have hg0 := Nat.floor_le (mul_nonneg (armModeRankMove_nonneg M hM 1) (Nat.cast_nonneg n))
  have hg1 := Nat.lt_floor_add_one (armModeRankMove M 1 * (n : ℚ))
  have ha0 := Nat.floor_le (mul_nonneg (armModeRankMove_nonneg M hM a) (Nat.cast_nonneg n))
  have ha2 := Nat.lt_floor_add_one (armModeRankMove M a * (n : ℚ))
  change (armModeMoveAt M n 1 : ℚ) ≤ _ at hg0
  change armModeRankMove M 1 * (n : ℚ) < (armModeMoveAt M n 1 : ℚ)+1 at hg1
  change (armModeMoveAt M n a : ℚ) ≤ _ at ha0
  change armModeRankMove M a * (n : ℚ) < (armModeMoveAt M n a : ℚ)+1 at ha2
  rw [abs_le]
  constructor <;> nlinarith only [hg0, hg1, ha0, ha2, ha, ha1]

private theorem armHigherCut_lower_lt {w actual nominal : ℚ}
    (hr : |actual-nominal| ≤ 2) (hAway : 2 < |w-nominal|) :
    actual < w ↔ nominal < w := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hr
  by_cases h : nominal < w
  · rw [abs_of_pos (sub_pos.mpr h)] at hAway
    have ha : actual < w := by linarith only [hhi,hAway]
    simp only [h,ha]
  · have hw : w ≤ nominal := le_of_not_gt h
    rw [abs_of_nonpos (sub_nonpos.mpr hw)] at hAway
    have ha : ¬ actual < w := by linarith only [hlo,hAway]
    simp only [h,ha]
#print axioms armHigherCount_threshold
#print axioms armHigherActualPoleCut_close
#print axioms armHigherCut_lower_lt

private theorem armHigherSinglePole_two_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) (hp : p.Prime) (hP : v (p : K) = 1)
    (H extra order : ℕ) (hH : 2 ≤ H) (hOrder : order ≤ H)
    (F E A : K) (hE : 0 ≤ v E) (hA : 0 ≤ v A)
    (hF : F = E + A/(p : K)^(order+extra)) :
    (2 : WithTop ℤ) ≤ v ((p : K)^(H+extra)*F -
      (if order = H then A else 0) -
      (p : K)*(if order = H-1 then A else 0)) := by
  classical
  let digit (j : ℕ) : K := if j = order then A else 0
  have hDigits (j : ℕ) (hj : j ≤ H) : 0 ≤ v (digit j) := by
    dsimp only [digit]
    split_ifs
    · exact hA
    · simp
  have hsum : (∑ j ∈ Finset.range (H+1), digit j/(p : K)^(j+extra)) =
      A/(p : K)^(order+extra) := by
    rw [Finset.sum_eq_single order]
    · simp only [digit, ite_true]
    · intro j hj hne
      simp only [digit, if_neg hne, zero_div]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have h := armHigherTwoDigitExpansion hp hP H extra hH E digit hE hDigits
  rw [hsum, ← hF] at h
  simpa only [digit, eq_comm] using h
#print axioms armHigherSinglePole_two_digits

private theorem armHigherGoodResidue_period_margin (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n p ω : ℕ) (deleted : List ℕ)
    (hn : 0 < n) (hp : 0 < p) (hω : ω < p)
    (hgood : (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted)
    (cut : ℚ)
    (hcut : armHigherResidue ((p : ℚ)/n) cut ∈
      0 :: ((p : ℚ)/n) :: armHigherResidueCuts D M ((p : ℚ)/n)) (period : ℤ) :
    (4 : ℚ) < |(period : ℚ)*p + ω - n*cut| := by
  have hMargin (c : ℚ)
      (hc : c ∈ 0 :: ((p : ℚ)/n) :: armHigherResidueCuts D M ((p : ℚ)/n)) :
      (4 : ℚ) < |(ω : ℚ) - n*c| := by
    have hr := armResidueBad_margin
      (cuts := (0 :: ((p : ℚ)/n) :: armHigherResidueCuts D M ((p : ℚ)/n)).toFinset)
      (r := n) (p := p) (B := 4) (deleted := deleted.map (· + armModeMoveAt M n 1))
      hgood (List.mem_toFinset.mpr hc)
    exact_mod_cast hr
  have hlo : (4 : ℚ) < ω := by
    have h := hMargin 0 (by simp)
    simpa only [mul_zero, sub_zero, abs_of_nonneg (show (0 : ℚ) ≤ ω from Nat.cast_nonneg ω)] using h
  have hnp : (n : ℚ) * ((p : ℚ)/n) = p := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  have hhi : (ω : ℚ)+4 < p := by
    have h := hMargin ((p : ℚ)/n) (by simp)
    have hle : (ω : ℚ) ≤ p := by exact_mod_cast hω.le
    rw [hnp, abs_of_nonpos (sub_nonpos.mpr hle)] at h
    linarith only [h]
  have hcutMargin := hMargin _ hcut
  have hscale := armHigherPivotScale_cut hn hp cut
  change (n : ℚ) * armHigherResidue ((p : ℚ)/n) cut = _ at hscale
  rw [hscale] at hcutMargin
  exact armHigherPivotPeriod_margin period (by exact_mod_cast hp) (by norm_num)
    hlo hhi hcutMargin
#print axioms armHigherGoodResidue_period_margin
private theorem armHigherNativePole_threshold (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hM : M.Covers D.shifts)
    (hSupport : armHigherStructuredSupport D) (u : ℕ) (hu : u.Coprime 2)
    (n p ω j : ℕ) (deleted : List ℕ) (hn : 0 < n) (hp : 0 < p) (hω : ω < p)
    (hgood : (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (k : ℤ) :
    let x : ℚ := (p : ℚ)/n
    let phase : ℚ := (lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den
    (p : ℚ)*(phase+(k : ℚ))-t.1 <
        ((j*p+ω : ℕ) : ℚ) - armModeMoveAt M n 1 + armModeMoveAt M n t.1 ↔
      k < ⌊((j : ℚ)*x+(ω : ℚ)/n-armModeRankMove M 1+armModeRankMove M t.1)/x+1-phase⌋ := by
  let x : ℚ := (p : ℚ)/n
  let phase : ℚ := (lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den
  let cut := armModeRankMove M 1-armModeRankMove M t.1+phase*x
  let w : ℚ := ((j*p+ω : ℕ) : ℚ)
  let nominal : ℚ := (p : ℚ)*(phase+(k : ℚ))+
    n*(armModeRankMove M 1-armModeRankMove M t.1)
  let actual : ℚ := (p : ℚ)*(phase+(k : ℚ))-t.1+
    armModeMoveAt M n 1-armModeMoveAt M n t.1
  let z : ℚ := ((j : ℚ)*x+(ω : ℚ)/n-armModeRankMove M 1+
    armModeRankMove M t.1)/x-phase
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := hpQ.ne'
  have hx : 0 < x := div_pos hpQ (by exact_mod_cast hn)
  have hcut : armHigherResidue x cut ∈
      0 :: x :: armHigherResidueCuts D M x := by
    have hc := armHigherPrefixThreshold_cut D M u hu hSupport x ht hx
    rcases hc with hc | hc
    · rw [hc]
      simp
    · simp only [List.mem_cons]
      exact Or.inr (Or.inr hc)
  have haway0 := armHigherGoodResidue_period_margin D M n p ω deleted hn hp hω hgood
    cut hcut ((j : ℤ)-k)
  have heq : (((j : ℤ)-k : ℤ) : ℚ)*p+ω-n*cut = w-nominal := by
    dsimp only [cut,w,nominal,x]
    push_cast
    field_simp
    <;> ring
  rw [heq] at haway0
  have hAway : (2 : ℚ) < |w-nominal| := lt_trans (by norm_num) haway0
  have hs : 0 ≤ t.1 ∧ t.1 ≤ 1 := by
    rcases hSupport.2.2 t ht with h | ⟨_,h,_⟩ <;> rw [h] <;> norm_num
  have hclose : |actual-nominal| ≤ 2 :=
    armHigherActualPoleCut_close D M hM n p t.1 phase k hs.1 hs.2
  have hCmp := armHigherCut_lower_lt hclose hAway
  have hzMul : (p : ℚ)*(z-(k : ℚ)) = w-nominal := by
    dsimp only [z,w,nominal,x]
    push_cast
    field_simp
    <;> ring
  have hzne : z ≠ (k : ℚ) := by
    intro he
    rw [he, sub_self, mul_zero] at hzMul
    have heq0 : w-nominal = 0 := hzMul.symm
    rw [heq0, abs_zero] at hAway
    norm_num at hAway
  have hCount := armHigherCount_threshold z k hzne
  have hExpr : ((j : ℚ)*x+(ω : ℚ)/n-armModeRankMove M 1+
      armModeRankMove M t.1)/x+1-phase = z+1 := by dsimp only [z]; ring
  change _ ↔ k < ⌊((j : ℚ)*x+(ω : ℚ)/n-armModeRankMove M 1+
    armModeRankMove M t.1)/x+1-phase⌋
  rw [hExpr, hCount]
  have hactual : (p : ℚ)*(phase+(k : ℚ))-t.1 <
      w-armModeMoveAt M n 1+armModeMoveAt M n t.1 ↔ actual < w := by
    dsimp only [actual]
    constructor <;> intro h <;> linarith only [h]
  rw [hactual, hCmp]
  constructor
  · intro h
    have hm : 0 < (p : ℚ)*(z-(k : ℚ)) := by rw [hzMul]; exact sub_pos.mpr h
    have hz := (mul_pos_iff_of_pos_left hpQ).mp hm
    linarith only [hz]
  · intro h
    have hm := mul_pos hpQ (sub_pos.mpr h)
    rw [hzMul] at hm
    exact sub_pos.mp hm
#print axioms armHigherNativePole_threshold


private theorem armHigherPositivePoleDigit_match (a c : ℚ) (p u degree N : ℕ) (count : ℤ)
    (hp : |a.num| < (p : ℤ)) (hu : u.Coprime a.den) (hpu : p ≡ u [MOD a.den])
    (ha : 0 < a) (hnz : ∀ i < N, (a.den : ℤ)*i+a.num ≠ 0)
    (hCut : ∀ k : ℤ, (p : ℚ)*(lownerLambdaPhase a u+(k : ℚ))-a < N ↔ k < count) :
    poleDigit a c p degree N =
      translatedLownerPrefix (lownerLambdaPhase a u) c degree count := by
  have hp0 : (0 : ℚ) ≤ p := Nat.cast_nonneg p
  have hphase := lownerLambdaPhase_bounds a u
  have hNeg : (p : ℚ)*(lownerLambdaPhase a u+((-1 : ℤ) : ℚ))-a < N := by
    have hm := mul_nonpos_of_nonneg_of_nonpos hp0 (sub_nonpos.mpr hphase.2)
    norm_num only [Int.cast_neg, Int.cast_one] at *
    nlinarith only [hm, ha, Nat.cast_nonneg (α := ℚ) N]
  have hCount0 : 0 ≤ count := by have h := (hCut (-1)).mp hNeg; omega
  have hNat (k : ℕ) : (p : ℚ)*(lownerLambdaPhase a u+k)-a < N ↔ k < count.toNat := by
    have h := hCut (k : ℤ)
    push_cast at h
    exact h.trans (by omega)
  rw [armHigherPoleDigit_count a c p u degree N count.toNat hp hu hpu hnz hNat]
  unfold translatedLownerPrefix
  rw [if_pos hCount0]
  simp only [bind_pure_comp]
  change ((List.range count.toNat).map (fun k : ℕ =>
    c/(lownerLambdaPhase a u+(k : ℚ))^degree)).sum =
    (((List.range count.toNat).map fun k : ℕ => (k : ℚ)).map
      (fun k : ℚ => c/(k+lownerLambdaPhase a u)^degree)).sum
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply, add_comm]

private theorem armHigherNegativeHalf_count (p N : ℕ) (count : ℤ)
    (hp : 0 < p) (hodd : p % 2 = 1)
    (hCut : ∀ k : ℤ, (p : ℚ)*(1/2+(k : ℚ))-1/2 < -(N : ℚ) ↔ k < count) :
    count ≤ 0 ∧ ∀ k : ℕ,
      (p : ℚ)*(1/2+(k : ℚ))-1/2 < N ↔ k < count.natAbs := by
  have hCount : count ≤ 0 := by
    by_contra h
    have hc : (0 : ℤ) < count := by omega
    have ht := (hCut 0).mpr hc
    norm_num at ht
    have hpQ : (1 : ℚ) ≤ p := by exact_mod_cast hp
    nlinarith only [ht, hpQ, Nat.cast_nonneg (α := ℚ) N]
  refine ⟨hCount, ?_⟩
  have hAbs : (count.natAbs : ℤ) = -count := by
    rw [Int.natCast_natAbs, abs_of_nonpos hCount]
  have hpe : p = 2*(p/2)+1 := by omega
  intro k
  let v := p/2+p*k
  have hpos : (p : ℚ)*(1/2+(k : ℚ))-1/2 = (v : ℚ) := by
    dsimp only [v]
    have hpeQ : (p : ℚ) = 2*((p/2 : ℕ) : ℚ)+1 := by exact_mod_cast hpe
    push_cast
    nlinarith only [hpeQ]
  have hneg : (p : ℚ)*(1/2+((-(k : ℤ)-1 : ℤ) : ℚ))-1/2 = -(v : ℚ)-1 := by
    dsimp only [v]
    push_cast
    have hpeQ : (p : ℚ) = 2*((p/2 : ℕ) : ℚ)+1 := by exact_mod_cast hpe
    nlinarith only [hpeQ]
  rw [hpos]
  constructor
  · intro h
    have hv : v < N := by exact_mod_cast h
    have hn : ¬ (p : ℚ)*(1/2+((-(k : ℤ)-1 : ℤ) : ℚ))-1/2 < -(N : ℚ) := by
      rw [hneg]
      exact_mod_cast (show ¬ -(v : ℤ)-1 < -(N : ℤ) by omega)
    have hnC : ¬ -(k : ℤ)-1 < count := fun hc => hn ((hCut _).mpr hc)
    omega
  · intro h
    by_contra hv
    have hv' : N ≤ v := by exact_mod_cast (le_of_not_gt hv)
    have hn : (p : ℚ)*(1/2+((-(k : ℤ)-1 : ℤ) : ℚ))-1/2 < -(N : ℚ) := by
      rw [hneg]
      exact_mod_cast (show -(v : ℤ)-1 < -(N : ℤ) by omega)
    have hc := (hCut _).mp hn
    omega
#print axioms armHigherPositivePoleDigit_match
#print axioms armHigherNegativeHalf_count
private theorem armHigherNegativeHalfPoleDigit_match (c : ℚ) (p degree N : ℕ) (count : ℤ)
    (hp : 2 ≤ p) (hodd : p % 2 = 1)
    (hCut : ∀ k : ℤ, (p : ℚ)*(1/2+(k : ℚ))-1/2 < -(N : ℚ) ↔ k < count) :
    -((-1 : ℚ)^degree * poleDigit (1/2) c p degree N) =
      translatedLownerPrefix (1/2) c degree count := by
  obtain ⟨hC,hCounts⟩ := armHigherNegativeHalf_count p N count (by omega) hodd hCut
  have hphase : lownerLambdaPhase (1/2) 1 = (1/2 : ℚ) := by
    change (lownerLambdaPoleIndex (1/2) 1 : ℚ)/(1/2 : ℚ).den = 1/2
    exact armHigherHalfPhase 1 (by decide)
  have hpnum : |(1/2 : ℚ).num| < (p : ℤ) := by norm_num; omega
  have hcop : (1 : ℕ).Coprime (1/2 : ℚ).den := by norm_num
  have hmod : p ≡ 1 [MOD (1/2 : ℚ).den] := by
    simpa only [Nat.ModEq, show (1/2 : ℚ).den = 2 by norm_num] using hodd
  have hnz : ∀ i < N, ((1/2 : ℚ).den : ℤ)*i+(1/2 : ℚ).num ≠ 0 := by
    intro i hi
    norm_num
    omega
  have hCutN (k : ℕ) : (p : ℚ)*(lownerLambdaPhase (1/2) 1+k)-1/2 < N ↔
      k < count.natAbs := by rw [hphase]; exact hCounts k
  have hPole := armHigherPoleDigit_count (1/2) c p 1 degree N count.natAbs
    hpnum hcop hmod hnz hCutN
  rw [hphase] at hPole
  have hs := armHigherSignedPrefix_formula (1/2) c degree (count.natAbs : ℤ)
  rw [if_neg (by omega), one_mul, min_eq_left (by omega)] at hs
  simp only [Int.natAbs_natCast, zero_add, Int.cast_natCast] at hs
  have hc : count = -(count.natAbs : ℤ) := by
    have ha : (count.natAbs : ℤ) = -count := by rw [Int.natCast_natAbs, abs_of_nonpos hC]
    omega
  calc
    _ = -((-1 : ℚ)^degree * translatedLownerPrefix (1/2) c degree (count.natAbs : ℤ)) := by
      rw [hPole, hs]
    _ = translatedLownerPrefix (1/2) c degree count := by
      have hr := armHigherHalfPrefix_reflect c degree count.natAbs
      simpa only [← hc] using hr.symm
#print axioms armHigherNegativeHalfPoleDigit_match


private def armHigherSignedPoleDigit (a c : ℚ) (p degree : ℕ) (z : ℤ) : ℚ :=
  if 0 ≤ z then poleDigit a c p degree z.toNat
  else -((-1 : ℚ)^degree * poleDigit a c p degree z.natAbs)

private theorem armHigherSignedPrefix_split {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) (hp : p.Prime) (hpv : PAdicVal v p)
    (a c : ℚ) (degree : ℕ) (z : ℤ) (hSupport : a = 1 ∨ a = 1/2)
    (hUnit : a = 1 → 0 ≤ z) (hc : 0 ≤ v (c : K)) (hDen : ¬ p ∣ a.den)
    (hArg : ∀ i < z.natAbs, poleNumerator a i ≠ 0 ∧
      (poleNumerator a i).natAbs < p^2) :
    ∃ E : ℚ, 0 ≤ v (E : K) ∧
      0 ≤ v (armHigherSignedPoleDigit a c p degree z : K) ∧
      translatedLownerPrefix a c degree z = E +
        armHigherSignedPoleDigit a c p degree z/(p : ℚ)^degree := by
  by_cases hz : 0 ≤ z
  · have hlen : z.toNat = z.natAbs := by omega
    have hArgs : ∀ i < z.toNat, poleNumerator a i ≠ 0 ∧
        (poleNumerator a i).natAbs < p^2 := by simpa only [hlen] using hArg
    have hi := pole_digits_integral hp hpv a c degree z.toNat hc hDen hArgs
    refine ⟨poleRest a c p degree z.toNat, hi.1, ?_, ?_⟩
    · simpa only [armHigherSignedPoleDigit, if_pos hz] using hi.2
    · have he := pole_split hp a c degree z.toNat
      have hez : (z.toNat : ℤ) = z := by omega
      rw [hez] at he
      simpa only [armHigherSignedPoleDigit, if_pos hz] using he
  · have hhalf : a = 1/2 := hSupport.resolve_left (fun h => hz (hUnit h))
    have hn : z < 0 := lt_of_not_ge hz
    have hzabs : z = -(z.natAbs : ℤ) := by
      have hi : (z.natAbs : ℤ) = -z := by rw [Int.natCast_natAbs, abs_of_neg hn]
      omega
    have hi := pole_digits_integral hp hpv a c degree z.natAbs hc hDen hArg
    have hsign (b : ℚ) (hb : 0 ≤ v (b : K)) :
        0 ≤ v ((-((-1 : ℚ)^degree*b) : ℚ) : K) := by
      simpa only [Rat.cast_neg, Rat.cast_mul, Rat.cast_pow, Rat.cast_one,
        AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_pow,
        AddValuation.map_one, nsmul_zero, zero_add] using hb
    refine ⟨-((-1 : ℚ)^degree*poleRest a c p degree z.natAbs), hsign _ hi.1, ?_, ?_⟩
    · simpa only [armHigherSignedPoleDigit, if_neg hz] using hsign _ hi.2
    · have hr : translatedLownerPrefix a c degree z =
          -((-1 : ℚ)^degree*translatedLownerPrefix a c degree (z.natAbs : ℤ)) := by
        have h := armHigherHalfPrefix_reflect c degree z.natAbs
        rw [← hhalf] at h
        simpa only [← hzabs] using h
      rw [hr, pole_split hp a c degree z.natAbs]
      simp only [armHigherSignedPoleDigit, if_neg hz]
      ring
#print axioms armHigherSignedPrefix_split

private theorem armHigherPositivePrefix_two_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (H extra order : ℕ) (hH : 2 ≤ H) (hOrder : order ≤ H)
    (a c : ℚ) (u : ℕ) (z count : ℤ) (hz : 0 ≤ z) (ha : 0 < a)
    (hNum : |a.num| < (p : ℤ)) (hu : u.Coprime a.den) (hpu : p ≡ u [MOD a.den])
    (hc : 0 ≤ v (c : K)) (hDen : ¬ p ∣ a.den)
    (hArg : ∀ i < z.toNat, poleNumerator a i ≠ 0 ∧
      (poleNumerator a i).natAbs < p^2)
    (hCut : ∀ k : ℤ, (p : ℚ)*(lownerLambdaPhase a u+(k : ℚ))-a < (z : ℚ) ↔ k < count) :
    (2 : WithTop ℤ) ≤ v ((p : K)^(H+extra)*
      (translatedLownerPrefix a c (order+extra) z : K) -
      (if order = H then (translatedLownerPrefix (lownerLambdaPhase a u) c (order+extra) count : K) else 0) -
      (p : K)*(if order = H-1 then
        (translatedLownerPrefix (lownerLambdaPhase a u) c (order+extra) count : K) else 0)) := by
  have hez : (z.toNat : ℤ) = z := by omega
  have hezQ : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast hez
  have hCutN (k : ℤ) : (p : ℚ)*(lownerLambdaPhase a u+(k : ℚ))-a < z.toNat ↔ k < count := by
    rw [hezQ]
    exact hCut k
  have hnz (i : ℕ) (hi : i < z.toNat) : (a.den : ℤ)*i+a.num ≠ 0 := (hArg i hi).1
  have hMatch := armHigherPositivePoleDigit_match a c p u (order+extra) z.toNat count
    hNum hu hpu ha hnz hCutN
  have hIntegral := pole_digits_integral hp hpv a c (order+extra) z.toNat hc hDen hArg
  have hSplit := pole_split hp a c (order+extra) z.toNat
  rw [hez] at hSplit
  have hF : (translatedLownerPrefix a c (order+extra) z : K) =
      (poleRest a c p (order+extra) z.toNat : K) +
      (poleDigit a c p (order+extra) z.toNat : K)/(p : K)^(order+extra) := by
    exact_mod_cast hSplit
  have h := armHigherSinglePole_two_digits v p hp hP H extra order hH hOrder
    (translatedLownerPrefix a c (order+extra) z : K)
    (poleRest a c p (order+extra) z.toNat : K)
    (poleDigit a c p (order+extra) z.toNat : K) hIntegral.1 hIntegral.2 hF
  simpa only [hMatch] using h
#print axioms armHigherPositivePrefix_two_digits

private theorem armHigherPrefixBulk_arithmetic (E B n p : ℕ) (hn : 0 < n)
    (hBulk : (8*(E+B+2))^2*n < p^2) :
    E < p ∧ 4*E*n+2*B*p+1 < p^2 ∧ 2 < p := by
  let C := 8*(E+B+2)
  have hCp : C < p := by
    have hle : C^2 ≤ C^2*n := Nat.le_mul_of_pos_right _ hn
    change C^2*n < p^2 at hBulk
    nlinarith
  have hC1 : 1 ≤ C := by dsimp only [C]; omega
  have hE8 : 8*E ≤ C := by dsimp only [C]; omega
  have hCC : C ≤ C^2 := by nlinarith
  have hFirst : 8*E*n < p^2 :=
    (Nat.mul_le_mul_right n (hE8.trans hCC)).trans_lt hBulk
  have hB8 : 8*B+16 ≤ C := by dsimp only [C]; omega
  have hgap : 8*B+16 < p := hB8.trans_lt hCp
  have hp0 : 0 < p := by omega
  have hprod := Nat.mul_lt_mul_of_pos_right hgap hp0
  have hSecond : 8*B*p+4 < p^2 := by nlinarith only [hprod,hp0]
  have hE : E < p := by dsimp only [C] at hCp; omega
  have hp2 : 2 < p := by dsimp only [C] at hCp; omega
  exact ⟨hE, by nlinarith only [hFirst,hSecond], hp2⟩

private theorem armHigherNativeEndpoint_bound (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hSupport : armHigherStructuredSupport D)
    (n w B p : ℕ) (hn : 0 < n)
    (hw : w ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
    ((w : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1).natAbs ≤
      2*armModePrimeEnd D M*n+B*p := by
  obtain ⟨top,htop,htop1,htopH⟩ := hSupport.2.1
  have htopBound := (armModeHeight_bounds D M n hn top htop).2
  rw [htop1] at htopBound
  norm_num at htopBound
  have hterm := (armModeHeight_bounds D M n hn t ht).2
  have hd : 1 ≤ t.1.den := t.1.den_pos
  have hMove : armModeMoveAt M n t.1 ≤ armModePrimeEnd D M*n := by
    have hm := Nat.mul_le_mul_right
      (armModeMoveAt M n t.1+(n+2*armModeSuffixAt M n)) hd
    simp only [one_mul] at hm
    omega
  have hG : armModeMoveAt M n 1 ≤ armModePrimeEnd D M*n := by omega
  have hW : w ≤ armModePrimeEnd D M*n+B*p := by omega
  have hInt : (((w : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1).natAbs : ℤ) ≤
      (2*armModePrimeEnd D M*n+B*p : ℕ) := by
    rw [Int.natCast_natAbs, abs_le]
    have hright : 2*armModePrimeEnd D M*n+B*p = 2*(armModePrimeEnd D M*n)+B*p := by ring
    rw [hright]
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hMoveZ : (armModeMoveAt M n t.1 : ℤ) ≤ ((armModePrimeEnd D M*n : ℕ) : ℤ) := by exact_mod_cast hMove
    have hGZ : (armModeMoveAt M n 1 : ℤ) ≤ ((armModePrimeEnd D M*n : ℕ) : ℤ) := by exact_mod_cast hG
    have hWZ : (w : ℤ) ≤ ((armModePrimeEnd D M*n+B*p : ℕ) : ℤ) := by exact_mod_cast hW
    constructor <;> omega
  exact_mod_cast hInt
#print axioms armHigherPrefixBulk_arithmetic
#print axioms armHigherNativeEndpoint_bound

private theorem armHigherPrimeClass_two (D : TranslatedArmDesign) (p : ℕ)
    (hodd : p % 2 = 1) : (p % armConductor D).Coprime 2 := by
  have htwo : 2 ∣ armConductor D := by
    have h := armFoldDen_dvd (1/2) D.shifts 2 (Or.inl (by norm_num))
    simpa only [show (1/2 : ℚ).den = 2 by norm_num, armConductor, lownerArmConductor] using h
  have hmod := Nat.mod_mod_of_dvd p htwo
  have huodd : (p % armConductor D) % 2 = 1 := hmod.trans hodd
  apply Nat.coprime_two_right.mpr
  exact Nat.odd_iff.mpr huodd

private theorem armHigherPrimeClass_shift (D : TranslatedArmDesign) (p : ℕ)
    (s : ℚ) (hs : s ∈ D.shifts) :
    p ≡ p % armConductor D [MOD s.den] := by
  simpa only [ZMod.val_natCast] using armPrimeClass_modEq D s hs p

private theorem armHigherCoefficientDen_bound (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
    t.2.2.den ≤ armModePrimeEnd D M := by
  simpa only [mul_one] using (armModeHeight_bounds D M 1 (by decide) t ht).1
#print axioms armHigherPrimeClass_two
#print axioms armHigherPrimeClass_shift
#print axioms armHigherCoefficientDen_bound

private theorem armHigherNativePositiveTerm_at {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) (hSupport : armHigherStructuredSupport D)
    (n p ω j B : ℕ) (deleted : List ℕ) (hn : 0 < n) (hp : p.Prime)
    (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (hBulk : (8*(armModePrimeEnd D M+B+2))^2*n < p^2)
    (hω : ω < p) (hgood : (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted)
    (I : ArmHigherResidueCell)
    (hI : I ∈ armHigherResidueCells D M (p % armConductor D) ((p : ℚ)/n))
    (hrlo : I.lo < (ω : ℚ)/n) (hrhi : (ω : ℚ)/n < I.hi)
    (hSpan : j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms)
    (hEnd : 0 ≤ ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1)
    (derivative : Bool) :
    let u := p % armConductor D
    let x : ℚ := (p : ℚ)/n
    let count := ⌊((j : ℚ)*x+armHigherCellMid I-armModeRankMove M 1+
      armModeRankMove M t.1)/x+1-(lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den⌋
    let c := if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2
    let digit := (translatedLownerPrefix (lownerLambdaPhase t.1 u) c
      (t.2.1+if derivative then 1 else 0) count : K)
    (2 : WithTop ℤ) ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0)*
      (translatedLownerPrefix t.1 c (t.2.1+if derivative then 1 else 0)
        (((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1) : K) -
      (if t.2.1 = armHigherOrder D then digit else 0) -
      (p : K)*(if t.2.1 = armHigherOrder D-1 then digit else 0)) := by
  let u := p % armConductor D
  let x : ℚ := (p : ℚ)/n
  let z : ℤ := ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1
  let count := ⌊((j : ℚ)*x+armHigherCellMid I-armModeRankMove M 1+
    armModeRankMove M t.1)/x+1-(lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den⌋
  let c := if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2
  obtain ⟨hEp,hSmall,hp2⟩ := armHigherPrefixBulk_arithmetic (armModePrimeEnd D M) B n p hn hBulk
  have hpodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hu : u.Coprime 2 := armHigherPrimeClass_two D p hpodd
  have hx : 0 < x := div_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  have hBounds := armHigherResidueCells_bounds D M u hx hI
  have hmidlo : I.lo < armHigherCellMid I := by dsimp only [armHigherCellMid]; linarith only [hBounds.2.1]
  have hmidhi : armHigherCellMid I < I.hi := by dsimp only [armHigherCellMid]; linarith only [hBounds.2.1]
  have hCount := armHigherPrefixCount_in_cell D M u hu hSupport hx hI hrlo hrhi hmidlo hmidhi j t ht
  have hCut (k : ℤ) : (p : ℚ)*(lownerLambdaPhase t.1 u+(k : ℚ))-t.1 < (z : ℚ) ↔ k < count := by
    have h := armHigherNativePole_threshold D M hM hSupport u hu n p ω j deleted hn hp.pos hω hgood t ht k
    dsimp only at h
    rw [hCount] at h
    simpa only [z,count,x,lownerLambdaPhase,Int.cast_add,Int.cast_sub,Int.cast_natCast] using h
  have hSource : t.1 = 1 ∨ t.1 = 1/2 := by
    rcases hSupport.2.2 t ht with h | ⟨_,h,_⟩
    · exact Or.inl h
    · exact Or.inr h
  have hPos : (0 : ℚ) < t.1 := by rcases hSource with h | h <;> rw [h] <;> norm_num
  have hNum : |t.1.num| < (p : ℤ) := by rcases hSource with h | h <;> rw [h] <;> norm_num <;> omega
  have hCop : u.Coprime t.1.den := by
    rcases hSource with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num; exact Nat.coprime_two_right.mp hu
  have hShift : t.1 ∈ D.shifts := by
    apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hMod : p ≡ u [MOD t.1.den] := armHigherPrimeClass_shift D p t.1 hShift
  have hDen : ¬ p ∣ t.1.den := by
    intro hd
    have hle := Nat.le_of_dvd t.1.den_pos hd
    rcases hSource with h | h <;> rw [h] at hle <;> norm_num at hle <;> omega
  have hCoeffDen := armHigherCoefficientDen_bound D M t ht
  have hCoeffNot : ¬ p ∣ t.2.2.den := fun hd =>
    (not_le_of_gt (hCoeffDen.trans_lt hEp)) (Nat.le_of_dvd t.2.2.den_pos hd)
  have hCoeff : 0 ≤ v (c : K) := by
    have h := coeff_integral hpv derivative t.2.1 t.2.2 hCoeffNot
    cases derivative <;> simpa only [c,coeffFor,Bool.false_eq_true,ite_false,one_mul,
      Bool.true_eq,ite_true] using h
  have hEndpoint := armHigherNativeEndpoint_bound D M hSupport n (j*p+ω) B p hn hSpan t ht
  have hArg (i : ℕ) (hi : i < z.toNat) : poleNumerator t.1 i ≠ 0 ∧
      (poleNumerator t.1 i).natAbs < p^2 := by
    have hiBound : i < 2*armModePrimeEnd D M*n+B*p := by dsimp only [z] at hi; omega
    rcases hSource with h | h
    · have he : poleNumerator t.1 i = ((i+1 : ℕ) : ℤ) := by rw [h]; norm_num [poleNumerator]
      rw [he,Int.natAbs_natCast]
      constructor
      · exact_mod_cast (show i+1 ≠ 0 by omega)
      · nlinarith only [hiBound,hSmall]
    · have he : poleNumerator t.1 i = ((2*i+1 : ℕ) : ℤ) := by rw [h]; norm_num [poleNumerator]
      rw [he,Int.natAbs_natCast]
      constructor
      · exact_mod_cast (show 2*i+1 ≠ 0 by omega)
      · nlinarith only [hiBound,hSmall]
  have hOrder : t.2.1 ≤ armHigherOrder D := by
    simpa only [List.foldl_map,armHigherOrder] using
      (le_foldl_max_mem (D.collectedTerms.map fun a => a.2.1) 0
        (List.mem_map_of_mem (f := fun a => a.2.1) ht))
  have hH : 2 ≤ armHigherOrder D := by rcases hSupport.1 with h | h <;> omega
  exact armHigherPositivePrefix_two_digits v p hp hpv hP (armHigherOrder D)
    (if derivative then 1 else 0) t.2.1 hH hOrder t.1 c u z count hEnd hPos
    hNum hCop hMod hCoeff hDen hArg hCut
#print axioms armHigherNativePositiveTerm_at

private theorem armHigherUnitPole_count (p ω j : ℕ) (hp : 0 < p) (hω : ω < p) (k : ℤ) :
    (p : ℚ)*(1+(k : ℚ))-1 < ((j*p+ω : ℕ) : ℚ) ↔ k < (j : ℤ) := by
  have hZ : (p : ℤ)*(1+k)-1 < ((j*p+ω : ℕ) : ℤ) ↔ k < (j : ℤ) := by
    have hωZ : (ω : ℤ) < p := by exact_mod_cast hω
    constructor
    · intro h
      by_contra hk
      have hj : (j : ℤ) ≤ k := le_of_not_gt hk
      have hm := mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg p)
      push_cast at h
      nlinarith only [h,hm,hωZ]
    · intro hk
      have hj : k+1 ≤ (j : ℤ) := by omega
      have hm := mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg p)
      push_cast
      nlinarith only [hm,Int.natCast_nonneg ω]
  exact_mod_cast hZ

private theorem armHigherUnitPoleDigit_exact (c : ℚ) (p u degree ω j : ℕ)
    (hp : 2 ≤ p) (hω : ω < p) :
    poleDigit 1 c p degree (j*p+ω) = translatedLownerPrefix 1 c degree (j : ℤ) := by
  have hphase : lownerLambdaPhase 1 u = 1 := armHigherUnitPhase u
  have hnum : |(1 : ℚ).num| < (p : ℤ) := by norm_num; omega
  have hnz : ∀ i < j*p+ω, ((1 : ℚ).den : ℤ)*i+(1 : ℚ).num ≠ 0 := by
    intro i hi
    norm_num
    omega
  have hcut (k : ℤ) : (p : ℚ)*(lownerLambdaPhase 1 u+(k : ℚ))-1 <
      ((j*p+ω : ℕ) : ℚ) ↔ k < (j : ℤ) := by
    rw [hphase]
    exact armHigherUnitPole_count p ω j (by omega) hω k
  have h := armHigherPositivePoleDigit_match 1 c p u degree (j*p+ω) (j : ℤ)
    hnum (by norm_num) (by change p % 1 = u % 1; simp only [Nat.mod_one]) (by norm_num) hnz hcut
  simpa only [hphase] using h

private theorem armHigherSinglePole_one_digit {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) (hp : p.Prime) (hP : v (p : K) = 1)
    (H extra order : ℕ) (hH : 2 ≤ H) (hOrder : order ≤ H)
    (F E A : K) (hE : 0 ≤ v E) (hA : 0 ≤ v A)
    (hF : F = E+A/(p : K)^(order+extra)) :
    (1 : WithTop ℤ) ≤ v ((p : K)^(H+extra)*F-(if order = H then A else 0)) := by
  have ht := armHigherSinglePole_two_digits v p hp hP H extra order hH hOrder F E A hE hA hF
  have hError : (1 : WithTop ℤ) ≤ v ((p : K)^(H+extra)*F-
      (if order = H then A else 0)-(p : K)*(if order = H-1 then A else 0)) :=
    le_trans (by norm_num) ht
  have hFirst : (1 : WithTop ℤ) ≤ v ((p : K)*(if order = H-1 then A else 0)) := by
    split_ifs
    · rw [AddValuation.map_mul,hP]
      exact le_add_of_nonneg_right hA
    · simp
  have h := (le_min hError hFirst).trans (v.map_add _ _)
  convert h using 1 <;> congr 1 <;> ring
#print axioms armHigherUnitPole_count
#print axioms armHigherUnitPoleDigit_exact
#print axioms armHigherSinglePole_one_digit

private theorem armHigherLeadingPrefix_as_sum_nonneg (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (u : ℕ) (x r : ℚ)
    (hx : 0 < x) (hr : 0 ≤ r) (hrx : r < x) (period : ℕ) (derivative : Bool) :
    armHigherPrefixDigit D M u x r period false derivative =
      ((D.collectedTerms.filter fun t => t.2.1 == armHigherOrder D).map fun (t : ℚ × ℕ × ℚ) =>
        translatedLownerPrefix 1 (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2)
          (t.2.1+if derivative then 1 else 0) (period : ℤ)).sum := by
  have hcount : ⌊((period : ℚ)*x+r)/x⌋ = (period : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (le_div_iff₀ hx).mpr
      push_cast
      nlinarith only [hr]
    · apply (div_lt_iff₀ hx).mpr
      push_cast
      nlinarith only [hrx]
  unfold armHigherPrefixDigit
  dsimp only
  simp only [Bool.false_eq_true,ite_false,Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro t ht
  have htmem := (List.mem_filter.mp ht).1
  have horder : t.2.1 = armHigherOrder D := by simpa using (List.mem_filter.mp ht).2
  have hunit : t.1 = 1 := by
    rcases hSupport.2.2 t htmem with h | ⟨hH,_,ho⟩
    · exact h
    · omega
  simp only [hunit,armHigherUnitPhase,sub_add_cancel,add_sub_cancel_right]
  rw [hcount,← horder]
  unfold translatedLownerPrefix
  rw [if_pos (Int.natCast_nonneg period)]
  simp only [Int.toNat_natCast,Int.natAbs_natCast,
    if_neg (show ¬ (period : ℤ) < 0 by omega),one_mul,
    min_eq_left (Int.natCast_nonneg period),Int.cast_zero,zero_add,bind_pure_comp]
  change (((List.range period).map fun k : ℕ => (k : ℤ)).map
      (fun k : ℤ => (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2) /
        (1+(k : ℚ))^(t.2.1+if derivative then 1 else 0))).sum =
    (((List.range period).map fun k : ℕ => (k : ℚ)).map
      (fun k : ℚ => (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2) /
        (k+1)^(t.2.1+if derivative then 1 else 0))).sum
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply,Int.cast_natCast,add_comm]
#print axioms armHigherLeadingPrefix_as_sum_nonneg


private theorem armHigherLeadingPrefix_as_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (u : ℕ) (x r : ℚ)
    (hx : 0 < x) (hr : 0 < r) (hrx : r < x) (period : ℕ) (derivative : Bool) :
    armHigherPrefixDigit D M u x r period false derivative =
      ((D.collectedTerms.filter fun t => t.2.1 == armHigherOrder D).map fun (t : ℚ × ℕ × ℚ) =>
        translatedLownerPrefix 1 (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2)
          (t.2.1+if derivative then 1 else 0) (period : ℤ)).sum := by
  exact armHigherLeadingPrefix_as_sum_nonneg D M hSupport u x r hx hr.le hrx period derivative
#print axioms armHigherLeadingPrefix_as_sum

private theorem armHigherStructuredArguments (a : ℚ) (hSource : a = 1 ∨ a = 1/2)
    (z : ℤ) (E B n p : ℕ) (hEndpoint : z.natAbs ≤ 2*E*n+B*p)
    (hSmall : 4*E*n+2*B*p+1 < p^2) :
    ∀ i < z.natAbs, poleNumerator a i ≠ 0 ∧ (poleNumerator a i).natAbs < p^2 := by
  intro i hi
  have hiBound : i < 2*E*n+B*p := hi.trans_le hEndpoint
  rcases hSource with h | h
  · have he : poleNumerator a i = ((i+1 : ℕ) : ℤ) := by rw [h]; norm_num [poleNumerator]
    rw [he,Int.natAbs_natCast]
    constructor
    · exact_mod_cast (show i+1 ≠ 0 by omega)
    · nlinarith only [hiBound,hSmall]
  · have he : poleNumerator a i = ((2*i+1 : ℕ) : ℤ) := by rw [h]; norm_num [poleNumerator]
    rw [he,Int.natAbs_natCast]
    constructor
    · exact_mod_cast (show 2*i+1 ≠ 0 by omega)
    · nlinarith only [hiBound,hSmall]

private theorem armHigherNativeLeadingTerm_at {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (n p ω j B : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (hBulk : (8*(armModePrimeEnd D M+B+2))^2*n < p^2) (hω : ω < p)
    (hSpan : j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (derivative : Bool) :
    let c := if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2
    let F := (translatedLownerPrefix t.1 c (t.2.1+if derivative then 1 else 0)
      (((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1) : K)
    let leading := if t.2.1 = armHigherOrder D then
      (translatedLownerPrefix 1 c (t.2.1+if derivative then 1 else 0) (j : ℤ) : K) else 0
    (1 : WithTop ℤ) ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0)*F-leading) ∧
      0 ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0)*F) := by
  let z : ℤ := ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1
  let c := if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2
  let degree := t.2.1+if derivative then 1 else 0
  let A := armHigherSignedPoleDigit t.1 c p degree z
  obtain ⟨hEp,hSmall,hp2⟩ := armHigherPrefixBulk_arithmetic (armModePrimeEnd D M) B n p hn hBulk
  have hSource : t.1 = 1 ∨ t.1 = 1/2 := by
    rcases hSupport.2.2 t ht with h | ⟨_,h,_⟩
    · exact Or.inl h
    · exact Or.inr h
  have hDen : ¬ p ∣ t.1.den := by
    intro hd
    have hle := Nat.le_of_dvd t.1.den_pos hd
    rcases hSource with h | h <;> rw [h] at hle <;> norm_num at hle <;> omega
  have hCoeffDen := armHigherCoefficientDen_bound D M t ht
  have hCoeffNot : ¬ p ∣ t.2.2.den := fun hd =>
    (not_le_of_gt (hCoeffDen.trans_lt hEp)) (Nat.le_of_dvd t.2.2.den_pos hd)
  have hCoeff : 0 ≤ v (c : K) := by
    have h := coeff_integral hpv derivative t.2.1 t.2.2 hCoeffNot
    cases derivative <;> simpa only [c,coeffFor,Bool.false_eq_true,ite_false,one_mul,
      Bool.true_eq,ite_true] using h
  have hEndpoint := armHigherNativeEndpoint_bound D M hSupport n (j*p+ω) B p hn hSpan t ht
  have hArgs := armHigherStructuredArguments t.1 hSource z (armModePrimeEnd D M) B n p hEndpoint hSmall
  have hUnit : t.1 = 1 → 0 ≤ z := by intro h; dsimp only [z]; rw [h]; omega
  obtain ⟨E,hE,hA,hSplit⟩ := armHigherSignedPrefix_split v p hp hpv t.1 c degree z
    hSource hUnit hCoeff hDen hArgs
  have hOrder : t.2.1 ≤ armHigherOrder D := by
    simpa only [List.foldl_map,armHigherOrder] using
      (le_foldl_max_mem (D.collectedTerms.map fun a => a.2.1) 0
        (List.mem_map_of_mem (f := fun a => a.2.1) ht))
  have hH : 2 ≤ armHigherOrder D := by rcases hSupport.1 with h | h <;> omega
  have hF : (translatedLownerPrefix t.1 c degree z : K) = (E : K)+(A : K)/(p : K)^degree := by
    exact_mod_cast hSplit
  have hCompare := armHigherSinglePole_one_digit v p hp hP (armHigherOrder D)
    (if derivative then 1 else 0) t.2.1 hH hOrder
    (translatedLownerPrefix t.1 c degree z : K) (E : K) (A : K) hE hA hF
  have hNormalized : 0 ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0)*
      (translatedLownerPrefix t.1 c degree z : K)) := by
    have hLead : 0 ≤ v (if t.2.1 = armHigherOrder D then (A : K) else 0) := by
      split_ifs
      · exact hA
      · simp
    have he := (le_min ((by norm_num : (0 : WithTop ℤ) ≤ 1).trans hCompare) hLead).trans (v.map_add _ _)
    convert he using 1 <;> congr 1 <;> ring
  refine ⟨?_,hNormalized⟩
  by_cases hTop : t.2.1 = armHigherOrder D
  · have hunit : t.1 = 1 := by
      rcases hSupport.2.2 t ht with h | ⟨hH2,_,hOrder1⟩
      · exact h
      · omega
    have hz : z = ((j*p+ω : ℕ) : ℤ) := by dsimp only [z]; rw [hunit]; omega
    have hMatch : A = translatedLownerPrefix 1 c degree (j : ℤ) := by
      dsimp only [A]
      rw [hunit,hz,armHigherSignedPoleDigit,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
      exact armHigherUnitPoleDigit_exact c p 0 degree ω j (by omega) hω
    simpa only [c,degree,z,hTop,ite_true,hMatch] using hCompare
  · simpa only [hTop,ite_false] using hCompare
#print axioms armHigherStructuredArguments
#print axioms armHigherNativeLeadingTerm_at

private theorem armHigherNativePrefix_leading_at {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hSupport : armHigherStructuredSupport D) (n p ω j B : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (hBulk : (8*(armModePrimeEnd D M+B+2))^2*n < p^2) (hω : ω < p)
    (hSpan : j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p)
    (u : ℕ) (x r : ℚ) (hx : 0 < x) (hr : 0 ≤ r) (hrx : r < x) (derivative : Bool) :
    (1 : WithTop ℤ) ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0)*
      (armHigherNativePrefix D M n derivative (j*p+ω) : K)-
      (armHigherPrefixDigit D M u x r j false derivative : K)) ∧
    0 ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0)*
      (armHigherNativePrefix D M n derivative (j*p+ω) : K)) := by
  let P : K := (p : K)^(armHigherOrder D+if derivative then 1 else 0)
  let raw (t : ℚ × ℕ × ℚ) : ℚ :=
    translatedLownerPrefix t.1 (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2)
      (t.2.1+if derivative then 1 else 0)
      (((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1)
  let leading (t : ℚ × ℕ × ℚ) : ℚ :=
    translatedLownerPrefix 1 (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2)
      (t.2.1+if derivative then 1 else 0) (j : ℤ)
  have hTerms (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
      (1 : WithTop ℤ) ≤ v (P*(raw t : K)-(if t.2.1 = armHigherOrder D then (leading t : K) else 0)) ∧
        0 ≤ v (P*(raw t : K)) :=
    armHigherNativeLeadingTerm_at v D M hSupport n p ω j B hn hp hpv hP hBulk hω hSpan t ht derivative
  have hSum (ts : List (ℚ × ℕ × ℚ))
      (hs : ∀ t ∈ ts, (1 : WithTop ℤ) ≤ v
        (P*(raw t : K)-(if t.2.1 = armHigherOrder D then (leading t : K) else 0))) :
      (1 : WithTop ℤ) ≤ v (P*((ts.map raw).sum : K)-
        (((ts.filter fun t => t.2.1 == armHigherOrder D).map leading).sum : K)) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have hHead := hs t List.mem_cons_self
      have hTail := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
      by_cases ht : t.2.1 = armHigherOrder D
      · have hb : (t.2.1 == armHigherOrder D) = true := by simp only [ht,beq_self_eq_true]
        rw [if_pos ht] at hHead
        have h := (le_min hHead hTail).trans (v.map_add _ _)
        simp only [List.filter_cons,hb,Bool.true_eq,ite_true,List.map_cons,List.sum_cons,Rat.cast_add]
        convert h using 1 <;> congr 1 <;> ring
      · have hb : (t.2.1 == armHigherOrder D) = false := by simp [ht]
        rw [if_neg ht,sub_zero] at hHead
        have h := (le_min hHead hTail).trans (v.map_add _ _)
        simp only [List.filter_cons,hb,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,Rat.cast_add]
        convert h using 1 <;> congr 1 <;> ring
  have hIntegral (ts : List (ℚ × ℕ × ℚ)) (hs : ∀ t ∈ ts, 0 ≤ v (P*(raw t : K))) :
      0 ≤ v (P*((ts.map raw).sum : K)) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,mul_add]
      exact (le_min (hs t List.mem_cons_self)
        (ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)))).trans (v.map_add _ _)
  have hRaw : armHigherNativePrefix D M n derivative (j*p+ω) = (D.collectedTerms.map raw).sum := rfl
  have hLeading := armHigherLeadingPrefix_as_sum_nonneg D M hSupport u x r hx hr hrx j derivative
  rw [hRaw,hLeading]
  exact ⟨hSum D.collectedTerms (fun t ht => (hTerms t ht).1),
    hIntegral D.collectedTerms (fun t ht => (hTerms t ht).2)⟩
#print axioms armHigherNativePrefix_leading_at


/-- Every enumerated Q has a legal probe and an even alternating tail. -/
theorem armHigherPivots_shape (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) {Q : ArmHigherPivotShape} (hQ : Q ∈ armHigherPivots D M u x) :
    Q.probeDegree ≤ 1 ∧ ∃ m : ℕ, Q.alternatingPeriods = 2*m := by
  unfold armHigherPivots at hQ
  split at hQ
  · dsimp only at hQ
    rcases List.mem_append.mp hQ with hregular | hfolded
    · split at hregular
      · rcases List.mem_append.mp hregular with hprincipal | hextra
        · simp only [List.mem_singleton] at hprincipal
          subst Q
          exact ⟨by norm_num,0,rfl⟩
        · split at hextra
          · rcases List.mem_append.mp hextra with hdegree | halt
            · simp only [List.mem_singleton] at hdegree
              subst Q
              exact ⟨by norm_num,0,rfl⟩
            · split at halt
              · simp only [List.mem_singleton] at halt
                subst Q
                exact ⟨by norm_num,_,rfl⟩
              · simp only [List.not_mem_nil] at halt
          · simp only [List.not_mem_nil] at hextra
      · simp only [List.not_mem_nil] at hregular
    · split at hfolded
      · simp only [List.mem_singleton] at hfolded
        subst Q
        exact ⟨by norm_num,_,rfl⟩
      · simp only [List.not_mem_nil] at hfolded
  · simp only [List.not_mem_nil] at hQ

#print axioms armHigherPivots_shape
end CatalanCore.Uniform.Content.Generic.UR
