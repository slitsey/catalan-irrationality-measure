module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotNative
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore

@[expose] public section

/-! Native scalar order-two fold assembly. The arithmetic, geometry and
concrete fold admission helpers live in ArmHigherFoldCore. -/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied CatalanCore.Uniform.Content.Generic.HOL Matrix

/-- The concrete scalar folded shape is admitted at every positive x. -/
theorem armHigherFold_admitted (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hSupport : armHigherStructuredSupport D)
    (hH : armHigherOrder D = 2) (hx : 0 < x) :
    armHigherPivotAdmitted D M u x (armHigherFoldShape M x) := by
  apply armHigherFoldPivot_admitted D M u x _ _ hSupport hH hx
  intro I hI
  obtain ⟨hlo, hwidth, hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  constructor <;> unfold armHigherCellMid <;> linarith

#print axioms armHigherFold_admitted
/-- The concrete folded shape fits the shared leading-coefficient cutoff. -/
theorem armHigherFoldPeriods_pivotBound (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) {x : ℚ} (hx : armModeRankSuffix M / 9 < x) :
    (armHigherFoldShape M x).principalPeriods +
      (armHigherFoldShape M x).alternatingPeriods ≤ armHigherPivotPeriodBound M := by
  have hs := armModeRankSuffix_pos M hM
  have hxpos : 0 < x := by linarith only [hs, hx]
  have hphysical := armHigherPhysicalPeriods_le D M hM hx
  have hmain : ⌊(armModeRankMove M 1 + 1) / x⌋₊ ≤
      ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ := by
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hxpos.le
    linarith only [hs]
  have htail : ⌊(2 * armModeRankSuffix M) / x⌋₊ ≤ 18 := by
    have hf := Nat.floor_le (div_nonneg (show 0 ≤ 2 * armModeRankSuffix M by linarith only [hs]) hxpos.le)
    have hr : (2 * armModeRankSuffix M) / x ≤ (18 : ℚ) :=
      (div_le_iff₀ hxpos).mpr (by linarith only [hx])
    exact_mod_cast hf.trans hr
  have hpair := Nat.div_mul_le_self ⌊(2 * armModeRankSuffix M) / x⌋₊ 2
  change ⌊(armModeRankMove M 1 + 1) / x⌋₊ + 1 +
    2 * (⌊(2 * armModeRankSuffix M) / x⌋₊ / 2) ≤ armHigherPivotPeriodBound M
  omega

/-- One proof-only prime threshold makes the concrete folded leading
polynomial a Gauss unit throughout the fold window. -/
theorem armHigherFoldGauss_eventually_unit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) (hSupport : armHigherStructuredSupport D)
    (hH : armHigherOrder D = 2) :
    ∃ C : ℕ, ∀ (u : ℕ) (x : ℚ), armModeRankSuffix M / 9 < x →
      ∀ I ∈ armHigherResidueCells D M u x, ∀ (parity : Bool) (p : ℕ) [Fact p.Prime],
      C < p → GaussField.gaussVal p Unit
        ((armHigherPivotDet D M u x (armHigherFoldShape M x) I parity).eval₂
          (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p)) = 0 := by
  obtain ⟨C, hC⟩ := armHigherLeadingGauss_eventually_unit D M hSupport
  refine ⟨C, ?_⟩
  intro u x hx I hI parity p inst hp
  have hs := armModeRankSuffix_pos M hM
  have hxpos : 0 < x := by linarith only [hs, hx]
  exact hC u x (armHigherFoldShape M x) hxpos
    (armHigherFoldPeriods_pivotBound D M hM hx) (by simp [armHigherFoldShape])
    I hI parity p hp (armHigherFold_admitted D M u x hSupport hH hxpos I hI parity).2

#print axioms armHigherFoldPeriods_pivotBound
#print axioms armHigherFoldGauss_eventually_unit
/-- Pointwise F assembly from the any-shape native pivot read and the pure
fold-charge conclusion. The final assembler supplies these two producer facts. -/
theorem armHigherFold_native_at_of_pivotRead (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u n p : ℕ) (deleted : List ℕ) (x : ℚ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2) (hx : 0 < x)
    (hCharge : ∃ ur uc : List ℕ,
      armHigherFeasible D M u x (armHigherFoldShape M x) ur uc ∧
      armHigherPivotCharge D M u x (armHigherFoldShape M x) ur uc ≤
        -armHigherFold D M u x)
    (hRead : ∀ ur uc : List ℕ,
      armHigherPivotAdmitted D M u x (armHigherFoldShape M x) →
      armHigherFeasible D M u x (armHigherFoldShape M x) ur uc →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        -(n : ℝ) * (armHigherPivotCharge D M u x (armHigherFoldShape M x) ur uc : ℝ) -
          ((300 * armHigherFoldPeriodBound M * (2 * D.depth + 68) : ℕ) : ℝ) ≤ w) :
    ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
      (n : ℝ) * armHigherFold D M u (x : ℝ) - (armHigherFoldDebit D M : ℝ) ≤ w := by
  obtain ⟨ur, uc, hFeasible, hChargeBound⟩ := hCharge
  obtain ⟨w, hw, hLower⟩ := hRead ur uc
    (armHigherFold_admitted D M u x hSupport hH hx) hFeasible
  exact ⟨w, hw, armHigherFold_read_of_charge D M u n x _ w hChargeBound hLower⟩

#print axioms armHigherFold_native_at_of_pivotRead
/-- Eventual F assembly. The native any-shape charge read and pure fold
charge are explicit producer hypotheses until the shared native chain lands. -/
theorem armHigherFold_mode_of_pivotRead (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hCharge : ∀ (u : ℕ) (x : ℚ), armHigherFoldGuard D M u x →
      ∃ ur uc : List ℕ,
        armHigherFeasible D M u x (armHigherFoldShape M x) ur uc ∧
        armHigherPivotCharge D M u x (armHigherFoldShape M x) ur uc ≤ -armHigherFold D M u x)
    (hRead : ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := (p : ZMod (armConductor D))
      let x : ℚ := (p : ℚ) / n
      0 < n → L * n < (p : ℝ)^2 → p ≤ n * armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      armHigherPolarGuard D M u.val x → ∀ Q : ArmHigherPivotShape,
      Q.principalPeriods + Q.alternatingPeriods ≤ armHigherFoldPeriodBound M →
      ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1 ≤
        armHigherFoldPeriodBound M → Q.probeDegree ≤ 1 →
      ∀ ur uc : List ℕ, armHigherPivotAdmitted D M u.val x Q →
      armHigherFeasible D M u.val x Q ur uc →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        -(n : ℝ) * (armHigherPivotCharge D M u.val x Q ur uc : ℝ) -
          ((300 * armHigherFoldPeriodBound M * (2 * D.depth + 68) : ℕ) : ℝ) ≤ w) :
    ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := (p : ZMod (armConductor D))
      let x : ℚ := (p : ℚ) / n
      0 < n → L * n < (p : ℝ)^2 → p ≤ n * armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      armHigherFoldGuard D M u.val (x : ℝ) →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        (n : ℝ) * armHigherFold D M u.val (x : ℝ) - (armHigherFoldDebit D M : ℝ) ≤ w := by
  obtain ⟨offset, L, hL, hRead⟩ := hRead
  refine ⟨offset, L, hL, ?_⟩
  intro k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted hdel hlabels hFold
  let n := armScale D k
  let u := (p : ZMod (armConductor D))
  let x : ℚ := (p : ℚ) / n
  have hFq : armHigherFoldGuard D M u.val x :=
    (armHigherFoldGuard_cast D M u.val x).mp hFold
  have hPeriods := armHigherFoldPeriods_le D M hFq.1.2.1 hFq.2.2.1
  apply armHigherFold_native_at_of_pivotRead D M u.val n p deleted x
    hFq.1.1 hFq.2.1 hFq.1.2.2.1 (hCharge u.val x hFq)
  intro ur uc hAdmit hFeasible
  exact hRead k p hn hLarge hEnd hConductor hBad deleted hdel hlabels hFq.1
    (armHigherFoldShape M x) hPeriods.1 hPeriods.2 (by simp [armHigherFoldShape])
    ur uc hAdmit hFeasible

/-- Enlarging the quadratic cutoff absorbs every fixed proof-only prime threshold. -/
theorem armHigherFold_primeCutoff (C n p : ℕ) (L : ℝ) (hn : 0 < n)
    (hL : (C : ℝ)^2 ≤ L) (hLarge : L * n < (p : ℝ)^2) : C < p := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := (sq_nonneg (C : ℝ)).trans hL
  have hprod : L ≤ L * n := le_mul_of_one_le_right hL0 hnR
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hCR : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hlt : (C : ℝ) < p := by nlinarith only [hL, hLarge, hprod, hpR, hCR]
  exact_mod_cast hlt

#print axioms armHigherFold_mode_of_pivotRead
#print axioms armHigherFold_primeCutoff
/-- The admitted finite residue blocks, in their common index type, are
Gauss units under the same uniform prime threshold. -/
theorem armHigherFoldLocalGauss_eventually_unit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) (hSupport : armHigherStructuredSupport D)
    (hH : armHigherOrder D = 2) :
    ∃ C : ℕ, ∀ (u : ℕ) (x : ℚ), armModeRankSuffix M / 9 < x →
      ∀ I ∈ armHigherResidueCells D M u x, ∀ (parity : Bool) (p : ℕ) [Fact p.Prime],
      C < p → GaussField.gaussVal p Unit
        (((armHigherFoldLocalMatrix D M u x
          (⌊(armModeRankMove M 1 + 1) / x⌋₊ + 1) (⌊(2 * armModeRankSuffix M) / x⌋₊ / 2)
          I parity).map (Polynomial.eval₂RingHom
            (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p))).det) = 0 := by
  obtain ⟨C, hC⟩ := armHigherFoldGauss_eventually_unit D M hM hSupport hH
  refine ⟨C, ?_⟩
  intro u x hx I hI parity p inst hp
  rw [armHigherFoldLocalMatrix_map_det]
  exact hC u x hx I hI parity p hp

#print axioms armHigherFoldLocalGauss_eventually_unit
private theorem foldAmbient_period_div {K : Type*} [Field K] [CharZero K]
    (H p i j ω : ℕ) (a b : K) (hp : (p : K) ≠ 0) :
    (p : K)^(H + 1) * ((b - a) /
      (((j * p + ω : ℕ) : K) - ((i * p + ω : ℕ) : K))) =
    ((p : K)^H * b - (p : K)^H * a) / ((j : K) - i) := by
  have he : (((j * p + ω : ℕ) : K) - ((i * p + ω : ℕ) : K)) =
      (p : K) * ((j : K) - i) := by push_cast; ring
  rw [he, pow_succ]
  by_cases hd : (j : K) - i = 0
  · simp [hd]
  · field_simp [hp, hd] <;> ring
/-- One leading digit suffices for pivot admission, even at cut residues.
This reuses the exact native ambient-prefix bridge and imposes no chamber margin. -/
theorem armHigherFoldAmbient_leading_of_prefix {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (z : K) (ω i j : ℕ) (hSupport : armHigherStructuredSupport D)
    (hH : armHigherOrder D = 2) (hProbe : Q.probeDegree = 0) (hp : (p : K) ≠ 0)
    (hd : i ≠ j → v ((j : K) - i) = 0)
    (hPrefix : ∀ r ∈ [i, j], ∀ derivative : Bool,
      (1 : WithTop ℤ) ≤ v ((p : K) ^ (2 + if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (r * p + ω) : K) -
        (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative : K))) :
    (1 : WithTop ℤ) ≤ v
      (armHigherBorderedAmbient D M n p Q z (i * p + ω) (j * p + ω) -
        (armHigherPivotEntry D M u x Q I false i j).eval₂ (algebraMap ℚ K) z) := by
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport, hH]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have h := hPrefix i (by simp) true
    convert h using 1 <;> simp [armHigherPivotEntry, hProbe] <;> ring
  · have hn : i * p + ω ≠ j * p + ω := by
      intro h
      have hmul := Nat.add_right_cancel h
      have hp0 : p ≠ 0 := by intro hh; simp [hh] at hp
      exact hij (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp0) hmul)
    rw [if_neg hn]
    have hden := hd hij
    have hd0 : (j : K) - i ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hden
      exact WithTop.top_ne_coe hden
    have hform : (p : K)^3 *
        (((armHigherNativePrefix D M n false (j * p + ω) -
          armHigherNativePrefix D M n false (i * p + ω)) /
          ((↑(j * p + ω) : ℚ) - ↑(i * p + ω)) : ℚ) : K) =
        ((p : K)^2 * (armHigherNativePrefix D M n false (j * p + ω) : K) -
          (p : K)^2 * (armHigherNativePrefix D M n false (i * p + ω) : K)) /
          ((j : K) - i) := by
      push_cast
      simpa only [Nat.cast_add, Nat.cast_mul] using
        (foldAmbient_period_div 2 p i j ω
          (armHigherNativePrefix D M n false (i*p+ω) : K)
          (armHigherNativePrefix D M n false (j*p+ω) : K) hp)
    rw [hform]
    have herror := v.map_le_sub
      (hPrefix j (by simp) false) (hPrefix i (by simp) false)
    have he :
        ((p : K)^2 * (armHigherNativePrefix D M n false (j * p + ω) : K) -
          (p : K)^2 * (armHigherNativePrefix D M n false (i * p + ω) : K)) / ((j : K) - i) -
        ((armHigherPrefixDigit D M u x (armHigherCellMid I) j false false : K) -
          (armHigherPrefixDigit D M u x (armHigherCellMid I) i false false : K)) / ((j : K) - i) =
        (((p : K)^2 * (armHigherNativePrefix D M n false (j * p + ω) : K) -
          (armHigherPrefixDigit D M u x (armHigherCellMid I) j false false : K)) -
        ((p : K)^2 * (armHigherNativePrefix D M n false (i * p + ω) : K) -
          (armHigherPrefixDigit D M u x (armHigherCellMid I) i false false : K))) / ((j : K) - i) := by ring
    simp only [armHigherPivotEntry, hij, ite_false, Polynomial.eval₂_C]
    change (1 : WithTop ℤ) ≤ v
      (((p : K)^2 * (armHigherNativePrefix D M n false (j * p + ω) : K) -
        (p : K)^2 * (armHigherNativePrefix D M n false (i * p + ω) : K)) / ((j : K) - i) -
        (((armHigherPrefixDigit D M u x (armHigherCellMid I) j false false -
          armHigherPrefixDigit D M u x (armHigherCellMid I) i false false) /
            ((j : ℚ) - i) : ℚ) : K))
    push_cast
    rw [he, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hden, neg_zero, add_zero]
    simpa using herror

/-- Off-residue raw native entries retain the extra factor p. -/
theorem armHigherFoldAmbient_off_residue {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (z : K) (w t : ℕ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hwt : w ≠ t) (hp : v (p : K) = 1) (hd : v ((t : K) - w) = 0)
    (hw : 0 ≤ v ((p : K)^2 * (armHigherNativePrefix D M n false w : K)))
    (ht : 0 ≤ v ((p : K)^2 * (armHigherNativePrefix D M n false t : K))) :
    (1 : WithTop ℤ) ≤ v (armHigherBorderedAmbient D M n p Q z w t) := by
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport, if_neg hwt, hH]
  have he : (p : K)^3 *
      (((armHigherNativePrefix D M n false t - armHigherNativePrefix D M n false w) /
        ((t : ℚ) - w) : ℚ) : K) =
      (p : K) * (((p : K)^2 * (armHigherNativePrefix D M n false t : K) -
        (p : K)^2 * (armHigherNativePrefix D M n false w : K)) / ((t : K) - w)) := by
    push_cast
    ring
  rw [he, AddValuation.map_mul, hp, div_eq_mul_inv, AddValuation.map_mul,
    AddValuation.map_inv, hd, neg_zero, add_zero]
  exact le_add_of_nonneg_right (v.map_le_sub ht hw)

#print axioms armHigherFoldAmbient_leading_of_prefix
#print axioms armHigherFoldAmbient_off_residue
/-- Distinct native residues give a unit node divisor. -/
theorem armHigherFoldNode_unit {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) {p : ℕ} (hpv : PAdicVal v p)
    (w t : ℕ) (hResidue : w % p ≠ t % p) : v ((t : K) - w) = 0 := by
  have h : v (((t : ℤ) - w : ℤ) : K) = 0 := by
    apply translatedLownerInt_unit hpv
    intro hd
    have he := (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)).symm
    apply hResidue
    exact_mod_cast he
  simpa only [Int.cast_sub, Int.cast_natCast] using h

/-- Distinct bounded periods give a unit period divisor. -/
theorem armHigherFoldPeriod_unit {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) {p : ℕ} (hpv : PAdicVal v p)
    (i j : ℕ) (hi : i < p) (hj : j < p) (hij : i ≠ j) : v ((j : K) - i) = 0 := by
  apply armHigherFoldNode_unit v hpv i j
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij

/-- The same-residue part of the raw block congruence, with actual finite
native nodes and the checked common-size A1 local block. -/
theorem armHigherFoldNative_same_block {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u κ m : ℕ) (x : ℚ) (I : ArmHigherResidueCell) (rowParity : Bool)
    (z : K) (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hp : 0 < p) (hpK : (p : K) ≠ 0)
    (hPeriod : ∀ i < κ + 2 * m, ∀ j < κ + 2 * m, i ≠ j → v ((j : K) - i) = 0)
    (hPrefix : ∀ r < κ + 2 * m, ∀ ω < p, ∀ derivative : Bool,
      (1 : WithTop ℤ) ≤ v ((p : K) ^ (2 + if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (r * p + ω) : K) -
        (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative : K)))
    (ω : Fin p) (i j : Fin (κ + m)) :
    (1 : WithTop ℤ) ≤ v
      (armHigherBorderedAmbient D M n p ⟨.folded, κ, 2 * m, 0⟩ z
        (armHigherFoldResidueNode κ m p rowParity true (i, ω))
        (armHigherFoldResidueNode κ m p rowParity false (j, ω)) -
      ((armHigherFoldLocalMatrix D M u x κ m I ((ω.val % 2 == 0) != rowParity)).map
        (Polynomial.eval₂RingHom (algebraMap ℚ K) z)) i j) := by
  let r := armHigherFoldResidueNode κ m p rowParity true (i, ω) / p
  let s := armHigherFoldResidueNode κ m p rowParity false (j, ω) / p
  have hr : r < κ + 2 * m := armHigherFoldResidueNode_period_lt κ m p rowParity true hp (i, ω)
  have hs : s < κ + 2 * m := armHigherFoldResidueNode_period_lt κ m p rowParity false hp (j, ω)
  have hrnode : armHigherFoldResidueNode κ m p rowParity true (i, ω) = r * p + ω.val := by
    have hh := Nat.mod_add_div (armHigherFoldResidueNode κ m p rowParity true (i, ω)) p
    rw [armHigherFoldResidueNode_mod] at hh
    dsimp only [r]
    nlinarith only [hh]
  have hsnode : armHigherFoldResidueNode κ m p rowParity false (j, ω) = s * p + ω.val := by
    have hh := Nat.mod_add_div (armHigherFoldResidueNode κ m p rowParity false (j, ω)) p
    rw [armHigherFoldResidueNode_mod] at hh
    dsimp only [s]
    nlinarith only [hh]
  have hB : ((armHigherFoldLocalMatrix D M u x κ m I
        ((ω.val % 2 == 0) != rowParity)).map
        (Polynomial.eval₂RingHom (algebraMap ℚ K) z)) i j =
      (armHigherPivotEntry D M u x ⟨.folded, κ, 2 * m, 0⟩ I false r s).eval₂
        (algebraMap ℚ K) z := by
    change (Polynomial.eval₂RingHom (algebraMap ℚ K) z)
      (armHigherFoldLocalMatrix D M u x κ m I ((ω.val % 2 == 0) != rowParity) i j) = _
    rw [armHigherFoldLocalMatrix_node_entry D M u x κ m p I rowParity hp ω i j]
    rfl
  rw [hB, hrnode, hsnode]
  apply armHigherFoldAmbient_leading_of_prefix v D M n p u x _ I z ω.val r s
    hSupport hH rfl hpK (hPeriod r hr s hs)
  intro q hq derivative
  have hqBound : q < κ + 2 * m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hr
    · exact hs
  exact hPrefix q hqBound ω.val ω.isLt derivative

#print axioms armHigherFoldNode_unit
#print axioms armHigherFoldPeriod_unit
#print axioms armHigherFoldNative_same_block
/-- The all-residue leading-prefix facts imply the unit of the actual
folded native pivot. Label balance, divisor units and residue transport are proved here. -/
theorem armHigherFoldNative_pivot_unit_of_prefix {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u κ m : ℕ) (x : ℚ) (I : ArmHigherResidueCell) (z : K)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hp : 0 < p) (hpodd : p % 2 = 1) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (hSpan : κ + 2 * m ≤ p)
    (hAmbient : ∀ w ∈ armHigherBorderedPivotLabels M n p ⟨.folded, κ, 2 * m, 0⟩ true,
      ∀ t ∈ armHigherBorderedPivotLabels M n p ⟨.folded, κ, 2 * m, 0⟩ false,
        0 ≤ v (armHigherBorderedAmbient D M n p ⟨.folded, κ, 2 * m, 0⟩ z w t))
    (hValue : ∀ r < κ + 2 * m, ∀ ω < p,
      0 ≤ v ((p : K)^2 * (armHigherNativePrefix D M n false (r * p + ω) : K)))
    (hPrefix : ∀ r < κ + 2 * m, ∀ ω < p, ∀ derivative : Bool,
      (1 : WithTop ℤ) ≤ v ((p : K) ^ (2 + if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (r * p + ω) : K) -
        (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative : K)))
    (hUnit : ∀ parity : Bool, v (((armHigherFoldLocalMatrix D M u x κ m I parity).map
      (Polynomial.eval₂RingHom (algebraMap ℚ K) z)).det) = 0) :
    v (armHigherBorderedPivotMatrix D M n p ⟨.folded, κ, 2 * m, 0⟩ z).det = 0 := by
  classical
  let rowParity := (n + armModeMoveAt M n 1) % 2 == 0
  have hR : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p true).Nodup :=
    armHigherBorderedPivotLabels_nodup M n p ⟨.folded, κ, 2 * m, 0⟩ true
  have hC : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p false).Nodup :=
    armHigherBorderedPivotLabels_nodup M n p ⟨.folded, κ, 2 * m, 0⟩ false
  have hSquare : ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p false).length =
      ((⟨0, κ, 2 * m, rowParity, 0⟩ : TranslatedLownerPivot).labels p true).length := by
    rw [armHigherFoldNative_labels_length κ m p rowParity false hp hpodd hC,
      armHigherFoldNative_labels_length κ m p rowParity true hp hpodd hR]
  let B : Fin p → Matrix (Fin (κ + m)) (Fin (κ + m)) K := fun ω =>
    (armHigherFoldLocalMatrix D M u x κ m I ((ω.val % 2 == 0) != rowParity)).map
      (Polynomial.eval₂RingHom (algebraMap ℚ K) z)
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hPeriod : ∀ i < κ + 2 * m, ∀ j < κ + 2 * m, i ≠ j → v ((j : K) - i) = 0 := by
    intro i hi j hj hij
    exact armHigherFoldPeriod_unit v hpv i j (hi.trans_le hSpan) (hj.trans_le hSpan) hij
  have hValueAt (isRow : Bool) (a : Fin (κ + m) × Fin p) :
      0 ≤ v ((p : K)^2 *
        (armHigherNativePrefix D M n false (armHigherFoldResidueNode κ m p rowParity isRow a) : K)) := by
    have h := hValue (armHigherFoldResidueNode κ m p rowParity isRow a / p)
      (armHigherFoldResidueNode_period_lt κ m p rowParity isRow hp a) a.2.val a.2.isLt
    rw [armHigherFoldResidueNode_recompose] at h
    exact h
  apply armHigherFoldNative_pivot_unit_of_blocks v κ m p rowParity hp hpodd hR hC hSquare
    (armHigherBorderedAmbient D M n p ⟨.folded, κ, 2 * m, 0⟩ z) B hAmbient
  · rintro ⟨i, ω⟩ ⟨j, ν⟩
    by_cases hων : ω = ν
    · subst ν
      rw [Matrix.blockDiagonal_apply_eq]
      exact armHigherFoldNative_same_block v D M n p u κ m x I rowParity z hSupport hH hp hpK
        hPeriod hPrefix ω i j
    · rw [Matrix.blockDiagonal_apply_ne B i j hων, sub_zero]
      have hResidue : armHigherFoldResidueNode κ m p rowParity true (i, ω) % p ≠
          armHigherFoldResidueNode κ m p rowParity false (j, ν) % p := by
        rw [armHigherFoldResidueNode_mod, armHigherFoldResidueNode_mod]
        exact fun h => hων (Fin.ext h)
      have hwt : armHigherFoldResidueNode κ m p rowParity true (i, ω) ≠
          armHigherFoldResidueNode κ m p rowParity false (j, ν) := by
        intro h
        apply hResidue
        rw [h]
      exact armHigherFoldAmbient_off_residue v D M n p _ z _ _ hSupport hH hwt hP
        (armHigherFoldNode_unit v hpv _ _ hResidue) (hValueAt true (i, ω)) (hValueAt false (j, ν))
  · intro ω
    exact hUnit _

#print axioms armHigherFoldNative_pivot_unit_of_prefix
/-- Uniform actual folded-pivot admission from the all-residue analytic
prefix facts. All finite block-unit and residue-cell inputs are discharged. -/
theorem armHigherFoldNative_pivot_eventually_unit_of_prefix
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (hM : M.Covers D.shifts)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2) :
    ∃ C : ℕ, ∀ (u : ℕ) (x : ℚ), armModeRankSuffix M / 9 < x →
      ∀ (n p : ℕ) [Fact p.Prime], C < p → armHigherFoldPeriodBound M < p →
      (∀ w ∈ armHigherBorderedPivotLabels M n p (armHigherFoldShape M x) true,
        ∀ t ∈ armHigherBorderedPivotLabels M n p (armHigherFoldShape M x) false,
          0 ≤ GaussField.gaussVal p Unit
            (armHigherBorderedAmbient D M n p (armHigherFoldShape M x) (betaGaussX p) w t)) →
      (∀ r < armHigherFoldPeriodBound M, ∀ ω < p,
        0 ≤ GaussField.gaussVal p Unit
          ((p : GaussField.GaussK p Unit)^2 * (armHigherNativePrefix D M n false (r*p+ω) :
            GaussField.GaussK p Unit))) →
      (∀ I ∈ armHigherResidueCells D M u x, ∀ r < armHigherFoldPeriodBound M, ∀ ω < p,
        ∀ derivative : Bool,
        (1 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
          ((p : GaussField.GaussK p Unit) ^ (2 + if derivative then 1 else 0) *
            (armHigherNativePrefix D M n derivative (r*p+ω) : GaussField.GaussK p Unit) -
            (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative :
              GaussField.GaussK p Unit))) →
      GaussField.gaussVal p Unit
        (armHigherBorderedPivotMatrix D M n p (armHigherFoldShape M x) (betaGaussX p)).det = 0 := by
  obtain ⟨C, hC⟩ := armHigherFoldLocalGauss_eventually_unit D M hM hSupport hH
  refine ⟨C, ?_⟩
  intro u x hx n p inst hCp hBp hAmbient hValue hPrefix
  let κ := ⌊(armModeRankMove M 1 + 1) / x⌋₊ + 1
  let m := ⌊(2 * armModeRankSuffix M) / x⌋₊ / 2
  have hs := armModeRankSuffix_pos M hM
  have hxpos : 0 < x := by linarith only [hs, hx]
  obtain ⟨I, hI⟩ := armHigherFoldResidueCells_nonempty D M u hxpos
  have hSpan : κ + 2 * m ≤ armHigherFoldPeriodBound M := (armHigherFoldPeriods_le D M hM hx).1
  have hprime : p.Prime := Fact.out
  have hB0 : 33 ≤ armHigherFoldPeriodBound M := by unfold armHigherFoldPeriodBound; omega
  have hpodd : p % 2 = 1 := hprime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit) = 1 := by
    rw [(gaussVal_padicVal p Unit).nat p hprime.pos, Nat.Prime.multiplicity_self]
    rfl
  apply armHigherFoldNative_pivot_unit_of_prefix (GaussField.gaussVal p Unit) D M n p u κ m x I
    (betaGaussX p) hSupport hH hprime.pos hpodd (gaussVal_padicVal p Unit) hP
    (hSpan.trans hBp.le) hAmbient
  · intro r hr ω hω
    exact hValue r (hr.trans_le hSpan) ω hω
  · intro r hr ω hω derivative
    exact hPrefix I hI r (hr.trans_le hSpan) ω hω derivative
  · intro parity
    exact hC u x hx I hI parity p hCp

#print axioms armHigherFoldNative_pivot_eventually_unit_of_prefix
/-- Integral normalized prefixes give integral same-residue ambient entries. -/
theorem armHigherFoldAmbient_same_integral {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (z : K) (ω i j : ℕ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hProbe : Q.probeDegree = 0) (hp : (p : K) ≠ 0) (hz : 0 ≤ v z)
    (hd : i ≠ j → v ((j : K) - i) = 0)
    (hPrefix : ∀ r ∈ [i, j], ∀ derivative : Bool,
      0 ≤ v ((p : K) ^ (2 + if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (r * p + ω) : K))) :
    0 ≤ v (armHigherBorderedAmbient D M n p Q z (i * p + ω) (j * p + ω)) := by
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport, hH]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, hProbe, pow_zero, one_mul]
    have hD : 0 ≤ v ((p : K)^3 * (armHigherNativePrefix D M n true (i*p+ω) : K)) := by
      simpa using hPrefix i (by simp) true
    exact (le_min hD hz).trans (v.map_add _ _)
  · have hn : i * p + ω ≠ j * p + ω := by
      intro h
      exact hij (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hp))
        (Nat.add_right_cancel h))
    rw [if_neg hn]
    have hform : (p : K)^3 *
        (((armHigherNativePrefix D M n false (j*p+ω) - armHigherNativePrefix D M n false (i*p+ω)) /
          ((↑(j*p+ω) : ℚ) - ↑(i*p+ω)) : ℚ) : K) =
        ((p : K)^2 * (armHigherNativePrefix D M n false (j*p+ω) : K) -
          (p : K)^2 * (armHigherNativePrefix D M n false (i*p+ω) : K)) / ((j : K) - i) := by
      push_cast
      simpa only [Nat.cast_add, Nat.cast_mul] using
        (foldAmbient_period_div 2 p i j ω
          (armHigherNativePrefix D M n false (i*p+ω) : K)
          (armHigherNativePrefix D M n false (j*p+ω) : K) hp)
    rw [hform, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hd hij, neg_zero, add_zero]
    exact v.map_le_sub (by simpa using hPrefix j (by simp) false)
      (by simpa using hPrefix i (by simp) false)

/-- All actual native pivot entries are integral from the cell-free
normalized-prefix integral packet. No determinant-unit premise is used. -/
theorem armHigherFoldNative_ambient_integral_of_prefix {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p κ m : ℕ) (z : K) (hSupport : armHigherStructuredSupport D)
    (hH : armHigherOrder D = 2) (hp : 0 < p) (hpodd : p % 2 = 1)
    (hpv : PAdicVal v p) (hP : v (p : K) = 1) (hSpan : κ + 2 * m ≤ p) (hz : 0 ≤ v z)
    (hIntegral : ∀ r < κ + 2 * m, ∀ ω < p, ∀ derivative : Bool,
      0 ≤ v ((p : K) ^ (2 + if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (r*p+ω) : K))) :
    ∀ w ∈ armHigherBorderedPivotLabels M n p ⟨.folded, κ, 2 * m, 0⟩ true,
      ∀ t ∈ armHigherBorderedPivotLabels M n p ⟨.folded, κ, 2 * m, 0⟩ false,
      0 ≤ v (armHigherBorderedAmbient D M n p ⟨.folded, κ, 2 * m, 0⟩ z w t) := by
  intro w hw t ht
  let rowParity := (n + armModeMoveAt M n 1) % 2 == 0
  have hr : w / p < κ + 2 * m := armHigherFoldNative_label_period_lt κ m p rowParity true hp hpodd w hw
  have hs : t / p < κ + 2 * m := armHigherFoldNative_label_period_lt κ m p rowParity false hp hpodd t ht
  let ω := w % p
  let ν := t % p
  have hω : ω < p := Nat.mod_lt _ hp
  have hν : ν < p := Nat.mod_lt _ hp
  have hwrep : w = w / p * p + ω := by
    have h := Nat.mod_add_div w p
    dsimp only [ω]
    nlinarith only [h]
  have htrep : t = t / p * p + ν := by
    have h := Nat.mod_add_div t p
    dsimp only [ν]
    nlinarith only [h]
  have hValuew : 0 ≤ v ((p : K)^2 * (armHigherNativePrefix D M n false w : K)) := by
    have h := hIntegral (w / p) hr ω hω false
    rw [← hwrep] at h
    simpa using h
  have hValuet : 0 ≤ v ((p : K)^2 * (armHigherNativePrefix D M n false t : K)) := by
    have h := hIntegral (t / p) hs ν hν false
    rw [← htrep] at h
    simpa using h
  by_cases hres : ω = ν
  · have htrep' : t = t / p * p + ω := by rw [hres]; exact htrep
    rw [hwrep, htrep']
    apply armHigherFoldAmbient_same_integral v D M n p _ z ω (w/p) (t/p) hSupport hH rfl
      (Nat.cast_ne_zero.mpr hp.ne') hz
      (fun hij => armHigherFoldPeriod_unit v hpv _ _ (hr.trans_le hSpan) (hs.trans_le hSpan) hij)
    intro r hmem derivative
    have hbound : r < κ + 2 * m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hr
      · exact hs
    exact hIntegral r hbound ω hω derivative
  · have hResidue : w % p ≠ t % p := hres
    have hwt : w ≠ t := by intro h; apply hResidue; rw [h]
    exact (by norm_num : (0 : WithTop ℤ) ≤ 1).trans
      (armHigherFoldAmbient_off_residue v D M n p _ z w t hSupport hH hwt hP
        (armHigherFoldNode_unit v hpv w t hResidue) hValuew hValuet)

/-- Uniform actual pivot unit with only analytic prefix inputs remaining:
normalized-prefix integrality and its ideal leading approximation. -/
theorem armHigherFoldNative_pivot_eventually_unit_of_integral_prefix
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (hM : M.Covers D.shifts)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2) :
    ∃ C : ℕ, ∀ (u : ℕ) (x : ℚ), armModeRankSuffix M / 9 < x →
      ∀ (n p : ℕ) [Fact p.Prime], C < p → armHigherFoldPeriodBound M < p →
      (∀ r < armHigherFoldPeriodBound M, ∀ ω < p, ∀ derivative : Bool,
        0 ≤ GaussField.gaussVal p Unit
          ((p : GaussField.GaussK p Unit) ^ (2 + if derivative then 1 else 0) *
            (armHigherNativePrefix D M n derivative (r*p+ω) : GaussField.GaussK p Unit))) →
      (∀ I ∈ armHigherResidueCells D M u x, ∀ r < armHigherFoldPeriodBound M, ∀ ω < p,
        ∀ derivative : Bool,
        (1 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
          ((p : GaussField.GaussK p Unit) ^ (2 + if derivative then 1 else 0) *
            (armHigherNativePrefix D M n derivative (r*p+ω) : GaussField.GaussK p Unit) -
            (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative : GaussField.GaussK p Unit))) →
      GaussField.gaussVal p Unit
        (armHigherBorderedPivotMatrix D M n p (armHigherFoldShape M x) (betaGaussX p)).det = 0 := by
  obtain ⟨C, hC⟩ := armHigherFoldNative_pivot_eventually_unit_of_prefix D M hM hSupport hH
  refine ⟨C, ?_⟩
  intro u x hx n p inst hCp hBp hIntegral hPrefix
  have hprime : p.Prime := Fact.out
  have hB0 : 33 ≤ armHigherFoldPeriodBound M := by unfold armHigherFoldPeriodBound; omega
  have hpodd : p % 2 = 1 := hprime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit) = 1 := by
    rw [(gaussVal_padicVal p Unit).nat p hprime.pos, Nat.Prime.multiplicity_self]
    rfl
  have hSpan := (armHigherFoldPeriods_le D M hM hx).1
  apply hC u x hx n p hCp hBp
  · apply armHigherFoldNative_ambient_integral_of_prefix (GaussField.gaussVal p Unit) D M n p
      _ _ (betaGaussX p) hSupport hH hprime.pos hpodd (gaussVal_padicVal p Unit) hP
      (hSpan.trans hBp.le) (translatedLownerGaussProbe_beta p).1
    intro r hr ω hω derivative
    exact hIntegral r (hr.trans_le hSpan) ω hω derivative
  · intro r hr ω hω
    simpa using hIntegral r hr ω hω false
  · exact hPrefix

#print axioms armHigherFoldAmbient_same_integral
#print axioms armHigherFoldNative_ambient_integral_of_prefix
#print axioms armHigherFoldNative_pivot_eventually_unit_of_integral_prefix
/-- The landed all-residue analytic producer gives exactly the two fold
prefix packets, with point residues transported to every cell midpoint. -/
theorem armHigherFoldNative_prefix_packets (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p % armConductor D
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 →
      (∀ r < armHigherFoldPeriodBound M, ∀ ω < p, ∀ derivative : Bool,
        0 ≤ GaussField.gaussVal p Unit
          ((p : GaussField.GaussK p Unit)^(2+if derivative then 1 else 0)*
            (armHigherNativePrefix D M n derivative (r*p+ω) : GaussField.GaussK p Unit))) ∧
      (∀ I ∈ armHigherResidueCells D M u x, ∀ r < armHigherFoldPeriodBound M, ∀ ω < p,
        ∀ derivative : Bool,
        (1 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
          ((p : GaussField.GaussK p Unit)^(2+if derivative then 1 else 0)*
            (armHigherNativePrefix D M n derivative (r*p+ω) : GaussField.GaussK p Unit)-
            (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative : GaussField.GaussK p Unit))) := by
  obtain ⟨L, hL, hSource⟩ := armHigherNativePrefix_leading D hD M hM hSupport (armHigherFoldPeriodBound M)
  refine ⟨L, hL, ?_⟩
  intro k p inst
  dsimp only
  intro hn hLarge
  let n := armScale D k
  let u := p % armConductor D
  let x : ℚ := (p : ℚ)/n
  have hSpan (r ω : ℕ) (hr : r < armHigherFoldPeriodBound M) (hω : ω < p) :
      r*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+armHigherFoldPeriodBound M*p := by
    have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hr)
    have hh : r*p+ω ≤ armHigherFoldPeriodBound M*p := by nlinarith only [hm, hω]
    omega
  constructor
  · intro r hr ω hω derivative
    have h := (hSource k p hn hLarge ω r hω (hSpan r ω hr hω) derivative).2
    simpa only [hH] using h
  · intro I hI r hr ω hω derivative
    have h := (hSource k p hn hLarge ω r hω (hSpan r ω hr hω) derivative).1
    have hprime : p.Prime := Fact.out
    have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
    have hx : 0 < x := div_pos (by exact_mod_cast hprime.pos) hnQ
    obtain ⟨hlo, hwidth, hhi⟩ := armHigherResidueCells_bounds D M u hx hI
    have hm0 : 0 ≤ armHigherCellMid I := by unfold armHigherCellMid; linarith only [hlo,hwidth]
    have hm1 : armHigherCellMid I < x := by unfold armHigherCellMid; linarith only [hwidth,hhi]
    have hr0 : (0 : ℚ) ≤ (ω : ℚ)/n := div_nonneg (Nat.cast_nonneg _) hnQ.le
    have hr1 : (ω : ℚ)/n < x := div_lt_div_of_pos_right (by exact_mod_cast hω) hnQ
    have hEq := armHigherFoldLeadingPrefix_const D M hSupport u x ((ω : ℚ)/n) (armHigherCellMid I)
      hx hr0 hr1 hm0 hm1 r derivative
    rw [hEq] at h
    simpa only [hH] using h

/-- Unconditional native folded-pivot determinant unit on the bulk
window. The proof-only threshold is absorbed into L; no bad-residue or first-digit premise remains. -/
theorem armHigherFoldNative_pivot_unit (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 → armModeRankSuffix M / 9 < x →
      GaussField.gaussVal p Unit
        (armHigherBorderedPivotMatrix D M n p (armHigherFoldShape M x) (betaGaussX p)).det = 0 := by
  have hmode := hD.2.2.2.2.2 M hM
  obtain ⟨L₀, hL₀, hPackets⟩ := armHigherFoldNative_prefix_packets D hD M hM hSupport hH
  obtain ⟨C, hC⟩ := armHigherFoldNative_pivot_eventually_unit_of_integral_prefix D M hmode hSupport hH
  let R := max C (armHigherFoldPeriodBound M)
  let L : ℝ := max L₀ ((R : ℝ)^2)
  have hL₀L : L₀ ≤ L := by
    change L₀ ≤ max L₀ ((R : ℝ)^2)
    exact le_max_left L₀ ((R : ℝ)^2)
  have hR2L : (R : ℝ)^2 ≤ L := by
    change (R : ℝ)^2 ≤ max L₀ ((R : ℝ)^2)
    exact le_max_right L₀ ((R : ℝ)^2)
  refine ⟨L, lt_of_lt_of_le hL₀ hL₀L, ?_⟩
  intro k p inst
  dsimp only
  intro hn hLarge hx
  have hSourceLarge : L₀*(armScale D k : ℝ) < (p : ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hL₀L (Nat.cast_nonneg _)) hLarge
  obtain ⟨hIntegral, hPrefix⟩ := hPackets k p hn hSourceLarge
  have hRp : R < p := armHigherFold_primeCutoff R (armScale D k) p L hn hR2L hLarge
  have hCp : C < p := (le_max_left C (armHigherFoldPeriodBound M)).trans_lt hRp
  have hBp : armHigherFoldPeriodBound M < p := (le_max_right C (armHigherFoldPeriodBound M)).trans_lt hRp
  exact hC (p % armConductor D) ((p : ℚ)/armScale D k) hx (armScale D k) p hCp hBp hIntegral hPrefix

#print axioms armHigherFoldNative_prefix_packets
#print axioms armHigherFoldNative_pivot_unit
end CatalanCore.Uniform.Content.Generic.UR
























