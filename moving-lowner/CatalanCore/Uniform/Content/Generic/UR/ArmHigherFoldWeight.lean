module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL
open scoped Matrix

theorem armHigherFoldRowParity_flip (j : ℕ) (b : Bool) :
    armHigherRowParity j (!b) = !(armHigherRowParity j b) := by
  have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hcases with h | h <;> cases b <;>
    norm_num [armHigherRowParity, Nat.add_mod, h]

theorem armHigherFoldPeriods_flip (Q : ArmHigherPivotShape) (b : Bool) :
    armHigherPivotPeriods Q (!b) =
      ((armHigherPivotPeriods Q b).2, (armHigherPivotPeriods Q b).1) := by
  simp only [armHigherPivotPeriods, armHigherFoldRowParity_flip, Bool.not_not]

theorem armHigherFoldProject_flip (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (T : ArmHigherResidualType)
    (hSquare : (armHigherPivotPeriods Q T.parity).2.length =
      (armHigherPivotPeriods Q T.parity).1.length) :
    armHigherProjectDigits D M u x Q true T =
      armHigherProjectDigits D M u x Q false {T with parity := !T.parity} := by
  classical
  cases T with | mk I b j border =>
  have hget (xs : List ℕ) (i : Fin xs.length) : xs.get i = xs.getD i.val 0 :=
    (List.getD_eq_get xs 0 i).symm
  have hMatrix (first : Bool) :
      (Matrix.of fun i j : Fin (armHigherPivotPeriods Q b).1.length =>
        armHigherPivotEntry D M u x Q I first
          ((armHigherPivotPeriods Q b).1.getD i.val 0)
          ((armHigherPivotPeriods Q b).2.getD j.val 0)) =
      (Matrix.of fun i j : Fin (armHigherPivotPeriods Q b).1.length =>
        armHigherPivotEntry D M u x Q I first
          ((armHigherPivotPeriods Q b).2.getD j.val 0)
          ((armHigherPivotPeriods Q b).1.getD i.val 0)) := by
    apply Matrix.ext
    intro i j
    exact armHigherFoldEntry_symm D M u x Q I first _ _
  dsimp only at hSquare ⊢
  simp only [armHigherProjectDigits, armHigherLocalPivot,
    armHigherFoldPeriods_flip, Bool.not_not, hget, hSquare,
    Matrix.transpose, Matrix.of_apply, armHigherBorderDigit,
    ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, hMatrix]
  have hsize : (armHigherPivotPeriods Q (!b)).1.length =
      (armHigherPivotPeriods Q b).1.length := by
    rw [armHigherFoldPeriods_flip]
    exact hSquare
  let result (size : ℕ) : ArmHigherProjectedDigits :=
    let B₀ : Matrix (Fin size) (Fin size) (Polynomial ℚ) := fun i k =>
      armHigherPivotEntry D M u x Q I false
        ((armHigherPivotPeriods Q b).2.getD k.val 0)
        ((armHigherPivotPeriods Q b).1.getD i.val 0)
    let B₁ : Matrix (Fin size) (Fin size) (Polynomial ℚ) := fun i k =>
      armHigherPivotEntry D M u x Q I true
        ((armHigherPivotPeriods Q b).2.getD k.val 0)
        ((armHigherPivotPeriods Q b).1.getD i.val 0)
    let d := B₀.det
    let J := B₀.adjugate
    let digit (k : ℕ) (first : Bool) :=
      Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid I) k first false)
    let borderDigit (first : Bool) (i : Fin size) :=
      armHigherBorderDigit D M u x Q ⟨I,b,j,border⟩
        ((armHigherPivotPeriods Q b).2.getD i.val 0) first
    let component (second : Bool) :=
      let γ₀ k := if second then digit k false else 1
      let γ₁ k := if second then digit k true else 0
      let U₀ := J *ᵥ fun i => γ₀ ((armHigherPivotPeriods Q b).1.getD i.val 0)
      let cost := B₁ *ᵥ U₀
      let U₁ := J *ᵥ fun i => d * γ₁ ((armHigherPivotPeriods Q b).1.getD i.val 0) - cost i
      let initial₀ := if border then 0 else γ₀ j
      let initial₁ := if border then 0 else γ₁ j
      (initial₀ * d ^ 2 - (borderDigit false ⬝ᵥ U₀) * d,
        initial₁ * d ^ 2 - (borderDigit false ⬝ᵥ U₁) - (borderDigit true ⬝ᵥ U₀) * d)
    ⟨d^2, ((component false).1,(component true).1),
      ((component false).2,(component true).2)⟩
  change result (armHigherPivotPeriods Q b).1.length =
    result (armHigherPivotPeriods Q (!b)).1.length
  exact congrArg result hsize.symm

theorem armHigherFoldProject_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool)
    (R C : ArmHigherResidualType) (hp : R.parity = C.parity)
    (hj : R.period = C.period) (hb : R.border = C.border)
    (hPrefix : ∀ j first derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) j first derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) j first derivative) :
    armHigherProjectDigits D M u x Q side R = armHigherProjectDigits D M u x Q side C := by
  cases R with | mk I b j border =>
  cases C with | mk J b' j' border' =>
  dsimp only at hp hj hb hPrefix
  subst b'
  subst j'
  subst border'
  simp only [armHigherProjectDigits, armHigherLocalPivot, armHigherBorderDigit,
    armHigherPivotEntry, hPrefix]
  rfl

theorem armHigherFoldProject_leading_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool)
    (R C : ArmHigherResidualType) (hp : R.parity = C.parity)
    (hj : R.period = C.period) (hb : R.border = C.border)
    (hPrefix : ∀ j derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) j false derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) j false derivative) :
    (armHigherProjectDigits D M u x Q side R).leading =
      (armHigherProjectDigits D M u x Q side C).leading := by
  cases R with | mk I b j border =>
  cases C with | mk J b' j' border' =>
  dsimp only at hp hj hb hPrefix
  subst b'
  subst j'
  subst border'
  simp only [armHigherProjectDigits, armHigherLocalPivot, armHigherBorderDigit,
    armHigherPivotEntry, hPrefix]
  rfl

theorem armHigherFoldWeight_le_three (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2) : armHigherPivotWeight D M u x Q R C ≤ 3 := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  rw [hH]
  omega

theorem armHigherFoldWeight_off (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2) (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity)) :
    armHigherPivotWeight D M u x Q R C ≤ 2 := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  rw [hH, if_neg hOff]
  split_ifs <;> norm_num

theorem armHigherFoldWeight_sameLeading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2) (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity))
    (hL : (armHigherProjectDigits D M u x Q true R).leading =
      (armHigherProjectDigits D M u x Q false C).leading) :
    armHigherPivotWeight D M u x Q R C ≤ 1 := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  rw [hH, if_neg hOff, hL]
  simp only [mul_comm, sub_self, ne_eq, not_true_eq_false, ite_false]
  split_ifs <;> norm_num

theorem armHigherFoldWeight_sameDigits (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2) (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity))
    (hL : (armHigherProjectDigits D M u x Q true R).leading =
      (armHigherProjectDigits D M u x Q false C).leading)
    (hF : (armHigherProjectDigits D M u x Q true R).first =
      (armHigherProjectDigits D M u x Q false C).first) :
    armHigherPivotWeight D M u x Q R C = 0 := by
  classical
  have hz :
      (armHigherProjectDigits D M u x Q false C).leading.1 *
        (armHigherProjectDigits D M u x Q false C).first.2 -
        (armHigherProjectDigits D M u x Q false C).leading.2 *
        (armHigherProjectDigits D M u x Q false C).first.1 +
      ((armHigherProjectDigits D M u x Q false C).first.1 *
        (armHigherProjectDigits D M u x Q false C).leading.2 -
        (armHigherProjectDigits D M u x Q false C).first.2 *
        (armHigherProjectDigits D M u x Q false C).leading.1) = 0 := by ring
  unfold armHigherPivotWeight
  dsimp only
  rw [hH, if_neg hOff, hL, hF]
  simp only [mul_comm, sub_self, ne_eq, not_true_eq_false, ite_false, hz]
  norm_num


theorem armHigherFoldProject_pair (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hSquare : (armHigherPivotPeriods Q C.parity).2.length =
      (armHigherPivotPeriods Q C.parity).1.length)
    (hp : R.parity = !C.parity) (hj : R.period = C.period) (hb : R.border = C.border)
    (hPrefix : ∀ j first derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) j first derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) j first derivative) :
    armHigherProjectDigits D M u x Q true R = armHigherProjectDigits D M u x Q false C := by
  have hs : (armHigherPivotPeriods Q (!C.parity)).2.length =
      (armHigherPivotPeriods Q (!C.parity)).1.length := by
    simpa only [armHigherFoldPeriods_flip] using hSquare.symm
  have hf := armHigherFoldProject_flip D M u x Q {C with parity := !C.parity} hs
  have hc := armHigherFoldProject_congr D M u x Q true R
    {C with parity := !C.parity} hp hj hb hPrefix
  exact hc.trans (by simpa only [Bool.not_not] using hf)

theorem armHigherFoldProject_pair_leading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hSquare : (armHigherPivotPeriods Q C.parity).2.length =
      (armHigherPivotPeriods Q C.parity).1.length)
    (hp : R.parity = !C.parity) (hj : R.period = C.period) (hb : R.border = C.border)
    (hPrefix : ∀ j derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) j false derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) j false derivative) :
    (armHigherProjectDigits D M u x Q true R).leading =
      (armHigherProjectDigits D M u x Q false C).leading := by
  have hs : (armHigherPivotPeriods Q (!C.parity)).2.length =
      (armHigherPivotPeriods Q (!C.parity)).1.length := by
    simpa only [armHigherFoldPeriods_flip] using hSquare.symm
  have hf := congrArg ArmHigherProjectedDigits.leading
    (armHigherFoldProject_flip D M u x Q {C with parity := !C.parity} hs)
  have hc := armHigherFoldProject_leading_congr D M u x Q true R
    {C with parity := !C.parity} hp hj hb hPrefix
  exact hc.trans (by simpa only [Bool.not_not] using hf)

/-- The four-cell charge follows from prefix constancy and the residual-role
geometry. All digit comparisons here are raw prefix facts, not projected scores. -/
theorem armHigherFoldWeight_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (mixed : Bool) (R C : ArmHigherResidualType) (i j : Fin 4)
    (hH : armHigherOrder D = 2)
    (hSquare : (armHigherPivotPeriods (armHigherFoldShape M x) C.parity).2.length =
      (armHigherPivotPeriods (armHigherFoldShape M x) C.parity).1.length)
    (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity))
    (hRole : i.val / 2 = j.val / 2 →
      R.parity = !C.parity ∧ R.period = C.period ∧ R.border = C.border)
    (hLeading : i.val / 2 = j.val / 2 → ∀ k derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) k false derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) k false derivative)
    (hDigits : i.val / 2 = j.val / 2 → (mixed ≠ true ∨ i = j) → ∀ k first derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) k first derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) k first derivative) :
    armHigherPivotWeight D M u x (armHigherFoldShape M x) R C ≤
      armHigherFoldCellCharge mixed i j := by
  classical
  by_cases hperiod : i.val / 2 = j.val / 2
  · obtain ⟨hp,hj,hb⟩ := hRole hperiod
    by_cases hmix : mixed = true ∧ i ≠ j
    · rw [armHigherFoldCellCharge, if_pos hperiod, if_pos hmix]
      exact armHigherFoldWeight_sameLeading D M u x _ R C hH hOff
        (armHigherFoldProject_pair_leading D M u x _ R C hSquare hp hj hb
          (hLeading hperiod))
    · have hcase : mixed ≠ true ∨ i = j := by tauto
      have heq := armHigherFoldProject_pair D M u x _ R C hSquare hp hj hb
        (hDigits hperiod hcase)
      have hw := armHigherFoldWeight_sameDigits D M u x _ R C hH hOff
        (congrArg ArmHigherProjectedDigits.leading heq)
        (congrArg ArmHigherProjectedDigits.first heq)
      rw [armHigherFoldCellCharge, if_pos hperiod, if_neg hmix, hw]
  · rw [armHigherFoldCellCharge, if_neg hperiod]
    exact armHigherFoldWeight_off D M u x _ R C hH hOff

/-- The common-residue leading Schur cancellation supplies the missing unit
in the cross-period charge, including where an off-common test is unavailable. -/
theorem armHigherFoldWeight_schur (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2)
    (hZero : armHigherLeadingSchur D M u x Q R C = 0) :
    armHigherPivotWeight D M u x Q R C ≤ 2 := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  rw [hH]
  simp only [hZero, ite_true]
  split_ifs <;> norm_num

/-- The complete four-cell algebra, allowing a common-residue cross-period pair. -/
theorem armHigherFoldWeight_cell_all (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (mixed : Bool) (R C : ArmHigherResidualType) (i j : Fin 4)
    (hH : armHigherOrder D = 2)
    (hSquare : (armHigherPivotPeriods (armHigherFoldShape M x) C.parity).2.length =
      (armHigherPivotPeriods (armHigherFoldShape M x) C.parity).1.length)
    (hCross : i.val / 2 ≠ j.val / 2 →
      (¬ (R.cell = C.cell ∧ R.parity = C.parity)) ∨
        armHigherLeadingSchur D M u x (armHigherFoldShape M x) R C = 0)
    (hRole : i.val / 2 = j.val / 2 →
      R.parity = !C.parity ∧ R.period = C.period ∧ R.border = C.border)
    (hLeading : i.val / 2 = j.val / 2 → ∀ k derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) k false derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) k false derivative)
    (hDigits : i.val / 2 = j.val / 2 → (mixed ≠ true ∨ i = j) → ∀ k first derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) k first derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) k first derivative) :
    armHigherPivotWeight D M u x (armHigherFoldShape M x) R C ≤
      armHigherFoldCellCharge mixed i j := by
  classical
  by_cases hperiod : i.val / 2 = j.val / 2
  · have hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity) := by
      obtain ⟨hp,_,_⟩ := hRole hperiod
      intro hh
      have hbad : C.parity = !C.parity := hh.2.symm.trans hp
      have hne (b : Bool) : b ≠ !b := by cases b <;> decide
      exact hne _ hbad
    exact armHigherFoldWeight_cell D M u x mixed R C i j hH hSquare hOff
      hRole hLeading hDigits
  · rw [armHigherFoldCellCharge, if_neg hperiod]
    rcases hCross hperiod with hOff | hZero
    · exact armHigherFoldWeight_off D M u x _ R C hH hOff
    · exact armHigherFoldWeight_schur D M u x _ R C hH hZero

private theorem foldWeightFloor_unit (period : ℕ) {x r : ℚ}
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) :
    ⌊((period : ℚ) * x + r) / x⌋ = (period : ℤ) := by
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hx).mpr
    push_cast
    linarith only [hr₀]
  · apply (div_lt_iff₀ hx).mpr
    push_cast
    nlinarith only [hr₁]

private theorem foldWeightFloor_half (period : ℕ) {x r : ℚ}
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) :
    ⌊((period : ℚ) * x + r) / x + 1 / 2⌋ =
      (period : ℤ) + if r < x / 2 then 0 else 1 := by
  by_cases hhalf : r < x / 2
  · simp only [hhalf, ite_true, add_zero]
    apply Int.floor_eq_iff.mpr
    constructor
    · have h := div_nonneg hr₀ hx.le
      have he : ((period : ℚ) * x + r) / x = (period : ℚ) + r / x := by
        field_simp [hx.ne']
        <;> ring
      rw [he]
      push_cast
      linarith only [h]
    · have h : r / x < 1 / 2 := (div_lt_iff₀ hx).mpr (by linarith only [hhalf])
      have he : ((period : ℚ) * x + r) / x = (period : ℚ) + r / x := by
        field_simp [hx.ne']
        <;> ring
      rw [he]
      push_cast
      linarith only [h]
  · simp only [hhalf, ite_false]
    apply Int.floor_eq_iff.mpr
    constructor
    · have h : 1 / 2 ≤ r / x := (le_div_iff₀ hx).mpr (by linarith only [le_of_not_gt hhalf])
      have he : ((period : ℚ) * x + r) / x = (period : ℚ) + r / x := by
        field_simp [hx.ne']
        <;> ring
      rw [he]
      push_cast
      linarith only [h]
    · have h := (div_lt_one hx).mpr hr₁
      have he : ((period : ℚ) * x + r) / x = (period : ℚ) + r / x := by
        field_simp [hx.ne']
        <;> ring
      rw [he]
      push_cast
      linarith only [h]

/-- Only the active order's counts enter this coefficient; lower orders do
not need an irrelevant count hypothesis. -/
private theorem foldWeightPrefix_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x r r' : ℚ) (period : ℕ) (first derivative : Bool)
    (hcount : ∀ t ∈ D.collectedTerms,
      t.2.1 = armHigherOrder D - (if first then 1 else 0) →
      ⌊((period : ℚ) * x + r - armModeRankMove M 1 + armModeRankMove M t.1) / x +
        1 - (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den⌋ =
      ⌊((period : ℚ) * x + r' - armModeRankMove M 1 + armModeRankMove M t.1) / x +
        1 - (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den⌋) :
    armHigherPrefixDigit D M u x r period first derivative =
      armHigherPrefixDigit D M u x r' period first derivative := by
  unfold armHigherPrefixDigit
  dsimp only
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨ht, hord⟩ := List.mem_filter.mp ht
  have ho : t.2.1 = armHigherOrder D - (if first then 1 else 0) := by simpa using hord
  rw [hcount t ht ho]

private theorem foldWeightPrefix_leading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r r' : ℚ} (period : ℕ) (derivative : Bool)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hr'₀ : 0 ≤ r') (hr'₁ : r' < x) :
    armHigherPrefixDigit D M u x r period false derivative =
      armHigherPrefixDigit D M u x r' period false derivative := by
  apply foldWeightPrefix_congr
  intro t ht hord
  have ho : t.2.1 = 2 := by simpa only [hH, Bool.false_eq_true, ite_false, Nat.sub_zero] using hord
  have hunit : t.1 = 1 := by
    rcases hSupport.2.2 t ht with h | ⟨_, _, hh⟩
    · exact h
    · omega
  have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
    have hb := lownerLambdaPoleIndex_bounds (1 : ℚ) u
    norm_num only [Rat.den_one] at hb
    omega
  simp only [hunit, hpole, Rat.den_one, Nat.cast_one, div_one, sub_add_cancel,
    add_sub_cancel_right]
  exact (foldWeightFloor_unit period hx hr₀ hr₁).trans
    (foldWeightFloor_unit period hx hr'₀ hr'₁).symm

private theorem foldWeightPrefix_unit_all (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r r' : ℚ} (period : ℕ) (first derivative : Bool)
    (hSupport : armHigherStructuredSupport D) (hUnit : (1 / 2 : ℚ) ∉ D.shifts)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hr'₀ : 0 ≤ r') (hr'₁ : r' < x) :
    armHigherPrefixDigit D M u x r period first derivative =
      armHigherPrefixDigit D M u x r' period first derivative := by
  apply foldWeightPrefix_congr
  intro t ht _
  have hunit : t.1 = 1 := by
    rcases hSupport.2.2 t ht with h | ⟨_, hh, _⟩
    · exact h
    · exfalso
      apply hUnit
      apply List.mem_eraseDups.mpr
      exact List.mem_map.mpr ⟨t, ht, hh⟩
  have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
    have hb := lownerLambdaPoleIndex_bounds (1 : ℚ) u
    norm_num only [Rat.den_one] at hb
    omega
  simp only [hunit, hpole, Rat.den_one, Nat.cast_one, div_one, sub_add_cancel,
    add_sub_cancel_right]
  exact (foldWeightFloor_unit period hx hr₀ hr₁).trans
    (foldWeightFloor_unit period hx hr'₀ hr'₁).symm

private theorem foldWeightCount_sameHalf (period : ℕ) {x r r' : ℚ} (g phase : ℚ)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hr'₀ : 0 ≤ r') (hr'₁ : r' < x)
    (hphase : phase = 1 ∨ phase = 1 / 2) (hhalf : r < x / 2 ↔ r' < x / 2) :
    ⌊((period : ℚ) * x + r - g + g) / x + 1 - phase⌋ =
      ⌊((period : ℚ) * x + r' - g + g) / x + 1 - phase⌋ := by
  rcases hphase with h | h
  · simp only [h, sub_add_cancel, add_sub_cancel_right]
    exact (foldWeightFloor_unit period hx hr₀ hr₁).trans
      (foldWeightFloor_unit period hx hr'₀ hr'₁).symm
  · have he (r : ℚ) : ((period : ℚ) * x + r - g + g) / x + 1 - phase =
        ((period : ℚ) * x + r) / x + 1 / 2 := by rw [h]; ring
    rw [he, he, foldWeightFloor_half period hx hr₀ hr₁,
      foldWeightFloor_half period hx hr'₀ hr'₁]
    simp only [hhalf]

private theorem foldWeightPrefix_sameHalf (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r r' : ℚ} (period : ℕ) (first derivative : Bool)
    (hSupport : armHigherStructuredSupport D)
    (hMove : armModeRankMove M (1 / 2) = armModeRankMove M 1)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hr'₀ : 0 ≤ r') (hr'₁ : r' < x)
    (hhalf : r < x / 2 ↔ r' < x / 2) :
    armHigherPrefixDigit D M u x r period first derivative =
      armHigherPrefixDigit D M u x r' period first derivative := by
  apply foldWeightPrefix_congr
  intro t ht _
  rcases hSupport.2.2 t ht with hunit | ⟨_, hhalfShift, _⟩
  · have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
      have hb := lownerLambdaPoleIndex_bounds (1 : ℚ) u
      norm_num only [Rat.den_one] at hb
      omega
    simp only [hunit, hpole, Rat.den_one, Nat.cast_one, div_one, sub_add_cancel,
      add_sub_cancel_right]
    exact (foldWeightFloor_unit period hx hr₀ hr₁).trans
      (foldWeightFloor_unit period hx hr'₀ hr'₁).symm
  · rw [hhalfShift, hMove]
    apply foldWeightCount_sameHalf period (armModeRankMove M 1)
      ((lownerLambdaPoleIndex (1 / 2) u : ℚ) / (1 / 2 : ℚ).den)
      hx hr₀ hr₁ hr'₀ hr'₁ _ hhalf
    obtain ⟨hp₀, hp₁⟩ := lownerLambdaPoleIndex_bounds (1 / 2 : ℚ) u
    have hden : (1 / 2 : ℚ).den = 2 := by norm_num
    rw [hden] at hp₁ ⊢
    have he : lownerLambdaPoleIndex (1 / 2 : ℚ) u = 1 ∨
        lownerLambdaPoleIndex (1 / 2 : ℚ) u = 2 := by omega
    rcases he with h | h
    · right
      norm_num [h]
    · left
      norm_num [h]

theorem armHigherFold_weight (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hFold : armHigherFoldGuard D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x (armHigherFoldShape M x))
    (R C : ArmHigherResidualType)
    (hR : R.cell ∈ armHigherResidueCells D M u x)
    (hC : C.cell ∈ armHigherResidueCells D M u x) :
    armHigherPivotWeight D M u x (armHigherFoldShape M x) R C ≤
      (if R.cell = C.cell ∧ R.parity = C.parity then 3
       else if R.period = C.period ∧ R.border = C.border ∧ R.parity ≠ C.parity then
         (if D.shifts.contains (1/2) then
           (if (armHigherCellMid R.cell < x/2 ↔ armHigherCellMid C.cell < x/2) then 0 else 1)
          else 0)
       else 2) := by
  classical
  have hSupport := hFold.1.1
  have hx : 0 < x := hFold.1.2.2.1
  have hH : armHigherOrder D = 2 := hFold.2.1
  have hBoundsR := armHigherResidueCells_bounds D M u hx hR
  have hBoundsC := armHigherResidueCells_bounds D M u hx hC
  have hr0 : 0 ≤ armHigherCellMid R.cell := by
    dsimp only [armHigherCellMid]; linarith only [hBoundsR.1,hBoundsR.2.1]
  have hr1 : armHigherCellMid R.cell < x := by
    dsimp only [armHigherCellMid]; linarith only [hBoundsR.2.1,hBoundsR.2.2]
  have hc0 : 0 ≤ armHigherCellMid C.cell := by
    dsimp only [armHigherCellMid]; linarith only [hBoundsC.1,hBoundsC.2.1]
  have hc1 : armHigherCellMid C.cell < x := by
    dsimp only [armHigherCellMid]; linarith only [hBoundsC.2.1,hBoundsC.2.2]
  by_cases hCommon : R.cell = C.cell ∧ R.parity = C.parity
  · rw [if_pos hCommon]
    exact armHigherFoldWeight_le_three D M u x _ R C hH
  rw [if_neg hCommon]
  by_cases hRole : R.period = C.period ∧ R.border = C.border ∧ R.parity ≠ C.parity
  · rw [if_pos hRole]
    obtain ⟨hj,hb,hpne⟩ := hRole
    have hp : R.parity = !C.parity := by
      cases hr : R.parity <;> cases hc : C.parity <;> simp_all
    have hSquare := (hAdmit C.cell hC C.parity).1
    have hL := armHigherFoldProject_pair_leading D M u x _ R C hSquare hp hj hb
      (fun k derivative => foldWeightPrefix_leading D M u k derivative hSupport hH
        hx hr0 hr1 hc0 hc1)
    by_cases hHalf : (1/2 : ℚ) ∈ D.shifts
    · have hContains : D.shifts.contains (1/2) = true := List.contains_iff_mem.mpr hHalf
      rw [hContains, if_pos rfl]
      by_cases hhalf : armHigherCellMid R.cell < x/2 ↔ armHigherCellMid C.cell < x/2
      · rw [if_pos hhalf]
        have hMove : armModeRankMove M (1/2) = armModeRankMove M 1 :=
          hFold.2.2.2.2.resolve_left (not_not.mpr hHalf)
        have heq := armHigherFoldProject_pair D M u x _ R C hSquare hp hj hb
          (fun k first derivative => foldWeightPrefix_sameHalf D M u k first derivative
            hSupport hMove hx hr0 hr1 hc0 hc1 hhalf)
        rw [armHigherFoldWeight_sameDigits D M u x _ R C hH hCommon
          (congrArg ArmHigherProjectedDigits.leading heq)
          (congrArg ArmHigherProjectedDigits.first heq)]
      · rw [if_neg hhalf]
        exact armHigherFoldWeight_sameLeading D M u x _ R C hH hCommon hL
    · have hContains : D.shifts.contains (1/2) = false := by
        exact Bool.eq_false_iff.mpr (fun hh => hHalf (List.contains_iff_mem.mp hh))
      rw [hContains, if_neg Bool.false_ne_true]
      have heq := armHigherFoldProject_pair D M u x _ R C hSquare hp hj hb
        (fun k first derivative => foldWeightPrefix_unit_all D M u k first derivative
          hSupport hHalf hx hr0 hr1 hc0 hc1)
      rw [armHigherFoldWeight_sameDigits D M u x _ R C hH hCommon
        (congrArg ArmHigherProjectedDigits.leading heq)
        (congrArg ArmHigherProjectedDigits.first heq)]
  · rw [if_neg hRole]
    exact armHigherFoldWeight_off D M u x _ R C hH hCommon

end CatalanCore.Uniform.Content.Generic.UR
