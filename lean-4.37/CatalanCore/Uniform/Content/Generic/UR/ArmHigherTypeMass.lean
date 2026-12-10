module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
public import CatalanCore.Uniform.Content.Generic.UR.LownerFibreCopied
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL Finset

/-- Uniform label-count error from endpoint rounding and paired deletions. -/
def armHigherPhysicalCountError (D : TranslatedArmDesign) (_M : TranslatedArmMode) : ℕ :=
  D.depth + 12

/-- Border complements add at most one raw parity-count error. -/
def armHigherResidualCountError (D : TranslatedArmDesign) (_M : TranslatedArmMode) : ℕ :=
  D.depth + 13
/-- The actual physical labels of one native side. These are exactly the
row and column sets of `armNativeFrame`, independently of its scalar probe. -/
def armHigherPhysicalSide (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (isRow : Bool) : Finset ℤ :=
  if isRow then rowSet n (armModeSuffixAt M n) deleted
  else colSet n (armModeSuffixAt M n) deleted

/-- One period and relative parity in the translated coordinate w = t + G.
The residue window is half open, just as the physical label intervals are.
Relative parity includes the actual common-rank and unit-shift offsets. -/
noncomputable def armHigherTypeLabels (M : TranslatedArmMode) (n p : ℕ)
    (T : ArmHigherResidualType) : Finset ℤ := by
  classical
  let G := armModeMoveAt M n 1
  let b : ℤ := ((if T.parity then 1 else 0) - (n : ℤ) - G) % 2
  let residues := (Copied.lownerLambdaParityResidues n
    (-(T.cell.hi : ℝ)) (-(T.cell.lo : ℝ)) b).filter
      (fun z => 0 ≤ -z ∧ -z < (p : ℤ))
  exact residues.image fun (z : ℤ) => (p : ℤ) * T.period - z - G
/-- Physical occupancy of an A1 residue cell, evaluated at its midpoint.
It is constant in the cell interior, including either suffix orientation. -/
def armHigherPhysicalTypeMass (M : TranslatedArmMode) (isRow : Bool)
    (x : ℚ) (T : ArmHigherResidualType) : ℚ :=
  let g := armModeRankMove M 1
  let s := armModeRankSuffix M
  let w := (T.period : ℚ) * x + armHigherCellMid T.cell
  if (g ≤ w ∧ w < g + 1) ∨
      (g + 1 ≤ w ∧ w < g + 1 + 2 * s ∧
        armHigherRowParity T.period T.parity = isRow)
  then armHigherTypeMass T else 0

/-- Count actual native labels of one physical type. The border flag does
not change a physical count; it changes the residual role below. -/
noncomputable def armHigherPhysicalTypeCount (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (isRow : Bool)
    (T : ArmHigherResidualType) : ℕ :=
  ((armHigherTypeLabels M n p T) ∩ armHigherPhysicalSide M n deleted isRow).card

/-- Ordinary residual types are physical labels. Border types are labels
of an opposite pivot missing from the opposite physical side. A2's type
membership supplies the corresponding pivot-period membership. -/
noncomputable def armHigherResidualTypeCount (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (isRow : Bool)
    (T : ArmHigherResidualType) : ℕ :=
  if T.border then
    ((armHigherTypeLabels M n p T) \ armHigherPhysicalSide M n deleted (!isRow)).card
  else armHigherPhysicalTypeCount M n deleted p isRow T

/-- The label sets defining the count are the row and column labels of the
native frame itself. -/
theorem armHigherPhysicalSide_frame (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {K : Type*} [Field K] (n : ℕ) (deleted : List ℕ) (z : K) (isRow : Bool) :
    armHigherPhysicalSide M n deleted isRow =
      (if isRow then (armNativeFrame D M n deleted z).R
       else (armNativeFrame D M n deleted z).C) := by
  cases isRow <;>
    simp only [armHigherPhysicalSide, armNativeFrame, Bool.false_eq_true,
      if_false, if_true, frameOfCell_R, frameOfCell_C]

private theorem armHigher_weighted_list_error {α : Type*}
    (ts : List α) (count mass : α → ℝ) (weight : α → ℤ)
    (C : ℝ) (W : ℕ) (hC : 0 ≤ C)
    (hc : ∀ t ∈ ts, |count t - mass t| ≤ C)
    (hw : ∀ t ∈ ts, |weight t| ≤ (W : ℤ)) :
    |(ts.map (fun t => count t * (weight t : ℝ))).sum -
      (ts.map (fun t => mass t * (weight t : ℝ))).sum| ≤
      C * (ts.length : ℝ) * (W : ℝ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := hc t (by simp)
    have htw : |(weight t : ℝ)| ≤ (W : ℝ) := by
      exact_mod_cast hw t (by simp)
    have hterm : |count t * (weight t : ℝ) - mass t * (weight t : ℝ)| ≤ C * W := by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul ht htw (abs_nonneg _) hC
    have htail := ih (fun a ha => hc a (by simp [ha]))
      (fun a ha => hw a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ = |(count t * (weight t : ℝ) - mass t * (weight t : ℝ)) +
          ((ts.map (fun a => count a * (weight a : ℝ))).sum -
           (ts.map (fun a => mass a * (weight a : ℝ))).sum)| := by congr 1 <;> ring
      _ ≤ |count t * (weight t : ℝ) - mass t * (weight t : ℝ)| +
          |(ts.map (fun a => count a * (weight a : ℝ))).sum -
           (ts.map (fun a => mass a * (weight a : ℝ))).sum| := abs_add_le _ _
      _ ≤ C * W + C * (ts.length : ℝ) * W := add_le_add hterm htail
      _ = C * ((ts.length : ℝ) + 1) * W := by ring

/-- The complete translated period has half the cell width in each relative
parity, with an error at most one integer label. Reflection converts the
half-open cell into the existing arithmetic progression count. -/
private theorem armHigher_type_labels_count_bounds (M : TranslatedArmMode)
    (n p : ℕ) (T : ArmHigherResidualType)
    (hlo : 0 ≤ T.cell.lo) (hlu : T.cell.lo ≤ T.cell.hi)
    (hprod : (n : ℚ) * T.cell.hi ≤ (p : ℚ)) :
    |((armHigherTypeLabels M n p T).card : ℝ) -
      (n : ℝ) * (armHigherTypeMass T : ℝ)| ≤ 1 := by
  classical
  let G := armModeMoveAt M n 1
  let b : ℤ := ((if T.parity then 1 else 0) - (n : ℤ) - G) % 2
  have hb₀ : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
  have hb₁ : b < 2 := Int.emod_lt_of_pos _ (by norm_num)
  let rs := Copied.lownerLambdaParityResidues n (-(T.cell.hi : ℝ)) (-(T.cell.lo : ℝ)) b
  have hfilter : ∀ z ∈ rs, 0 ≤ -z ∧ -z < (p : ℤ) := by
    intro z hz
    obtain ⟨_, hzlo, hzhi⟩ :=
      (Copied.lownerLambdaParityResidues_mem_iff n (-(T.cell.hi : ℝ))
        (-(T.cell.lo : ℝ)) hb₀ hb₁).mp hz
    have hloR : (0 : ℝ) ≤ T.cell.lo := by exact_mod_cast hlo
    have hprodR : (n : ℝ) * (T.cell.hi : ℝ) ≤ p := by exact_mod_cast hprod
    have hneg : (z : ℝ) ≤ 0 := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hloR
      linarith only [hzhi, this]
    have hltp : -(z : ℝ) < (p : ℝ) := by linarith only [hzlo, hprodR]
    exact ⟨by exact_mod_cast (neg_nonneg.mpr hneg), by exact_mod_cast hltp⟩
  have hcard : (armHigherTypeLabels M n p T).card = rs.card := by
    change ((rs.filter (fun z => 0 ≤ -z ∧ -z < (p : ℤ))).image
      (fun (z : ℤ) => (p : ℤ) * T.period - z - G)).card = rs.card
    rw [Finset.filter_eq_self.mpr hfilter]
    apply Finset.card_image_of_injective
    intro a c hac
    change (p : ℤ) * T.period - a - G = (p : ℤ) * T.period - c - G at hac
    omega
  rw [hcard]
  have hh : -(T.cell.hi : ℝ) ≤ -(T.cell.lo : ℝ) := by
    exact_mod_cast neg_le_neg hlu
  have herr := Copied.lownerLambdaParityResidues_error n hh b
  have heq : (n : ℝ) * ((-(T.cell.lo : ℝ)) - (-(T.cell.hi : ℝ))) / 2 =
      (n : ℝ) * (armHigherTypeMass T : ℝ) := by
    simp only [armHigherTypeMass, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
    ring
  rw [heq] at herr
  exact herr
private theorem armHigher_type_labels_subcell_count (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n p u : ℕ) (hn : 0 < n) (hp : 0 < p)
    (T : ArmHigherResidualType) (I : ArmHigherResidueCell)
    (hI : I ∈ armHigherResidueCells D M u ((p : ℚ) / n))
    (hsublo : I.lo ≤ T.cell.lo) (hlu : T.cell.lo ≤ T.cell.hi) (hsubhi : T.cell.hi ≤ I.hi) :
    |((armHigherTypeLabels M n p T).card : ℝ) -
      (n : ℝ) * (armHigherTypeMass T : ℝ)| ≤ 1 := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos (by exact_mod_cast hp) hnq
  obtain ⟨hlo, _, hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  apply armHigher_type_labels_count_bounds M n p T (hlo.trans hsublo) hlu
  calc
    _ ≤ (n : ℚ) * ((p : ℚ) / n) :=
      mul_le_mul_of_nonneg_left (hsubhi.trans hhi) hnq.le
    _ = p := by field_simp

/-- The raw period/parity labels of one generated A1 cell have its mass
up to at most one integer label. -/
theorem armHigher_type_labels_count (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (hn : 0 < n) (hp : 0 < p) (T : ArmHigherResidualType)
    (hI : T.cell ∈ armHigherResidueCells D M u ((p : ℚ) / n)) :
    |((armHigherTypeLabels M n p T).card : ℝ) -
      (n : ℝ) * (armHigherTypeMass T : ℝ)| ≤ 1 := by
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
  have hlt := (armHigherResidueCells_bounds D M u hx hI).2.1
  exact armHigher_type_labels_subcell_count D M n p u hn hp T T.cell hI le_rfl hlt.le le_rfl
private theorem armHigher_core_mem (n : ℕ) (deleted : List ℕ) (t : ℤ) :
    t ∈ coreSet n deleted ↔
      0 ≤ t ∧ t < (n : ℤ) ∧ t ∉ deleted.map (fun (d : ℕ) => (d : ℤ)) := by
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hu, hud⟩ := Finset.mem_filter.mp hu
    have hu := Finset.mem_range.mp hu
    refine ⟨Int.natCast_nonneg u, by exact_mod_cast hu, ?_⟩
    simpa only [List.mem_map, Int.natCast_inj, exists_eq_right] using hud
  · rintro ⟨ht₀, htn, htd⟩
    have he : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht₀
    apply Finset.mem_image.mpr
    refine ⟨t.toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, he⟩
    · exact_mod_cast (show (t.toNat : ℤ) < (n : ℤ) by rwa [he])
    · intro hd
      exact htd (List.mem_map.mpr ⟨t.toNat, hd, he⟩)

private theorem armHigher_suffix_mem (n m e : ℕ) (he : e < 2) (t : ℤ) :
    t ∈ (Finset.range m).image (fun i : ℕ => (n : ℤ) + 2 * i + e) ↔
      (n : ℤ) ≤ t ∧ t < (n : ℤ) + 2 * m ∧ (t - n) % 2 = e := by
  constructor
  · intro ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have hi' := Finset.mem_range.mp hi
    omega
  · rintro ⟨hlo, hhi, hpar⟩
    let i := ((t - n) / 2).toNat
    have hi₀ : 0 ≤ (t - n) / 2 := Int.ediv_nonneg (by omega) (by norm_num)
    have hiZ : (i : ℤ) = (t - n) / 2 := Int.toNat_of_nonneg hi₀
    have hit : i < m := by omega
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_range.mpr hit, by omega⟩

private theorem armHigher_physical_side_mem (M : TranslatedArmMode) (n : ℕ)
    (deleted : List ℕ) (isRow : Bool) (t : ℤ) :
    t ∈ armHigherPhysicalSide M n deleted isRow ↔
      (0 ≤ t ∧ t < (n : ℤ) ∧ t ∉ deleted.map (fun (d : ℕ) => (d : ℤ))) ∨
      ((n : ℤ) ≤ t ∧ t < (n : ℤ) + 2 * armModeSuffixAt M n ∧
        (t - n) % 2 = (if isRow then 0 else 1)) := by
  cases isRow
  · simp only [armHigherPhysicalSide, Bool.false_eq_true, if_false, colSet,
      Finset.mem_union, armHigher_core_mem]
    have hs := armHigher_suffix_mem n (armModeSuffixAt M n) 1 (by norm_num) t
    simpa only [Nat.cast_one] using (or_congr Iff.rfl hs)
  · simp only [armHigherPhysicalSide, if_true, rowSet, Finset.mem_union,
      armHigher_core_mem]
    have hs := armHigher_suffix_mem n (armModeSuffixAt M n) 0 (by norm_num) t
    simpa only [Nat.cast_zero, add_zero] using (or_congr Iff.rfl hs)

private theorem armHigher_count_constant_off_bad (labels side bad : Finset ℤ)
    (P : Prop) [Decidable P]
    (h : ∀ t ∈ labels, t ∉ bad → (t ∈ side ↔ P)) :
    |((labels ∩ side).card : ℝ) - (if P then (labels.card : ℝ) else 0)| ≤
      (bad.card : ℝ) := by
  classical
  by_cases hP : P
  · rw [if_pos hP]
    have hsub : labels \ side ⊆ bad := by
      intro t ht
      obtain ⟨htl, hts⟩ := Finset.mem_sdiff.mp ht
      by_contra htb
      exact hts ((h t htl htb).mpr hP)
    have hc := Finset.card_le_card hsub
    have he := Finset.card_sdiff_add_card_inter labels side
    have hcR : ((labels \ side).card : ℝ) ≤ bad.card := by exact_mod_cast hc
    have heR : ((labels \ side).card : ℝ) + (labels ∩ side).card = labels.card := by
      exact_mod_cast he
    rw [abs_of_nonpos (by linarith only [heR, Nat.cast_nonneg (α := ℝ) (labels \ side).card])]
    linarith only [hcR, heR]
  · rw [if_neg hP, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    obtain ⟨htl, hts⟩ := Finset.mem_inter.mp ht
    by_contra htb
    exact hP ((h t htl htb).mp hts)
private theorem armHigher_type_labels_mem (M : TranslatedArmMode) (n p : ℕ)
    (T : ArmHigherResidualType) (t : ℤ) :
    t ∈ armHigherTypeLabels M n p T ↔
      ∃ ω : ℤ, 0 ≤ ω ∧ ω < (p : ℤ) ∧
        (n : ℚ) * T.cell.lo ≤ (ω : ℚ) ∧ (ω : ℚ) < (n : ℚ) * T.cell.hi ∧
        (ω + n + armModeMoveAt M n 1) % 2 = (if T.parity then 1 else 0) ∧
        t = (p : ℤ) * T.period + ω - armModeMoveAt M n 1 := by
  classical
  let G := armModeMoveAt M n 1
  let b : ℤ := ((if T.parity then 1 else 0) - (n : ℤ) - G) % 2
  have hb₀ : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
  have hb₁ : b < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have hβ : (if T.parity then (1 : ℤ) else 0) = 0 ∨
      (if T.parity then (1 : ℤ) else 0) = 1 := by cases T.parity <;> simp
  constructor
  · intro ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hz, hzr⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzp, hzl, hzh⟩ :=
      (Copied.lownerLambdaParityResidues_mem_iff n (-(T.cell.hi : ℝ))
        (-(T.cell.lo : ℝ)) hb₀ hb₁).mp hz
    refine ⟨-z, hzr.1, hzr.2, ?_, ?_, ?_, by ring⟩
    · have hh : (n : ℝ) * (T.cell.lo : ℝ) ≤ (-z : ℤ) := by
        push_cast
        linarith only [hzh]
      exact_mod_cast hh
    · have hh : ((-z : ℤ) : ℝ) < (n : ℝ) * (T.cell.hi : ℝ) := by
        push_cast
        linarith only [hzl]
      exact_mod_cast hh
    · change (-z + (n : ℤ) + G) % 2 = _
      dsimp [b] at hzp
      omega
  · rintro ⟨ω, hω₀, hωp, hlo, hhi, hpar, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨-ω, Finset.mem_filter.mpr ⟨?_, by simpa only [neg_neg] using And.intro hω₀ hωp⟩,
      by ring⟩
    apply (Copied.lownerLambdaParityResidues_mem_iff n (-(T.cell.hi : ℝ))
      (-(T.cell.lo : ℝ)) hb₀ hb₁).mpr
    refine ⟨?_, ?_, ?_⟩
    · change (-ω) % 2 = ((if T.parity then 1 else 0) - (n : ℤ) - G) % 2
      change (ω + (n : ℤ) + G) % 2 = _ at hpar
      omega
    · have hh : (ω : ℝ) < (n : ℝ) * (T.cell.hi : ℝ) := by exact_mod_cast hhi
      push_cast
      linarith only [hh]
    · have hh : (n : ℝ) * (T.cell.lo : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hlo
      push_cast
      linarith only [hh]

private theorem armHigher_cell_threshold_const (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) {x : ℚ} (hx : 0 < x)
    {T : ArmHigherResidualType}
    (I : ArmHigherResidueCell) (hI : I ∈ armHigherResidueCells D M u x)
    (hsublo : I.lo ≤ T.cell.lo) (hsubhi : T.cell.hi ≤ I.hi) {a r : ℚ}
    (ha : a ∈ [armModeRankMove M 1, armModeRankMove M 1 + 1,
      armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M])
    (hrlo : T.cell.lo < r) (hrhi : r < T.cell.hi) :
    ((T.period : ℚ) * x + r < a ↔
      (T.period : ℚ) * x + armHigherCellMid T.cell < a) := by
  have hlt : T.cell.lo < T.cell.hi := hrlo.trans hrhi
  have hmlo : I.lo < armHigherCellMid T.cell := by
    dsimp [armHigherCellMid]
    linarith only [hlt, hsublo, hsubhi]
  have hmhi : armHigherCellMid T.cell < I.hi := by
    dsimp [armHigherCellMid]
    linarith only [hlt, hsublo, hsubhi]
  have hcut : armHigherResidue x a ∈ armHigherResidueCuts D M x := by
    unfold armHigherResidueCuts
    apply List.mem_map.mpr
    exact ⟨a, List.mem_append_left _ ha, rfl⟩
  have hf := armHigherResidueCells_floor_const D M u hx hI (Or.inr hcut)
    (hsublo.trans_lt hrlo) (hrhi.trans_le hsubhi) hmlo hmhi
  have he (z : ℚ) :
      ((T.period : ℚ) * x + z < a ↔ ⌊(z - a) / x⌋ < -(T.period : ℤ)) := by
    rw [Int.floor_lt, div_lt_iff₀ hx]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  rw [he r, he (armHigherCellMid T.cell), hf]
private theorem armHigher_physical_side_rounded (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hM : M.Covers D.shifts) (n : ℕ)
    (deleted : List ℕ) (isRow : Bool) (t : ℤ)
    (htd : t ∉ deleted.map (fun (d : ℕ) => (d : ℤ)))
    (ht₀ : t ≠ 0) (htn : t ≠ (n : ℤ))
    (hte : t ≠ (n : ℤ) + 2 * armModeSuffixAt M n)
    (hte₁ : t ≠ (n : ℤ) + 2 * armModeSuffixAt M n + 1)
    (hte₂ : t ≠ (n : ℤ) + 2 * armModeSuffixAt M n + 2) :
    let G := armModeMoveAt M n 1
    let g := armModeRankMove M 1
    let s := armModeRankSuffix M
    t ∈ armHigherPhysicalSide M n deleted isRow ↔
      ((n : ℚ) * g ≤ (t : ℚ) + G ∧ (t : ℚ) + G < (n : ℚ) * g + n) ∨
      ((n : ℚ) * g + n ≤ (t : ℚ) + G ∧
        (t : ℚ) + G < (n : ℚ) * g + n + 2 * ((n : ℚ) * s) ∧
        (t - n) % 2 = (if isRow then 0 else 1)) := by
  dsimp only
  let G := armModeMoveAt M n 1
  let m := armModeSuffixAt M n
  let g := armModeRankMove M 1
  let s := armModeRankSuffix M
  have hglo : (G : ℚ) ≤ g * n :=
    Nat.floor_le (mul_nonneg (armModeRankMove_nonneg M hM 1) (Nat.cast_nonneg n))
  have hghi : g * (n : ℚ) < (G : ℚ) + 1 := Nat.lt_floor_add_one _
  have hslo : (m : ℚ) ≤ s * n :=
    Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM).le (Nat.cast_nonneg n))
  have hshi : s * (n : ℚ) < (m : ℚ) + 1 := Nat.lt_floor_add_one _
  have hstart : 0 ≤ t ↔ (n : ℚ) * g ≤ (t : ℚ) + G := by
    constructor
    · intro ht
      have ht' : (1 : ℚ) ≤ t := by exact_mod_cast (show (1 : ℤ) ≤ t by omega)
      nlinarith only [ht', hghi]
    · intro ht
      have ht' : (0 : ℚ) ≤ t := by nlinarith only [ht, hglo]
      exact_mod_cast ht'
  have hcommon : t < (n : ℤ) ↔ (t : ℚ) + G < (n : ℚ) * g + n := by
    constructor
    · intro ht
      have ht' : (t : ℚ) < n := by exact_mod_cast ht
      nlinarith only [ht', hglo]
    · intro ht
      by_contra h
      have ht' : (n : ℚ) + 1 ≤ t := by
        exact_mod_cast (show (n : ℤ) + 1 ≤ t by omega)
      nlinarith only [ht, ht', hghi]
  have hfar : t < (n : ℤ) + 2 * m ↔
      (t : ℚ) + G < (n : ℚ) * g + n + 2 * ((n : ℚ) * s) := by
    constructor
    · intro ht
      have ht' : (t : ℚ) < (n : ℚ) + 2 * m := by exact_mod_cast ht
      nlinarith only [ht', hglo, hslo]
    · intro ht
      by_contra h
      have ht' : (n : ℚ) + 2 * m + 3 ≤ t := by
        exact_mod_cast (show (n : ℤ) + 2 * m + 3 ≤ t by omega)
      nlinarith only [ht, ht', hghi, hshi]
  have hcommon' : (n : ℤ) ≤ t ↔ (n : ℚ) * g + n ≤ (t : ℚ) + G := by
    rw [← not_lt, ← not_lt, hcommon]
  rw [armHigher_physical_side_mem]
  change (0 ≤ t ∧ t < (n : ℤ) ∧ t ∉ deleted.map (fun (d : ℕ) => (d : ℤ))) ∨
    ((n : ℤ) ≤ t ∧ t < (n : ℤ) + 2 * m ∧
      (t - n) % 2 = (if isRow then 0 else 1)) ↔ _
  simp only [hstart, hcommon, hfar, hcommon', htd, not_false_eq_true, and_true] <;> rfl

private theorem armHigher_type_labels_card_le (M : TranslatedArmMode)
    (n p : ℕ) (T : ArmHigherResidualType) :
    (armHigherTypeLabels M n p T).card ≤ p := by
  classical
  have hsub : armHigherTypeLabels M n p T ⊆
      (Finset.range p).image (fun ω : ℕ =>
        (p : ℤ) * T.period + ω - armModeMoveAt M n 1) := by
    intro t ht
    obtain ⟨ω, hω₀, hωp, _, _, _, he⟩ :=
      (armHigher_type_labels_mem M n p T t).mp ht
    have hω : (ω.toNat : ℤ) = ω := Int.toNat_of_nonneg hω₀
    apply Finset.mem_image.mpr
    refine ⟨ω.toNat, Finset.mem_range.mpr ?_, ?_⟩
    · exact_mod_cast (show (ω.toNat : ℤ) < (p : ℤ) by rwa [hω])
    · rw [hω]
      exact he.symm
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range p))
private def armHigherEndpointBad (M : TranslatedArmMode) (n p : ℕ)
    (deleted : List ℕ) (T : ArmHigherResidualType) : Finset ℤ :=
  ([0, (n : ℤ), (n : ℤ) + 2 * armModeSuffixAt M n,
      (n : ℤ) + 2 * armModeSuffixAt M n + 1,
      (n : ℤ) + 2 * armModeSuffixAt M n + 2,
      (p : ℤ) * T.period + ⌊(n : ℚ) * T.cell.lo⌋ - armModeMoveAt M n 1] ++
    deleted.map (fun (d : ℕ) => (d : ℤ))).toFinset

private theorem armHigher_endpoint_bad_card (M : TranslatedArmMode) (n p : ℕ)
    (deleted : List ℕ) (T : ArmHigherResidualType) :
    (armHigherEndpointBad M n p deleted T).card ≤ deleted.length + 6 := by
  unfold armHigherEndpointBad
  apply (List.toFinset_card_le _).trans
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

private theorem armHigher_type_physical_regular (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hM : M.Covers D.shifts) (n p u : ℕ)
    (hn : 0 < n) (hp : 0 < p) (hpodd : p % 2 = 1)
    (deleted : List ℕ) (isRow : Bool) (T : ArmHigherResidualType)
    (I : ArmHigherResidueCell)
    (hI : I ∈ armHigherResidueCells D M u ((p : ℚ) / n))
    (hsublo : I.lo ≤ T.cell.lo) (hsubhi : T.cell.hi ≤ I.hi)
    (t : ℤ) (ht : t ∈ armHigherTypeLabels M n p T)
    (hbad : t ∉ armHigherEndpointBad M n p deleted T) :
    t ∈ armHigherPhysicalSide M n deleted isRow ↔
      let g := armModeRankMove M 1
      let s := armModeRankSuffix M
      let w := (T.period : ℚ) * ((p : ℚ) / n) + armHigherCellMid T.cell
      (g ≤ w ∧ w < g + 1) ∨
        (g + 1 ≤ w ∧ w < g + 1 + 2 * s ∧
          armHigherRowParity T.period T.parity = isRow) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos (by exact_mod_cast hp) hnq
  obtain ⟨ω, hω₀, hωp, hωlo, hωhi, hpar, he⟩ :=
    (armHigher_type_labels_mem M n p T t).mp ht
  have htd : t ∉ deleted.map (fun (d : ℕ) => (d : ℤ)) := by
    intro hd
    apply hbad
    exact List.mem_toFinset.mpr (List.mem_append_right _ hd)
  have hnot {z : ℤ}
      (hz : z ∈ [0, (n : ℤ), (n : ℤ) + 2 * armModeSuffixAt M n,
        (n : ℤ) + 2 * armModeSuffixAt M n + 1,
        (n : ℤ) + 2 * armModeSuffixAt M n + 2,
        (p : ℤ) * T.period + ⌊(n : ℚ) * T.cell.lo⌋ - armModeMoveAt M n 1]) : t ≠ z := by
    intro hez
    apply hbad
    rw [hez]
    exact List.mem_toFinset.mpr (List.mem_append_left _ hz)
  have ht₀ : t ≠ 0 := hnot (by simp)
  have htn : t ≠ (n : ℤ) := hnot (by simp)
  have hte : t ≠ (n : ℤ) + 2 * armModeSuffixAt M n := hnot (by simp)
  have hte₁ : t ≠ (n : ℤ) + 2 * armModeSuffixAt M n + 1 := hnot (by simp)
  have hte₂ : t ≠ (n : ℤ) + 2 * armModeSuffixAt M n + 2 := hnot (by simp)
  have hωstrict : (n : ℚ) * T.cell.lo < ω := by
    refine lt_of_le_of_ne hωlo ?_
    intro heq
    have hf : ⌊(n : ℚ) * T.cell.lo⌋ = ω := by rw [heq, Int.floor_intCast]
    have hlower := hnot (z := (p : ℤ) * T.period +
      ⌊(n : ℚ) * T.cell.lo⌋ - armModeMoveAt M n 1) (by simp)
    exact hlower (by rw [hf]; exact he)
  have hrlo : T.cell.lo < (ω : ℚ) / n := (lt_div_iff₀ hnq).mpr (by
    simpa only [mul_comm] using hωstrict)
  have hrhi : (ω : ℚ) / n < T.cell.hi := (div_lt_iff₀ hnq).mpr (by
    simpa only [mul_comm] using hωhi)
  let x : ℚ := (p : ℚ) / n
  let w : ℚ := (T.period : ℚ) * x + (ω : ℚ) / n
  let mid : ℚ := (T.period : ℚ) * x + armHigherCellMid T.cell
  let g := armModeRankMove M 1
  let s := armModeRankSuffix M
  let G := armModeMoveAt M n 1
  have hw : (t : ℚ) + G = (n : ℚ) * w := by
    have heQ : (t : ℚ) = (p : ℚ) * T.period + ω - G := by exact_mod_cast he
    rw [heQ]
    dsimp [w, x]
    field_simp
    <;> ring
  have e₀ : w < g ↔ mid < g :=
    armHigher_cell_threshold_const D M u hx I hI hsublo hsubhi (by simp [g]) hrlo hrhi
  have e₁ : w < g + 1 ↔ mid < g + 1 :=
    armHigher_cell_threshold_const D M u hx I hI hsublo hsubhi (by simp [g]) hrlo hrhi
  have e₂ : w < g + 1 + 2 * s ↔ mid < g + 1 + 2 * s :=
    armHigher_cell_threshold_const D M u hx I hI hsublo hsubhi (by simp [g, s]) hrlo hrhi
  have e₀' : g ≤ w ↔ g ≤ mid := by rw [← not_lt, ← not_lt, e₀]
  have e₁' : g + 1 ≤ w ↔ g + 1 ≤ mid := by rw [← not_lt, ← not_lt, e₁]
  have ec₀ : (n : ℚ) * g ≤ (t : ℚ) + G ↔ g ≤ w := by
    rw [hw]
    exact mul_le_mul_iff_right₀ hnq
  have ec₁ : (t : ℚ) + G < (n : ℚ) * g + n ↔ w < g + 1 := by
    rw [hw, show (n : ℚ) * g + n = (n : ℚ) * (g + 1) by ring]
    exact mul_lt_mul_iff_right₀ hnq
  have ec₁' : (n : ℚ) * g + n ≤ (t : ℚ) + G ↔ g + 1 ≤ w := by
    rw [← not_lt, ← not_lt, ec₁]
  have ec₂ : (t : ℚ) + G < (n : ℚ) * g + n + 2 * ((n : ℚ) * s) ↔
      w < g + 1 + 2 * s := by
    rw [hw, show (n : ℚ) * g + n + 2 * ((n : ℚ) * s) =
      (n : ℚ) * (g + 1 + 2 * s) by ring]
    exact mul_lt_mul_iff_right₀ hnq
  have hpm : (p : ℤ) % 2 = 1 := by exact_mod_cast hpodd
  have hprod : ((p : ℤ) * T.period) % 2 = (T.period : ℤ) % 2 := by
    rw [Int.mul_emod, hpm]
    simp
  have hβ : (if T.parity then (1 : ℤ) else 0) = 0 ∨
      (if T.parity then (1 : ℤ) else 0) = 1 := by cases T.parity <;> simp
  have hparT : (t - n) % 2 = ((T.period : ℤ) + (if T.parity then 1 else 0)) % 2 := by
    omega
  have hpSide : ((t - n) % 2 = (if isRow then 0 else 1)) ↔
      armHigherRowParity T.period T.parity = isRow := by
    rw [hparT]
    cases isRow <;> cases T.parity <;> simp [armHigherRowParity] <;> omega
  have hr := armHigher_physical_side_rounded D M hM n deleted isRow t
    htd ht₀ htn hte hte₁ hte₂
  dsimp only at hr ⊢
  change (t ∈ armHigherPhysicalSide M n deleted isRow ↔
    (g ≤ mid ∧ mid < g + 1) ∨
      (g + 1 ≤ mid ∧ mid < g + 1 + 2 * s ∧
        armHigherRowParity T.period T.parity = isRow))
  change (t ∈ armHigherPhysicalSide M n deleted isRow ↔
    ((n : ℚ) * g ≤ (t : ℚ) + G ∧ (t : ℚ) + G < (n : ℚ) * g + n) ∨
      ((n : ℚ) * g + n ≤ (t : ℚ) + G ∧
        (t : ℚ) + G < (n : ℚ) * g + n + 2 * ((n : ℚ) * s) ∧
        (t - n) % 2 = (if isRow then 0 else 1))) at hr
  simpa only [ec₀, ec₁, ec₁', ec₂, e₀', e₁, e₁', e₂, hpSide] using hr
private theorem armHigher_physical_mass_bounds (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n p u : ℕ) (hn : 0 < n) (hp : 0 < p)
    (isRow : Bool) (T : ArmHigherResidualType)
    (I : ArmHigherResidueCell)
    (hI : I ∈ armHigherResidueCells D M u ((p : ℚ) / n))
    (hsublo : I.lo ≤ T.cell.lo) (hlu : T.cell.lo ≤ T.cell.hi) (hsubhi : T.cell.hi ≤ I.hi) :
    0 ≤ armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T ∧
      (n : ℚ) * armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T ≤ (p : ℚ) / 2 := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos (by exact_mod_cast hp) hnq
  obtain ⟨hloI, _, hhiI⟩ := armHigherResidueCells_bounds D M u hx hI
  have hlo := hloI.trans hsublo
  have hhi := hsubhi.trans hhiI
  have hprod : (n : ℚ) * T.cell.hi ≤ (p : ℚ) := by
    calc
      _ ≤ (n : ℚ) * ((p : ℚ) / n) := mul_le_mul_of_nonneg_left hhi hnq.le
      _ = p := by field_simp
  have hlop := mul_nonneg hnq.le hlo
  unfold armHigherPhysicalTypeMass
  dsimp only
  split_ifs
  · unfold armHigherTypeMass
    constructor <;> nlinarith only [hprod, hlop, hlu, hnq]
  · simp only [mul_zero, le_refl, true_and]
    positivity

/-- A native physical type has its explicit midpoint occupancy times half
its residue-cell width, uniformly in prime, period, parity and deletions. -/
theorem armHigher_physical_subcell_count (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) :
    ∀ (n p u : ℕ) (deleted : List ℕ),
      0 < n → p.Prime → deleted.length ≤ D.depth →
      (∀ t ∈ deleted, t < n) → ∀ (isRow : Bool) (T : ArmHigherResidualType)
      (I : ArmHigherResidueCell),
      I ∈ armHigherResidueCells D M u ((p : ℚ) / n) →
      I.lo ≤ T.cell.lo → T.cell.lo ≤ T.cell.hi → T.cell.hi ≤ I.hi →
      |(armHigherPhysicalTypeCount M n deleted p isRow T : ℝ) -
        (n : ℝ) * (armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T : ℝ)| ≤ (armHigherPhysicalCountError D M : ℝ) := by
  classical
  intro n p u deleted hn hp hdel _ isRow T I hI hsublo hlu hsubhi
  simp only [armHigherPhysicalCountError, Nat.cast_add, Nat.cast_ofNat]
  have hmode := hD.2.2.2.2.2 M hM
  have hcount : armHigherPhysicalTypeCount M n deleted p isRow T ≤ p :=
    (Finset.card_le_card Finset.inter_subset_left).trans
      (armHigher_type_labels_card_le M n p T)
  by_cases hp₂ : p = 2
  · obtain ⟨hm₀, hm₁⟩ := armHigher_physical_mass_bounds D M n p u hn hp.pos isRow T I hI hsublo hlu hsubhi
    have hcR : (armHigherPhysicalTypeCount M n deleted p isRow T : ℝ) ≤ 2 := by
      have hh : armHigherPhysicalTypeCount M n deleted p isRow T ≤ 2 := hcount.trans_eq hp₂
      exact_mod_cast hh
    have hmR₀ : (0 : ℝ) ≤ (n : ℝ) *
        (armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (by exact_mod_cast hm₀)
    have hmR₁ : (n : ℝ) *
        (armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T : ℝ) ≤ 1 := by
      have hh : (n : ℚ) * armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T ≤ 1 := by
        simpa [hp₂] using hm₁
      exact_mod_cast hh
    have hc₀ := Nat.cast_nonneg (α := ℝ) (armHigherPhysicalTypeCount M n deleted p isRow T)
    apply abs_le.mpr
    constructor <;> linarith only [hcR, hc₀, hmR₀, hmR₁, Nat.cast_nonneg (α := ℝ) D.depth]
  · have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp₂
    let P : Prop :=
      let g := armModeRankMove M 1
      let s := armModeRankSuffix M
      let w := (T.period : ℚ) * ((p : ℚ) / n) + armHigherCellMid T.cell
      (g ≤ w ∧ w < g + 1) ∨
        (g + 1 ≤ w ∧ w < g + 1 + 2 * s ∧
          armHigherRowParity T.period T.parity = isRow)
    have hregular := armHigher_type_physical_regular D M hmode n p u hn hp.pos hpodd
      deleted isRow T I hI hsublo hsubhi
    have hoff := armHigher_count_constant_off_bad (armHigherTypeLabels M n p T)
      (armHigherPhysicalSide M n deleted isRow) (armHigherEndpointBad M n p deleted T) P hregular
    have hbNat : (armHigherEndpointBad M n p deleted T).card ≤ D.depth + 6 :=
      (armHigher_endpoint_bad_card M n p deleted T).trans (Nat.add_le_add_right hdel 6)
    have hbR : ((armHigherEndpointBad M n p deleted T).card : ℝ) ≤ (D.depth : ℝ) + 6 := by
      exact_mod_cast hbNat
    have hraw := armHigher_type_labels_subcell_count D M n p u hn hp.pos T I hI hsublo hlu hsubhi
    by_cases hP : P
    · have hm : armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T = armHigherTypeMass T := by
        simp only [armHigherPhysicalTypeMass]
        exact if_pos hP
      rw [if_pos hP] at hoff
      rw [hm]
      change |(((armHigherTypeLabels M n p T) ∩
        armHigherPhysicalSide M n deleted isRow).card : ℝ) -
        (n : ℝ) * (armHigherTypeMass T : ℝ)| ≤ _
      calc
        _ ≤ |(((armHigherTypeLabels M n p T) ∩
              armHigherPhysicalSide M n deleted isRow).card : ℝ) -
              (armHigherTypeLabels M n p T).card| +
            |((armHigherTypeLabels M n p T).card : ℝ) -
              (n : ℝ) * (armHigherTypeMass T : ℝ)| := abs_sub_le _ _ _
        _ ≤ (D.depth : ℝ) + 6 + 1 := add_le_add (hoff.trans hbR) hraw
        _ ≤ (D.depth : ℝ) + 12 := by linarith
    · have hm : armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T = 0 := by
        simp only [armHigherPhysicalTypeMass]
        exact if_neg hP
      rw [if_neg hP] at hoff
      rw [hm, Rat.cast_zero, mul_zero]
      exact (hoff.trans hbR).trans (by linarith)
/-- The full-cell physical estimate, obtained from the same subcell count. -/
theorem armHigher_physical_type_count (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) :
    ∀ (n p u : ℕ) (deleted : List ℕ),
      0 < n → p.Prime → deleted.length ≤ D.depth →
      (∀ t ∈ deleted, t < n) → ∀ (isRow : Bool) (T : ArmHigherResidualType),
      T.cell ∈ armHigherResidueCells D M u ((p : ℚ) / n) →
      |(armHigherPhysicalTypeCount M n deleted p isRow T : ℝ) -
        (n : ℝ) * (armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T : ℝ)| ≤
        (armHigherPhysicalCountError D M : ℝ) := by
  intro n p u deleted hn hp hdel hvalid isRow T hI
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  have hlt := (armHigherResidueCells_bounds D M u hx hI).2.1
  exact armHigher_physical_subcell_count D hD M hM n p u deleted hn hp hdel hvalid
    isRow T T.cell hI le_rfl hlt.le le_rfl
private theorem armHigher_pivot_type_occupancy (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (isRow : Bool) (T : ArmHigherResidualType)
    (ht : T ∈ (if isRow then (armHigherPivotTypes D M u x Q).1
      else (armHigherPivotTypes D M u x Q).2)) :
    T.cell ∈ armHigherResidueCells D M u x ∧
      (if T.border then armHigherPhysicalTypeMass M (!isRow) x T = 0
       else armHigherPhysicalTypeMass M isRow x T = armHigherTypeMass T) := by
  let g := armModeRankMove M 1
  let stop := g + 1 + 2 * armModeRankSuffix M
  let number := max (⌊stop / x⌋₊ + 1) (Q.principalPeriods + Q.alternatingPeriods)
  have ht' : T ∈ (armHigherResidueCells D M u x).flatMap (fun I =>
      [false, true].flatMap fun b =>
        let (pr, pc) := armHigherPivotPeriods Q b
        let own := if isRow then pr else pc
        let opposite := if isRow then pc else pr
        (List.range number).flatMap fun (j : ℕ) =>
          let w := (j : ℚ) * x + armHigherCellMid I
          let common := decide (g ≤ w ∧ w < g + 1)
          let suffix := decide (g + 1 ≤ w ∧ w < stop)
          let parity := armHigherRowParity j b
          let here := common || (suffix && parity == isRow)
          let there := common || (suffix && parity != isRow)
          (if here && !(own.contains j) then [⟨I, b, j, false⟩] else []) ++
            (if opposite.contains j && !there then [⟨I, b, j, true⟩] else [])) := by
    cases isRow <;> simpa only [armHigherPivotTypes, Bool.false_eq_true,
      if_false, if_true] using ht
  obtain ⟨I, hI, htI⟩ := List.mem_flatMap.mp ht'
  obtain ⟨b, _, htb⟩ := List.mem_flatMap.mp htI
  obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp htb
  let pr := (armHigherPivotPeriods Q b).1
  let pc := (armHigherPivotPeriods Q b).2
  let own := if isRow then pr else pc
  let opposite := if isRow then pc else pr
  let w := (j : ℚ) * x + armHigherCellMid I
  let common := decide (g ≤ w ∧ w < g + 1)
  let suffix := decide (g + 1 ≤ w ∧ w < stop)
  let parity := armHigherRowParity j b
  let here := common || (suffix && parity == isRow)
  let there := common || (suffix && parity != isRow)
  change T ∈ (if here && !(own.contains j) then [⟨I, b, j, false⟩] else []) ++
      (if opposite.contains j && !there then [⟨I, b, j, true⟩] else []) at htj
  rcases List.mem_append.mp htj with htj | htj
  · by_cases hc : (here && !(own.contains j)) = true
    · rw [if_pos hc] at htj
      have he : T = ⟨I, b, j, false⟩ := List.mem_singleton.mp htj
      subst T
      refine ⟨hI, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      have hhere : here = true := (Bool.and_eq_true_iff.mp hc).1
      have hP : (g ≤ w ∧ w < g + 1) ∨
          (g + 1 ≤ w ∧ w < stop ∧ parity = isRow) := by
        simpa only [here, common, suffix, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq, and_assoc] using hhere
      unfold armHigherPhysicalTypeMass
      dsimp only
      exact if_pos hP
    · simp only [hc, Bool.false_eq_true, if_false, List.not_mem_nil] at htj
  · by_cases hc : (opposite.contains j && !there) = true
    · rw [if_pos hc] at htj
      have he : T = ⟨I, b, j, true⟩ := List.mem_singleton.mp htj
      subst T
      refine ⟨hI, ?_⟩
      simp only [if_true]
      have hthere : there = false := by
        have hh := (Bool.and_eq_true_iff.mp hc).2
        cases htval : there <;> simp_all
      have hP : ¬ ((g ≤ w ∧ w < g + 1) ∨
          (g + 1 ≤ w ∧ w < stop ∧ parity = !isRow)) := by
        have hbeq : (parity != isRow) = (parity == !isRow) := by
          cases parity <;> cases isRow <;> rfl
        change (common || (suffix && parity != isRow)) = false at hthere
        rw [hbeq] at hthere
        simpa only [common, suffix, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne, not_or, not_and_or,
          and_assoc, or_assoc] using hthere
      unfold armHigherPhysicalTypeMass
      dsimp only
      exact if_neg hP
    · simp only [hc, Bool.false_eq_true, if_false, List.not_mem_nil] at htj

/-- Every enumerated residual role has its A2 type mass, including the
opposite missing-pivot labels represented by border types. -/
theorem armHigher_residual_type_count (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) :
    ∀ (n p u : ℕ) (deleted : List ℕ),
      0 < n → p.Prime → deleted.length ≤ D.depth →
      (∀ t ∈ deleted, t < n) → ∀ (Q : ArmHigherPivotShape)
      (isRow : Bool) (T : ArmHigherResidualType),
      T ∈ (if isRow then (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1
           else (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2) →
      |(armHigherResidualTypeCount M n deleted p isRow T : ℝ) -
        (n : ℝ) * (armHigherTypeMass T : ℝ)| ≤ (armHigherResidualCountError D M : ℝ) := by
  classical
  let C : ℝ := armHigherPhysicalCountError D M
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hphysical := armHigher_physical_type_count D hD M hM
  intro n p u deleted hn hp hdel hvalid Q isRow T ht
  have herrEq : (armHigherResidualCountError D M : ℝ) = C + 1 := by
    simp only [C, armHigherPhysicalCountError, armHigherResidualCountError, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [herrEq]
  obtain ⟨hI, hocc⟩ := armHigher_pivot_type_occupancy D M u ((p : ℚ) / n) Q isRow T ht
  cases hb : T.border
  · have hmass : armHigherPhysicalTypeMass M isRow ((p : ℚ) / n) T = armHigherTypeMass T := by
      simpa only [hb, Bool.false_eq_true, if_false] using hocc
    have hh := hphysical n p u deleted hn hp hdel hvalid isRow T hI
    rw [hmass] at hh
    simpa only [armHigherResidualTypeCount, hb, Bool.false_eq_true, if_false] using
      hh.trans (show C ≤ C + 1 by linarith)
  · have hmass : armHigherPhysicalTypeMass M (!isRow) ((p : ℚ) / n) T = 0 := by
      simpa only [hb, if_true] using hocc
    have hphys := hphysical n p u deleted hn hp hdel hvalid (!isRow) T hI
    rw [hmass, Rat.cast_zero, mul_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg _)] at hphys
    have hraw := armHigher_type_labels_count D M n p u hn hp.pos T hI
    have he := Finset.card_sdiff_add_card_inter (armHigherTypeLabels M n p T)
      (armHigherPhysicalSide M n deleted (!isRow))
    have heR : (armHigherResidualTypeCount M n deleted p isRow T : ℝ) +
        (armHigherPhysicalTypeCount M n deleted p (!isRow) T : ℝ) =
        ((armHigherTypeLabels M n p T).card : ℝ) := by
      simpa only [armHigherResidualTypeCount, hb, if_true, armHigherPhysicalTypeCount,
        Nat.cast_add] using congrArg (fun z : ℕ => (z : ℝ)) he
    have hc₀ := Nat.cast_nonneg (α := ℝ)
      (armHigherPhysicalTypeCount M n deleted p (!isRow) T)
    apply abs_le.mpr
    obtain ⟨hrawlo, hrawhi⟩ := abs_le.mp hraw
    constructor <;> linarith only [hphys, heR, hc₀, hrawlo, hrawhi]

/-- Sum the residual count against arbitrary bounded signed integer
weights. No optimality, minimizer, disjointness or attainment is assumed. -/
theorem armHigher_residual_type_weighted_count
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) :
    ∀ (n p u : ℕ) (deleted : List ℕ),
      0 < n → p.Prime → deleted.length ≤ D.depth →
      (∀ t ∈ deleted, t < n) → ∀ (Q : ArmHigherPivotShape)
      (isRow : Bool) (ts : List ArmHigherResidualType) (weight : ArmHigherResidualType → ℤ)
      (W : ℕ),
      (∀ T ∈ ts, T ∈ (if isRow then (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1
                     else (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2)) →
      (∀ T ∈ ts, |weight T| ≤ (W : ℤ)) →
      |(ts.map (fun T => (armHigherResidualTypeCount M n deleted p isRow T : ℝ) *
          (weight T : ℝ))).sum -
        (n : ℝ) * (ts.map (fun T => (armHigherTypeMass T : ℝ) * (weight T : ℝ))).sum| ≤
        (armHigherResidualCountError D M : ℝ) * (ts.length : ℝ) * (W : ℝ) := by
  let C : ℝ := armHigherResidualCountError D M
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hsingle := armHigher_residual_type_count D hD M hM
  intro n p u deleted hn hp hdel hvalid Q isRow ts weight W htypes hweights
  have hh := armHigher_weighted_list_error ts
    (fun T => (armHigherResidualTypeCount M n deleted p isRow T : ℝ))
    (fun T => (n : ℝ) * (armHigherTypeMass T : ℝ)) weight C W hC
    (fun T hT => hsingle n p u deleted hn hp hdel hvalid Q isRow T (htypes T hT)) hweights
  have heq : (ts.map (fun T => ((n : ℝ) * (armHigherTypeMass T : ℝ)) *
        (weight T : ℝ))).sum =
      (n : ℝ) * (ts.map (fun T => (armHigherTypeMass T : ℝ) * (weight T : ℝ))).sum := by
    calc
      _ = (ts.map (fun T => (n : ℝ) *
          ((armHigherTypeMass T : ℝ) * (weight T : ℝ)))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro T _
        exact mul_assoc _ _ _
      _ = _ := List.sum_map_mul_left ts
        (fun T => (armHigherTypeMass T : ℝ) * (weight T : ℝ)) (n : ℝ)
  rwa [heq] at hh

#print axioms armHigher_type_labels_count
#print axioms armHigher_physical_type_count
#print axioms armHigher_residual_type_count
#print axioms armHigher_residual_type_weighted_count
/-- The same signed-weight estimate for indexed formula lists, allowing
repeated type records and direct use of the pivot potential arrays. -/
theorem armHigher_residual_type_indexed_count
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) :
    ∀ (n p u : ℕ) (deleted : List ℕ),
      0 < n → p.Prime → deleted.length ≤ D.depth →
      (∀ t ∈ deleted, t < n) → ∀ (Q : ArmHigherPivotShape) (isRow : Bool),
      let ts := if isRow then (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1
        else (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2
      ∀ (weight : Fin ts.length → ℤ) (W : ℕ),
      (∀ i, |weight i| ≤ (W : ℤ)) →
      |(∑ i : Fin ts.length,
          (armHigherResidualTypeCount M n deleted p isRow (ts.get i) : ℝ) * (weight i : ℝ)) -
        (n : ℝ) * (∑ i : Fin ts.length,
          (armHigherTypeMass (ts.get i) : ℝ) * (weight i : ℝ))| ≤
        (armHigherResidualCountError D M : ℝ) * (ts.length : ℝ) * (W : ℝ) := by
  classical
  let C : ℝ := armHigherResidualCountError D M
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hsingle := armHigher_residual_type_count D hD M hM
  intro n p u deleted hn hp hdel hvalid Q isRow ts weight W hweights
  have hlocal (i : Fin ts.length) :
      |(armHigherResidualTypeCount M n deleted p isRow (ts.get i) : ℝ) * (weight i : ℝ) -
        (n : ℝ) * ((armHigherTypeMass (ts.get i) : ℝ) * (weight i : ℝ))| ≤ C * W := by
    have hi := hsingle n p u deleted hn hp hdel hvalid Q isRow (ts.get i) (List.get_mem ts i)
    have hw : |(weight i : ℝ)| ≤ (W : ℝ) := by exact_mod_cast hweights i
    calc
      _ = |((armHigherResidualTypeCount M n deleted p isRow (ts.get i) : ℝ) -
          (n : ℝ) * (armHigherTypeMass (ts.get i) : ℝ)) * (weight i : ℝ)| := by
        congr 1
        ring
      _ ≤ C * W := by rw [abs_mul]; exact mul_le_mul hi hw (abs_nonneg _) hC
  calc
    _ = |∑ i : Fin ts.length,
        ((armHigherResidualTypeCount M n deleted p isRow (ts.get i) : ℝ) * (weight i : ℝ) -
          (n : ℝ) * ((armHigherTypeMass (ts.get i) : ℝ) * (weight i : ℝ)))| := by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ i : Fin ts.length,
        |(armHigherResidualTypeCount M n deleted p isRow (ts.get i) : ℝ) * (weight i : ℝ) -
          (n : ℝ) * ((armHigherTypeMass (ts.get i) : ℝ) * (weight i : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin ts.length, C * (W : ℝ) := Finset.sum_le_sum fun i _ => hlocal i
    _ = C * (ts.length : ℝ) * (W : ℝ) := by simp; ring

#print axioms armHigher_residual_type_indexed_count
end CatalanCore.Uniform.Content.Generic.UR














