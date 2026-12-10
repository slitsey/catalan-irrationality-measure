module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherUnitAssignment
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxyMass
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxyMass
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- Presence of a row of parity `b` at period `j` in a cell of midpoint `m`:
the common region `[g,g+1)` always, the suffix `[g+1,g+1+2s)` at the right parity. -/
def unitPres (g s x m : ℚ) (b : Bool) (j : ℕ) : Bool :=
  decide (g ≤ (j : ℚ) * x + m ∧ (j : ℚ) * x + m < g + 1) ||
    (decide (g + 1 ≤ (j : ℚ) * x + m ∧ (j : ℚ) * x + m < g + 1 + 2 * s) &&
      (armHigherRowParity j b == true))

def unitList (g s x m : ℚ) (N : ℕ) (b : Bool) : List ℕ :=
  (List.range N).filter (unitPres g s x m b)

def unitCell (g s x m : ℚ) (N : ℕ) : LownerArmClosedUnitCell :=
  ⟨LownerArmClosedLine.zero, unitList g s x m N false, unitList g s x m N true⟩

theorem unitFlatMap_if {α β : Type} (xs : List α) (p : α → Bool) (f : α → β) :
    (xs.flatMap (fun a => if p a then [f a] else [])) = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases ha : p a <;> simp [ha, ih]

/-- With empty period blocks, the native type enumerator is the physical occupancy filter. -/
theorem unitEmptyTypes_eq (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool)
    (hP : Q.principalPeriods = 0) (hA : Q.alternatingPeriods = 0) :
    (if side then (armHigherPivotTypes D M u x Q).1 else (armHigherPivotTypes D M u x Q).2) =
      (armHigherResidueCells D M u x).flatMap (fun I =>
        [false, true].flatMap (fun b =>
          ((List.range (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)).filter
            (fun j : ℕ =>
              let y := (j : ℚ) * x + armHigherCellMid I
              decide (armModeRankMove M 1 ≤ y ∧ y < armModeRankMove M 1 + 1) ||
                (decide (armModeRankMove M 1 + 1 ≤ y ∧
                  y < armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) &&
                    (armHigherRowParity j b == side)))).map
              (fun j : ℕ => (⟨I, b, j, false⟩ : ArmHigherResidualType)))) := by
  simp only [← unitFlatMap_if]
  cases side <;>
    simp [armHigherPivotTypes, armHigherPivotPeriods, hP, hA]

private theorem unitRows_filter (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell)
    (hI : I ∈ armHigherResidueCells D M u x) (β : Bool) :
    (((armHigherPivotTypes D M u x armHigherEmptyPivot).1.filter
        (fun T => T.cell == I && T.parity == β)).map (·.period)) =
      unitList (armModeRankMove M 1) (armModeRankSuffix M) x (armHigherCellMid I)
        (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1) β := by
  have h := unitEmptyTypes_eq D M u x armHigherEmptyPivot true rfl rfl
  simp only [if_true] at h
  rw [h, List.filter_flatMap]
  let N := ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1
  have hJ : ∀ J : ArmHigherResidueCell,
      (([false, true].flatMap (fun b =>
        ((List.range N).filter (fun j : ℕ =>
          let y := (j : ℚ) * x + armHigherCellMid J
          decide (armModeRankMove M 1 ≤ y ∧ y < armModeRankMove M 1 + 1) ||
            (decide (armModeRankMove M 1 + 1 ≤ y ∧
              y < armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) &&
                (armHigherRowParity j b == true)))).map
          (fun j : ℕ => (⟨J, b, j, false⟩ : ArmHigherResidualType)))).filter
        (fun T => T.cell == I && T.parity == β)) =
      if J = I then
        ((List.range N).filter (unitPres (armModeRankMove M 1) (armModeRankSuffix M) x
          (armHigherCellMid I) β)).map
          (fun j : ℕ => (⟨I, β, j, false⟩ : ArmHigherResidualType))
      else [] := by
    intro J
    by_cases hJI : J = I
    · subst hJI
      rw [if_pos rfl]
      cases β <;>
        simp [List.filter_append, List.filter_map, Function.comp_def] <;>
        exact congrArg (List.map _) (List.filter_congr fun j _ => by simp [unitPres])
    · rw [if_neg hJI]
      cases β <;> simp [List.filter_append, List.filter_map, Function.comp_def, hJI]
  refine (congrArg (List.map (·.period)) ((List.flatMap_congr (fun J _ => hJ J)).trans
    (proxyMass_flat_select _ _ I (armHigherResidueCells_nodup D M u x)))).trans ?_
  rw [if_pos hI]
  simp only [List.map_map, Function.comp_def, unitList, List.map_id']
  rfl


/-! ### Pure per-cell facts -/

theorem unitRowParity_true (j : ℕ) :
    armHigherRowParity j true = !armHigherRowParity j false := by
  cases hp : armHigherRowParity j false <;> simp [armHigherRowParity] at hp ⊢ <;> omega

theorem unitLength_filter_or {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, ¬(p a = true ∧ q a = true)) :
    (l.filter (fun a => p a || q a)).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hp : p a <;> cases hq : q a
    · simpa [List.filter_cons, hp, hq] using ih'
    · simp only [List.filter_cons, hp, hq, Bool.false_or, Bool.false_eq_true, ite_false,
        ite_true, List.length_cons]
      omega
    · simp only [List.filter_cons, hp, hq, Bool.or_false, Bool.false_eq_true, ite_false,
        ite_true, List.length_cons]
      omega
    · exact absurd ⟨hp, hq⟩ ha

theorem unitLength_filter_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun a => if p a = true then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [List.filter_cons, hp, ih] <;> omega

/-- Common-region and suffix membership, as Boolean predicates on the period index. -/
def unitPC (g x m : ℚ) (j : ℕ) : Bool :=
  decide (g ≤ (j : ℚ) * x + m ∧ (j : ℚ) * x + m < g + 1)

def unitPS (g s x m : ℚ) (j : ℕ) : Bool :=
  decide (g + 1 ≤ (j : ℚ) * x + m ∧ (j : ℚ) * x + m < g + 1 + 2 * s)

def unitPSb (g s x m : ℚ) (b : Bool) (j : ℕ) : Bool :=
  unitPS g s x m j && (armHigherRowParity j b == true)

theorem unitList_eq_or (g s x m : ℚ) (N : ℕ) (b : Bool) :
    unitList g s x m N b =
      (List.range N).filter (fun j => unitPC g x m j || unitPSb g s x m b j) := rfl

theorem unitPC_PS_disj (g s x m : ℚ) (j : ℕ) :
    ¬(unitPC g x m j = true ∧ unitPS g s x m j = true) := by
  simp only [unitPC, unitPS, decide_eq_true_eq]
  intro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  linarith

theorem unitPC_PSb_disj (g s x m : ℚ) (b : Bool) (j : ℕ) :
    ¬(unitPC g x m j = true ∧ unitPSb g s x m b j = true) := by
  intro ⟨h1, h2⟩
  simp only [unitPSb, Bool.and_eq_true] at h2
  exact unitPC_PS_disj g s x m j ⟨h1, h2.1⟩

/-- At most one period meets the suffix when `2s < x`. -/
theorem unitPS_unique {g s x m : ℚ} (hx : 0 < x) (h2s : 2 * s < x) {i j : ℕ}
    (hi : unitPS g s x m i = true) (hj : unitPS g s x m j = true) : i = j := by
  simp only [unitPS, decide_eq_true_eq] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 : (i : ℚ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [hi.1, hi.2, hj.1, hj.2]
  · have h1 : (j : ℚ) + 1 ≤ i := by exact_mod_cast h
    nlinarith [hi.1, hi.2, hj.1, hj.2]

theorem unitCount_S_le_one {g s x m : ℚ} (hx : 0 < x) (h2s : 2 * s < x) (N : ℕ) :
    ((List.range N).filter (unitPS g s x m)).length ≤ 1 := by
  have hnd : ((List.range N).filter (unitPS g s x m)).Nodup :=
    (List.nodup_range).filter _
  have hall : ∀ a ∈ (List.range N).filter (unitPS g s x m),
      ∀ b ∈ (List.range N).filter (unitPS g s x m), a = b := by
    intro a ha b hb
    exact unitPS_unique hx h2s (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
  generalize ((List.range N).filter (unitPS g s x m)) = l at hnd hall ⊢
  match l, hnd, hall with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: t, hnd, hall =>
    have hab := hall a (by simp) b (by simp)
    subst hab
    simp at hnd

theorem unitInterval_iff (a b x m : ℚ) (hx : 0 < x) (j : ℕ) :
    (a ≤ (j : ℚ) * x + m ∧ (j : ℚ) * x + m < b) ↔
      ⌈(a - m) / x⌉₊ ≤ j ∧ j < ⌈(b - m) / x⌉₊ := by
  rw [proxyMass_ceil_period a m x hx j, Nat.lt_ceil, lt_div_iff₀ hx]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem unitInterval_count (a b x m : ℚ) (hx : 0 < x) (N : ℕ) (hN : ⌈(b - m) / x⌉₊ ≤ N) :
    ((List.range N).filter (fun j : ℕ =>
      decide (a ≤ (j : ℚ) * x + m ∧ (j : ℚ) * x + m < b))).length =
      ⌈(b - m) / x⌉₊ - ⌈(a - m) / x⌉₊ := by
  rw [unitLength_filter_eq_sum]
  have h : ((List.range N).map (fun j : ℕ => if decide (a ≤ (j : ℚ) * x + m ∧
      (j : ℚ) * x + m < b) = true then 1 else 0)).sum =
      ((List.range N).map (fun j : ℕ =>
        if ⌈(a - m) / x⌉₊ ≤ j ∧ j < ⌈(b - m) / x⌉₊ then 1 else 0)).sum := by
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [decide_eq_true_eq, unitInterval_iff a b x m hx j]
  rw [h, proxyMass_range_interval, min_eq_right hN]

theorem unitCeil_mono (a b x m : ℚ) (hx : 0 < x) (hab : a ≤ b) :
    ⌈(a - m) / x⌉₊ ≤ ⌈(b - m) / x⌉₊ :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hx.le)

theorem unitCount_C (g x m : ℚ) (hx : 0 < x) (N : ℕ) (hN : ⌈(g + 1 - m) / x⌉₊ ≤ N) :
    ((List.range N).filter (unitPC g x m)).length =
      ⌈(g + 1 - m) / x⌉₊ - ⌈(g - m) / x⌉₊ :=
  unitInterval_count g (g + 1) x m hx N hN

theorem unitCount_S (g s x m : ℚ) (hx : 0 < x) (N : ℕ) (hN : ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ N) :
    ((List.range N).filter (unitPS g s x m)).length =
      ⌈(g + 1 + 2 * s - m) / x⌉₊ - ⌈(g + 1 - m) / x⌉₊ :=
  unitInterval_count (g + 1) (g + 1 + 2 * s) x m hx N hN

theorem unitMem (g s x m : ℚ) (N : ℕ) (b : Bool) (j : ℕ) :
    j ∈ unitList g s x m N b ↔
      j < N ∧ (unitPC g x m j = true ∨ unitPSb g s x m b j = true) := by
  simp [unitList_eq_or, List.mem_filter, List.mem_range]

theorem unitLength_L (g s x m : ℚ) (N : ℕ) (b : Bool) :
    (unitList g s x m N b).length =
      ((List.range N).filter (unitPC g x m)).length +
        ((List.range N).filter (unitPSb g s x m b)).length := by
  rw [unitList_eq_or]
  apply unitLength_filter_or
  intro a _
  exact unitPC_PSb_disj g s x m b a

theorem unitSb_add (g s x m : ℚ) (N : ℕ) :
    ((List.range N).filter (unitPSb g s x m false)).length +
      ((List.range N).filter (unitPSb g s x m true)).length =
      ((List.range N).filter (unitPS g s x m)).length := by
  have hc : (List.range N).filter (unitPS g s x m) =
      (List.range N).filter (fun j => unitPSb g s x m false j || unitPSb g s x m true j) := by
    apply List.filter_congr
    intro j _
    simp only [unitPSb, unitRowParity_true]
    cases unitPS g s x m j <;> cases armHigherRowParity j false <;> simp
  rw [hc]
  symm
  apply unitLength_filter_or
  intro a _
  simp only [unitPSb, unitRowParity_true]
  cases unitPS g s x m a <;> cases armHigherRowParity a false <;> simp


theorem unitCountPos (g s x m : ℚ) (N : ℕ) (hN : 1 ≤ N) (b : Bool) :
    (unitList g s x m N b).countP (· != 0) + (if unitPC g x m 0 = true ∨ unitPSb g s x m b 0 = true
      then 1 else 0) = (unitList g s x m N b).length := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [unitList_eq_or, List.range_succ_eq_map, List.filter_cons]
  have hrest : ∀ a ∈ List.filter (fun j => unitPC g x m j || unitPSb g s x m b j)
      (List.map Nat.succ (List.range n)), (a != 0) = true := by
    intro a ha
    obtain ⟨_, hmem⟩ := List.mem_filter.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
    simp
  have hc := List.countP_eq_length.mpr hrest
  by_cases h : unitPC g x m 0 = true ∨ unitPSb g s x m b 0 = true
  · have h' : (unitPC g x m 0 || unitPSb g s x m b 0) = true := by simpa using h
    simp only [h', if_true, List.countP_cons, List.length_cons, if_pos h]
    simp [hc]
  · have h' : ¬ (unitPC g x m 0 || unitPSb g s x m b 0) = true := by simpa using h
    simp only [h', if_false, if_neg h]
    simp [hc]

/-- Per-cell size. -/
theorem unitCell_size (g s x m : ℚ) (N : ℕ) :
    (unitCell g s x m N).size =
      2 * ((List.range N).filter (unitPC g x m)).length +
        ((List.range N).filter (unitPS g s x m)).length := by
  unfold LownerArmClosedUnitCell.size unitCell
  simp only [unitLength_L]
  have := unitSb_add g s x m N
  omega

/-- Per-cell cover: the common count minus the one exceptional cell type. -/
theorem unitCell_cover (g s x m : ℚ) (N : ℕ) (hN : 1 ≤ N) (hx : 0 < x) (h2s : 2 * s < x) :
    (unitCell g s x m N).cover 0 =
      ((List.range N).filter (unitPC g x m)).length -
        (if ((List.range N).filter (unitPC g x m)).length = 1 ∧ unitPC g x m 0 = true ∧
            ((List.range N).filter (unitPS g s x m)).length = 0 then 1 else 0) := by
  have hL := unitCountPos g s x m N hN false
  have hR := unitCountPos g s x m N hN true
  have hlen := unitLength_L g s x m N
  have hsb := unitSb_add g s x m N
  have hS1 := unitCount_S_le_one (g := g) (s := s) (x := x) (m := m) hx h2s N
  have h0 : 0 ∈ List.range N := List.mem_range.mpr hN
  have hC0 : unitPC g x m 0 = true → 1 ≤ ((List.range N).filter (unitPC g x m)).length :=
    fun h => List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, h⟩)
  have hF0 : unitPSb g s x m false 0 = true →
      1 ≤ ((List.range N).filter (unitPSb g s x m false)).length :=
    fun h => List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, h⟩)
  have hT0 : unitPSb g s x m true 0 = true →
      1 ≤ ((List.range N).filter (unitPSb g s x m true)).length :=
    fun h => List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, h⟩)
  have d1 := unitPC_PSb_disj g s x m false 0
  have d2 := unitPC_PSb_disj g s x m true 0
  have d3 : ¬(unitPSb g s x m false 0 = true ∧ unitPSb g s x m true 0 = true) := by
    simp only [unitPSb, unitRowParity_true]
    cases unitPS g s x m 0 <;> cases armHigherRowParity 0 false <;> simp
  unfold LownerArmClosedUnitCell.cover unitCell
  simp only [hlen] at hL hR ⊢
  generalize ((List.range N).filter (unitPC g x m)).length = nC at hL hR hC0 ⊢
  generalize ((List.range N).filter (unitPS g s x m)).length = nS at hsb hS1 ⊢
  generalize ((List.range N).filter (unitPSb g s x m false)).length = sg at hL hR hsb hF0 ⊢
  generalize ((List.range N).filter (unitPSb g s x m true)).length = tu at hL hR hsb hT0 ⊢
  rcases hc : unitPC g x m 0 with _ | _ <;> rcases hf : unitPSb g s x m false 0 with _ | _ <;>
    rcases ht : unitPSb g s x m true 0 with _ | _ <;>
    simp [hc, hf, ht] at hL hR hC0 hF0 hT0 d1 d2 d3 ⊢
  all_goals first | omega | (split_ifs <;> omega)


theorem unitToNat (b : Bool) : b.toNat = if b = true then 1 else 0 := by
  cases b <;> rfl

theorem unitContains (g s x m : ℚ) (N : ℕ) (b : Bool) {t : ℕ} (ht : t < N) :
    (unitList g s x m N b).contains t = (unitPC g x m t || unitPSb g s x m b t) := by
  rw [Bool.eq_iff_iff]
  simp [List.contains_iff_mem, unitMem, ht]

theorem unitStats_present (g s x m : ℚ) (N : ℕ) {t : ℕ} (ht : t < N) :
    ((unitCell g s x m N).periodStats 0 t).present =
      (if unitPC g x m t = true then 2 else 0) + (if unitPS g s x m t = true then 1 else 0) := by
  have hd := unitPC_PS_disj g s x m t
  unfold LownerArmClosedUnitCell.periodStats unitCell
  simp only [unitContains g s x m N false ht, unitContains g s x m N true ht, unitPSb,
    unitRowParity_true]
  cases hpc : unitPC g x m t <;> cases hps : unitPS g s x m t <;>
    cases hrp : armHigherRowParity t false <;> simp [hpc, hps, hrp] at hd ⊢

theorem unitStats_central (g s x m : ℚ) (N : ℕ) {t : ℕ} (ht : t < N) :
    ((unitCell g s x m N).periodStats 0 t).central = (unitPC g x m t && (t != 0)) := by
  have hd := unitPC_PS_disj g s x m t
  unfold LownerArmClosedUnitCell.periodStats unitCell
  simp only [unitContains g s x m N false ht, unitContains g s x m N true ht, unitPSb,
    unitRowParity_true]
  cases hpc : unitPC g x m t <;> cases hps : unitPS g s x m t <;>
    cases hrp : armHigherRowParity t false <;> simp [hpc, hps, hrp] at hd ⊢

theorem unitC_zero_of_S0 (g s x m : ℚ) (N : ℕ) (hx : 0 < x)
    (h : unitPS g s x m 0 = true) : ((List.range N).filter (unitPC g x m)).length = 0 := by
  simp only [unitPS, decide_eq_true_eq, Nat.cast_zero, zero_mul, zero_add] at h
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro j _ hj
  simp only [unitPC, decide_eq_true_eq] at hj
  have : (0 : ℚ) ≤ (j : ℚ) * x := mul_nonneg (Nat.cast_nonneg j) hx.le
  linarith [h.1, hj.2]

theorem unitStats_extra_zero (g s x m : ℚ) (N : ℕ) (hN : 1 ≤ N) (hx : 0 < x)
    (h2s : 2 * s < x) :
    ((unitCell g s x m N).periodStats 0 0).unitExtra =
      if unitPC g x m 0 = true then (if ((List.range N).filter (unitPC g x m)).length = 1 then (((List.range N).filter (unitPS g s x m)).length : ℤ) else 2) else 0 := by
  have hlen := unitLength_L g s x m N
  have hsb := unitSb_add g s x m N
  have hS1 := unitCount_S_le_one (g := g) (s := s) (x := x) (m := m) hx h2s N
  have h0 : 0 ∈ List.range N := List.mem_range.mpr hN
  have hC0 : unitPC g x m 0 = true → 1 ≤ ((List.range N).filter (unitPC g x m)).length :=
    fun h => List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, h⟩)
  have hF0 : unitPSb g s x m false 0 = true →
      1 ≤ ((List.range N).filter (unitPSb g s x m false)).length :=
    fun h => List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, h⟩)
  have hT0 : unitPSb g s x m true 0 = true →
      1 ≤ ((List.range N).filter (unitPSb g s x m true)).length :=
    fun h => List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, h⟩)
  have hSC := unitC_zero_of_S0 g s x m N hx
  have hSF : unitPSb g s x m false 0 = true → ((List.range N).filter (unitPC g x m)).length = 0 := fun h => by
    simp only [unitPSb, Bool.and_eq_true] at h
    exact hSC h.1
  have hST : unitPSb g s x m true 0 = true → ((List.range N).filter (unitPC g x m)).length = 0 := fun h => by
    simp only [unitPSb, Bool.and_eq_true] at h
    exact hSC h.1
  have d1 := unitPC_PSb_disj g s x m false 0
  have d2 := unitPC_PSb_disj g s x m true 0
  have d3 : ¬(unitPSb g s x m false 0 = true ∧ unitPSb g s x m true 0 = true) := by
    simp only [unitPSb, unitRowParity_true]
    cases unitPS g s x m 0 <;> cases armHigherRowParity 0 false <;> simp
  have hN' : 0 < N := hN
  unfold LownerArmClosedPeriodStats.unitExtra LownerArmClosedUnitCell.periodStats unitCell
  simp only [unitContains g s x m N false hN', unitContains g s x m N true hN', hlen]
  generalize ((List.range N).filter (unitPC g x m)).length = nC at hC0 hSF hST ⊢
  generalize ((List.range N).filter (unitPS g s x m)).length = nS at hsb hS1 ⊢
  generalize ((List.range N).filter (unitPSb g s x m false)).length = sg at hsb hF0 ⊢
  generalize ((List.range N).filter (unitPSb g s x m true)).length = tu at hsb hT0 ⊢
  rcases hc : unitPC g x m 0 with _ | _ <;> rcases hf : unitPSb g s x m false 0 with _ | _ <;>
    rcases ht : unitPSb g s x m true 0 with _ | _ <;>
    simp [hc, hf, ht, unitToNat] at hC0 hF0 hT0 hSF hST d1 d2 d3 ⊢
  all_goals first | omega | (split_ifs <;> omega)

theorem unitStats_extra_pos (g s x m : ℚ) (N : ℕ) (hx : 0 < x) (h2s : 2 * s < x)
    {t : ℕ} (ht : t < N) (ht0 : t ≠ 0) :
    ((unitCell g s x m N).periodStats 0 t).unitExtra =
      if unitPC g x m t = true then 1 else if unitPS g s x m t = true then
        (if 0 < ((List.range N).filter (unitPC g x m)).length then 1 else 0) else 0 := by
  have hlen := unitLength_L g s x m N
  have hsb := unitSb_add g s x m N
  have hS1 := unitCount_S_le_one (g := g) (s := s) (x := x) (m := m) hx h2s N
  have h0 : t ∈ List.range N := List.mem_range.mpr ht
  have hF0 : unitPSb g s x m false t = true →
      1 ≤ ((List.range N).filter (unitPSb g s x m false)).length :=
    fun h => List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, h⟩)
  have hT0 : unitPSb g s x m true t = true →
      1 ≤ ((List.range N).filter (unitPSb g s x m true)).length :=
    fun h => List.length_pos_of_mem (List.mem_filter.mpr ⟨h0, h⟩)
  have d1 := unitPC_PSb_disj g s x m false t
  have d2 := unitPC_PSb_disj g s x m true t
  have d3 : ¬(unitPSb g s x m false t = true ∧ unitPSb g s x m true t = true) := by
    simp only [unitPSb, unitRowParity_true]
    cases unitPS g s x m t <;> cases armHigherRowParity t false <;> simp
  have hPS : unitPS g s x m t = true →
      unitPSb g s x m false t = true ∨ unitPSb g s x m true t = true := by
    intro h
    simp only [unitPSb, unitRowParity_true]
    cases armHigherRowParity t false <;> simp [h]
  have hPF : unitPSb g s x m false t = true → unitPS g s x m t = true := fun h => by
    simp only [unitPSb, Bool.and_eq_true] at h
    exact h.1
  have hPT : unitPSb g s x m true t = true → unitPS g s x m t = true := fun h => by
    simp only [unitPSb, Bool.and_eq_true] at h
    exact h.1
  have hCS := unitPC_PS_disj g s x m t
  unfold LownerArmClosedPeriodStats.unitExtra LownerArmClosedUnitCell.periodStats unitCell
  simp only [unitContains g s x m N false ht, unitContains g s x m N true ht, hlen]
  generalize ((List.range N).filter (unitPC g x m)).length = nC
  generalize ((List.range N).filter (unitPS g s x m)).length = nS at hsb hS1
  generalize ((List.range N).filter (unitPSb g s x m false)).length = sg at hsb hF0 ⊢
  generalize ((List.range N).filter (unitPSb g s x m true)).length = tu at hsb hT0 ⊢
  rcases hc : unitPC g x m t with _ | _ <;> rcases hf : unitPSb g s x m false t with _ | _ <;>
    rcases hq : unitPSb g s x m true t with _ | _ <;>
    rcases hp : unitPS g s x m t with _ | _ <;>
    simp [hc, hf, hq, hp, ht0, unitToNat] at hF0 hT0 d1 d2 d3 hPS hPF hPT hCS ⊢
  all_goals first | omega | (split_ifs <;> omega)


/-! ### Ceiling forms of the counts and the exceptional events -/

theorem unitKmono_c (g s x m : ℚ) (hx : 0 < x) (hs : 0 ≤ s) :
    ⌈(g + 1 - m) / x⌉₊ ≤ ⌈(g + 1 + 2 * s - m) / x⌉₊ :=
  unitCeil_mono _ _ x m hx (by linarith)

theorem unitKmono_g (g x m : ℚ) (hx : 0 < x) :
    ⌈(g - m) / x⌉₊ ≤ ⌈(g + 1 - m) / x⌉₊ :=
  unitCeil_mono _ _ x m hx (by linarith)

theorem unitE0_iff (g s x m : ℚ) (N : ℕ) (hx : 0 < x) (hs : 0 ≤ s)
    (hNd : ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ N) :
    (((List.range N).filter (unitPC g x m)).length = 1 ∧ unitPC g x m 0 = true ∧ ((List.range N).filter (unitPS g s x m)).length = 0) ↔
      (max g (g + 1 + 2 * s - x) ≤ m ∧ m < g + 1) := by
  have hNdC : ⌈(g + 1 - m) / x⌉₊ ≤ N := (unitKmono_c g s x m hx hs).trans hNd
  have hmc := unitKmono_c g s x m hx hs
  rw [unitCount_C g x m hx N hNdC, unitCount_S g s x m hx N hNd]
  simp only [unitPC, decide_eq_true_eq, Nat.cast_zero, zero_mul, zero_add]
  constructor
  · rintro ⟨h1, ⟨hg0, hm1⟩, h3⟩
    have hKg : ⌈(g - m) / x⌉₊ = 0 := (proxyMass_ceil_zero g m x hx).mpr hg0
    rw [hKg, Nat.sub_zero] at h1
    have hle : ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ 1 := by omega
    have h4 := (proxyMass_ceil_period (g + 1 + 2 * s) m x hx 1).mp hle
    have h5 : g + 1 + 2 * s ≤ x + m := by simpa using h4
    exact ⟨max_le hg0 (by linarith), hm1⟩
  · rintro ⟨hmax, hm1⟩
    have hg0 : g ≤ m := (le_max_left _ _).trans hmax
    have hdm : g + 1 + 2 * s - x ≤ m := (le_max_right _ _).trans hmax
    have hKg : ⌈(g - m) / x⌉₊ = 0 := (proxyMass_ceil_zero g m x hx).mpr hg0
    have hKd1 : ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ 1 := by
      rw [proxyMass_ceil_period (g + 1 + 2 * s) m x hx 1]
      simpa using (by linarith : g + 1 + 2 * s ≤ x + m)
    have hKc0 : ⌈(g + 1 - m) / x⌉₊ ≠ 0 := fun h => by
      have := (proxyMass_ceil_zero (g + 1) m x hx).mp h
      linarith
    exact ⟨by omega, ⟨hg0, hm1⟩, by omega⟩

theorem unitE1_iff (g s x m : ℚ) (N : ℕ) (hx : 0 < x) (hs : 0 ≤ s)
    (hNd : ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ N) :
    (((List.range N).filter (unitPC g x m)).length = 1 ∧ unitPC g x m 0 = true) ↔
      (max g (g + 1 - x) ≤ m ∧ m < g + 1) := by
  have hNdC : ⌈(g + 1 - m) / x⌉₊ ≤ N := (unitKmono_c g s x m hx hs).trans hNd
  rw [unitCount_C g x m hx N hNdC]
  simp only [unitPC, decide_eq_true_eq, Nat.cast_zero, zero_mul, zero_add]
  constructor
  · rintro ⟨h1, ⟨hg0, hm1⟩⟩
    have hKg : ⌈(g - m) / x⌉₊ = 0 := (proxyMass_ceil_zero g m x hx).mpr hg0
    rw [hKg, Nat.sub_zero] at h1
    have h4 := (proxyMass_ceil_period (g + 1) m x hx 1).mp h1.le
    have h5 : g + 1 ≤ x + m := by simpa using h4
    exact ⟨max_le hg0 (by linarith), hm1⟩
  · rintro ⟨hmax, hm1⟩
    have hg0 : g ≤ m := (le_max_left _ _).trans hmax
    have hdm : g + 1 - x ≤ m := (le_max_right _ _).trans hmax
    have hKg : ⌈(g - m) / x⌉₊ = 0 := (proxyMass_ceil_zero g m x hx).mpr hg0
    have hKc1 : ⌈(g + 1 - m) / x⌉₊ ≤ 1 := by
      rw [proxyMass_ceil_period (g + 1) m x hx 1]
      simpa using (by linarith : g + 1 ≤ x + m)
    have hKc0 : ⌈(g + 1 - m) / x⌉₊ ≠ 0 := fun h => by
      have := (proxyMass_ceil_zero (g + 1) m x hx).mp h
      linarith
    exact ⟨by omega, ⟨hg0, hm1⟩⟩

theorem unitC_pos_iff (g s x m : ℚ) (N : ℕ) (hx : 0 < x) (h2s : 2 * s < x)
    {t : ℕ} (ht : t < N) (ht0 : t ≠ 0) (hS : unitPS g s x m t = true) :
    0 < ((List.range N).filter (unitPC g x m)).length ↔ g + x ≤ (t : ℚ) * x + m := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [unitPS, decide_eq_true_eq] at hS
  push_cast at hS ⊢
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos h
    obtain ⟨_, hjc⟩ := List.mem_filter.mp hj
    simp only [unitPC, decide_eq_true_eq] at hjc
    have hjt : j < t' + 1 := by
      by_contra hcon
      have h1 : ((t' : ℚ) + 1) ≤ (j : ℚ) := by exact_mod_cast not_lt.mp hcon
      nlinarith [hS.1, hjc.2]
    have h2 : (j : ℚ) ≤ (t' : ℚ) := by exact_mod_cast Nat.lt_succ_iff.mp hjt
    nlinarith [hjc.1]
  · intro h
    apply List.length_pos_of_mem (a := t')
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [unitPC, decide_eq_true_eq]
    constructor <;> nlinarith [hS.2]

theorem unitCell_cover_q (g s x m : ℚ) (N : ℕ) (hN : 1 ≤ N) (hx : 0 < x) (h2s : 2 * s < x)
    (hs : 0 < s) (hNd : ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ N) :
    (((unitCell g s x m N).cover 0 : ℕ) : ℚ) = (⌈(g + 1 - m) / x⌉₊ : ℚ) - (⌈(g - m) / x⌉₊ : ℚ) -
      (if (max g (g + 1 + 2 * s - x) ≤ m ∧ m < g + 1) then 1 else 0) := by
  have hNdC : ⌈(g + 1 - m) / x⌉₊ ≤ N := (unitKmono_c g s x m hx hs.le).trans hNd
  have e0 := unitE0_iff g s x m N hx hs.le hNd
  have hmc := unitKmono_g g x m hx
  have hC := unitCount_C g x m hx N hNdC
  rw [unitCell_cover g s x m N hN hx h2s]
  by_cases hP : (max g (g + 1 + 2 * s - x) ≤ m ∧ m < g + 1)
  · have h := e0.mpr hP
    have h1 : ⌈(g + 1 - m) / x⌉₊ - ⌈(g - m) / x⌉₊ = 1 := by rw [← hC]; exact h.1
    have hq : (⌈(g + 1 - m) / x⌉₊ : ℚ) - (⌈(g - m) / x⌉₊ : ℚ) = 1 := by
      have := congrArg (Nat.cast (R := ℚ)) h1
      rw [Nat.cast_sub hmc] at this
      simpa using this
    rw [if_pos hP, if_pos h, hC, h1]
    simp only [Nat.sub_self, Nat.cast_zero]
    linarith
  · have h : ¬ (((List.range N).filter (unitPC g x m)).length = 1 ∧ unitPC g x m 0 = true ∧ ((List.range N).filter (unitPS g s x m)).length = 0) := fun h => hP (e0.mp h)
    rw [if_neg hP, if_neg h, Nat.sub_zero, hC, Nat.cast_sub hmc]
    ring

/-- Per-cell size in ceiling form. -/
theorem unitCell_size_q (g s x m : ℚ) (N : ℕ) (hx : 0 < x) (hs : 0 ≤ s)
    (hNd : ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ N) :
    (((unitCell g s x m N).size : ℕ) : ℚ) = (⌈(g + 1 + 2 * s - m) / x⌉₊ : ℚ) + (⌈(g + 1 - m) / x⌉₊ : ℚ) - 2 * (⌈(g - m) / x⌉₊ : ℚ) := by
  have h2 := unitKmono_c g s x m hx hs
  have h1 := unitKmono_g g x m hx
  have hNdC : ⌈(g + 1 - m) / x⌉₊ ≤ N := h2.trans hNd
  rw [unitCell_size, unitCount_C g x m hx N hNdC, unitCount_S g s x m hx N hNd,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  ring

theorem unitCell_present_q (g s x m : ℚ) (N : ℕ) {t : ℕ} (ht : t < N) :
    ((((unitCell g s x m N).periodStats 0 t).present : ℕ) : ℚ) =
      2 * (if (g ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1) then 1 else 0) +
        (if (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1 + 2 * s) then 1 else 0) := by
  rw [unitStats_present g s x m N ht]
  simp only [unitPC, unitPS, decide_eq_true_eq]
  push_cast
  split_ifs <;> norm_num

theorem unitCell_central_q (g s x m : ℚ) (N : ℕ) {t : ℕ} (ht : t < N) :
    ((((unitCell g s x m N).periodStats 0 t).central.toNat : ℕ) : ℚ) =
      if t = 0 then 0 else
        (if (g ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1) then 1 else 0) := by
  rw [unitStats_central g s x m N ht]
  simp only [unitPC, decide_eq_true_eq]
  by_cases h0 : t = 0 <;> by_cases hP : (g ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1) <;>
    simp [h0, hP, unitToNat]

theorem unitCell_extra_pos_q (g s x m : ℚ) (N : ℕ) (hx : 0 < x) (h2s : 2 * s < x)
    {t : ℕ} (ht : t < N) (ht0 : t ≠ 0) :
    ((((unitCell g s x m N).periodStats 0 t).unitExtra : ℤ) : ℚ) =
      (if (g ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1) then 1 else 0) +
        (if (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1 + 2 * s) then 1 else 0) -
        (if (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < min (g + 1 + 2 * s) (g + x))
          then 1 else 0) := by
  rw [unitStats_extra_pos g s x m N hx h2s ht ht0]
  by_cases hC : unitPC g x m t = true
  · have hC' : (g ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1) := by
      simpa [unitPC] using hC
    have hS' : ¬ (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1 + 2 * s) := by
      intro h; linarith [hC'.2, h.1]
    have hR' : ¬ (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < min (g + 1 + 2 * s) (g + x)) := by
      intro h; linarith [hC'.2, h.1]
    rw [if_pos hC, if_pos hC', if_neg hS', if_neg hR']
    norm_num
  · have hC' : ¬ (g ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1) := by
      intro h; exact hC (by simpa [unitPC] using h)
    rw [if_neg hC, if_neg hC']
    by_cases hS : unitPS g s x m t = true
    · have hS' : (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1 + 2 * s) := by
        simpa [unitPS] using hS
      have hpos := unitC_pos_iff g s x m N hx h2s ht ht0 hS
      rw [if_pos hS, if_pos hS']
      by_cases hn : 0 < ((List.range N).filter (unitPC g x m)).length
      · have hge := hpos.mp hn
        have hR' : ¬ (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < min (g + 1 + 2 * s) (g + x)) := by
          intro h; have := h.2; have := min_le_right (g + 1 + 2 * s) (g + x); linarith
        rw [if_pos hn, if_neg hR']
        norm_num
      · have hlt : (t : ℚ) * x + m < g + x := by
          by_contra hcon
          exact hn (hpos.mpr (not_lt.mp hcon))
        have hR' : (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < min (g + 1 + 2 * s) (g + x)) :=
          ⟨hS'.1, lt_min hS'.2 hlt⟩
        rw [if_neg hn, if_pos hR']
        norm_num
    · have hS' : ¬ (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < g + 1 + 2 * s) := by
        intro h; exact hS (by simpa [unitPS] using h)
      have hR' : ¬ (g + 1 ≤ (t : ℚ) * x + m ∧ (t : ℚ) * x + m < min (g + 1 + 2 * s) (g + x)) := by
        intro h; exact hS' ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
      rw [if_neg hS, if_neg hS', if_neg hR']
      norm_num

theorem unitCell_extra_zero_q (g s x m : ℚ) (N : ℕ) (hN : 1 ≤ N) (hx : 0 < x)
    (h2s : 2 * s < x) (hs : 0 < s) (hNd : ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ N) :
    ((((unitCell g s x m N).periodStats 0 0).unitExtra : ℤ) : ℚ) =
      2 * (if (g ≤ m ∧ m < g + 1) then 1 else 0) -
        (if (max g (g + 1 - x) ≤ m ∧ m < g + 1) then 1 else 0) -
        (if (max g (g + 1 + 2 * s - x) ≤ m ∧ m < g + 1) then 1 else 0) := by
  have e1 := unitE1_iff g s x m N hx hs.le hNd
  have e0 := unitE0_iff g s x m N hx hs.le hNd
  have hS1 := unitCount_S_le_one (g := g) (s := s) (x := x) (m := m) hx h2s N
  have hpcIff : unitPC g x m 0 = true ↔ (g ≤ m ∧ m < g + 1) := by simp [unitPC]
  rw [unitStats_extra_zero g s x m N hN hx h2s]
  by_cases hp : (g ≤ m ∧ m < g + 1)
  · have hpc : unitPC g x m 0 = true := hpcIff.mpr hp
    rw [if_pos hpc, if_pos hp]
    by_cases h1 : ((List.range N).filter (unitPC g x m)).length = 1
    · have E1t : (max g (g + 1 - x) ≤ m ∧ m < g + 1) := e1.mp ⟨h1, hpc⟩
      rw [if_pos h1, if_pos E1t]
      by_cases h0 : ((List.range N).filter (unitPS g s x m)).length = 0
      · have E0t : (max g (g + 1 + 2 * s - x) ≤ m ∧ m < g + 1) := e0.mp ⟨h1, hpc, h0⟩
        rw [if_pos E0t]
        simp [h0]
        norm_num
      · have E0f : ¬ (max g (g + 1 + 2 * s - x) ≤ m ∧ m < g + 1) := fun h => h0 (e0.mpr h).2.2
        rw [if_neg E0f]
        have : ((List.range N).filter (unitPS g s x m)).length = 1 := by omega
        simp [this]
        norm_num
    · have E1f : ¬ (max g (g + 1 - x) ≤ m ∧ m < g + 1) := fun h => h1 (e1.mpr h).1
      have E0f : ¬ (max g (g + 1 + 2 * s - x) ≤ m ∧ m < g + 1) := fun h => h1 (e0.mpr h).1
      rw [if_neg h1, if_neg E1f, if_neg E0f]
      norm_num
  · have hpc : ¬ unitPC g x m 0 = true := fun h => hp (hpcIff.mp h)
    have E1f : ¬ (max g (g + 1 - x) ≤ m ∧ m < g + 1) := fun h => hp ⟨(le_max_left _ _).trans h.1, h.2⟩
    have E0f : ¬ (max g (g + 1 + 2 * s - x) ≤ m ∧ m < g + 1) :=
      fun h => hp ⟨(le_max_left _ _).trans h.1, h.2⟩
    rw [if_neg hpc, if_neg hp, if_neg E1f, if_neg E0f]
    norm_num


/-! ### Closed forms (design section 1.4) -/

def armHigherUnitOverlap (x a b : ℚ) (t : ℤ) : ℚ :=
  max 0 (min x (b - (t : ℚ) * x) - max 0 (a - (t : ℚ) * x))

def unitW0 (g s x : ℚ) : ℚ := max 0 (min x (g + 1) - max g (g + 1 + 2 * s - x))
def unitW1 (g x : ℚ) : ℚ := max 0 (min x (g + 1) - max g (g + 1 - x))
def unitO0 (g x : ℚ) : ℚ := max 0 (min x (g + 1) - g)
def unitRe (g s x : ℚ) (t : ℤ) : ℚ :=
  max 0 (min x (min (g + 1 + 2 * s - (t : ℚ) * x) (g + (1 - (t : ℚ)) * x)) -
    max 0 (g + 1 - (t : ℚ) * x))

/-- Closed period charge, with the five widths as arguments. -/
def unitPeriodOf (H S R W0 W1 O0 P : ℚ) (t : ℤ) : ℚ :=
  if t ≤ 0 then (H + 1) * S - R - W1 - W0 + (H - 1) * min 0 (S - P - O0)
  else (H + 1) * S - R + (H - 1) * min 0 (S - P)

/-- min over δ ∈ {1,H} of the paper's period-t line, in closed widths. -/
def unitPeriodPure (H g s x : ℚ) (t : ℤ) : ℚ :=
  unitPeriodOf H (1 + s) (unitRe g s x t) (unitW0 g s x) (unitW1 g x) (unitO0 g x)
    (armHigherUnitOverlap x g (g + 1 + 2 * s) t) t

def unitBasePure (H g s x : ℚ) : ℚ := H * (1 + s) + 1 - unitW0 g s x

/-- The closed unit charge: the baseline and the three representative periods. -/
def unitChargePure (H g s x : ℚ) : ℚ :=
  min (unitBasePure H g s x) (min (unitPeriodPure H g s x (⌊g / x⌋₊ : ℤ))
    (min (unitPeriodPure H g s x (⌊(g + 1) / x⌋₊ : ℤ))
      (unitPeriodPure H g s x (⌊(g + 1 + 2 * s) / x⌋₊ : ℤ))))

def armHigherUnitPeriodCharge (D : TranslatedArmDesign) (M : TranslatedArmMode) (x : ℚ)
    (t : ℤ) : ℚ :=
  unitPeriodPure (armHigherOrder D) (armModeRankMove M 1) (armModeRankSuffix M) x t

def armHigherUnitBase (D : TranslatedArmDesign) (M : TranslatedArmMode) (x : ℚ) : ℚ :=
  unitBasePure (armHigherOrder D) (armModeRankMove M 1) (armModeRankSuffix M) x

def armHigherUnitCharge (D : TranslatedArmDesign) (M : TranslatedArmMode) (x : ℚ) : ℚ :=
  unitChargePure (armHigherOrder D) (armModeRankMove M 1) (armModeRankSuffix M) x

theorem unitMinLines (H A Z : ℚ) (hH : 1 ≤ H) :
    min (A + 1 * Z) (A + H * Z) = A + Z + (H - 1) * min 0 Z := by
  rcases le_total 0 Z with h | h
  · have h1 : A + 1 * Z ≤ A + H * Z := by nlinarith
    rw [min_eq_left h1, min_eq_left h]
    ring
  · have h1 : A + H * Z ≤ A + 1 * Z := by nlinarith
    rw [min_eq_right h1, min_eq_right h]
    ring

theorem unitClipAdd (x u v w : ℚ) (huv : u ≤ v) (hvw : v ≤ w) :
    max 0 (min x v - max 0 u) + max 0 (min x w - max 0 v) = max 0 (min x w - max 0 u) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem unitOv_add (x p q r : ℚ) (t : ℤ) (hpq : p ≤ q) (hqr : q ≤ r) :
    armHigherUnitOverlap x p q t + armHigherUnitOverlap x q r t =
      armHigherUnitOverlap x p r t := by
  unfold armHigherUnitOverlap
  exact unitClipAdd x _ _ _ (by linarith) (by linarith)

theorem unitRe_eq (g s x : ℚ) (t : ℤ) :
    unitRe g s x t = armHigherUnitOverlap x (g + 1) (min (g + 1 + 2 * s) (g + x)) t := by
  have e : min (g + 1 + 2 * s - (t : ℚ) * x) (g + (1 - (t : ℚ)) * x) =
      min (g + 1 + 2 * s) (g + x) - (t : ℚ) * x := by
    rw [show g + (1 - (t : ℚ)) * x = (g + x) - (t : ℚ) * x by ring, min_sub_sub_right]
  unfold unitRe armHigherUnitOverlap
  rw [e]

theorem unitRe_zero (g s x : ℚ) (hg : 0 ≤ g) :
    unitRe g s x ((0 : ℕ) : ℤ) = armHigherUnitOverlap x (g + 1) (g + 1 + 2 * s) ((0 : ℕ) : ℤ) := by
  have e : min x (min (g + 1 + 2 * s) (g + x)) = min x (g + 1 + 2 * s) := by
    rw [← min_assoc]
    exact min_eq_left ((min_le_left x _).trans (by linarith))
  simp [unitRe, armHigherUnitOverlap, e]

theorem unitPeriodOf_dom (H S R W0 W1 O0 P : ℚ) (t : ℤ) (hH : 1 ≤ H) (hS : 1 ≤ S)
    (hW0 : 0 ≤ W0) (hR : R = 0) (hW1 : t ≤ 0 → W1 = 0) (hP1 : ¬ t ≤ 0 → P ≤ S)
    (hP2 : t ≤ 0 → P + O0 ≤ S) :
    H * S + 1 - W0 ≤ unitPeriodOf H S R W0 W1 O0 P t := by
  unfold unitPeriodOf
  split_ifs with h
  · have hm : min 0 (S - P - O0) = 0 := min_eq_left (by linarith [hP2 h])
    rw [hm, hR, hW1 h]
    linarith
  · have hm : min 0 (S - P) = 0 := min_eq_left (by linarith [hP1 h])
    rw [hm, hR]
    linarith

theorem unitOv_le {x : ℚ} (hx : 0 ≤ x) (a b : ℚ) (t : ℤ) : armHigherUnitOverlap x a b t ≤ x := by
  unfold armHigherUnitOverlap
  refine max_le hx ?_
  have h1 := min_le_left x (b - (t : ℚ) * x)
  have h2 := le_max_left 0 (a - (t : ℚ) * x)
  linarith

theorem unitOv_zero {x a b : ℚ} {t : ℤ} (h : x ≤ a - (t : ℚ) * x) :
    armHigherUnitOverlap x a b t = 0 := by
  unfold armHigherUnitOverlap
  apply max_eq_left
  have h1 := min_le_left x (b - (t : ℚ) * x)
  have h2 := le_max_right 0 (a - (t : ℚ) * x)
  linarith

theorem unitRe_zero_of {g s x : ℚ} {t : ℤ} (h : x ≤ g + 1 - (t : ℚ) * x) :
    unitRe g s x t = 0 := by
  unfold unitRe
  apply max_eq_left
  have h1 := min_le_left x (min (g + 1 + 2 * s - (t : ℚ) * x) (g + (1 - (t : ℚ)) * x))
  have h2 := le_max_right 0 (g + 1 - (t : ℚ) * x)
  linarith

theorem unitW1_zero {g x : ℚ} (h : x ≤ g) : unitW1 g x = 0 := by
  unfold unitW1
  apply max_eq_left
  have h1 := min_le_left x (g + 1)
  have h2 := le_max_left g (g + 1 - x)
  linarith

theorem unitO0_zero {g x : ℚ} (h : x ≤ g) : unitO0 g x = 0 := by
  unfold unitO0
  apply max_eq_left
  have h1 := min_le_left x (g + 1)
  linarith

theorem unitFloor_facts (a x : ℚ) (hx : 0 < x) (ha : 0 ≤ a) :
    (⌊a / x⌋₊ : ℚ) * x ≤ a ∧ a < ((⌊a / x⌋₊ : ℚ) + 1) * x :=
  ⟨(le_div_iff₀ hx).mp (Nat.floor_le (div_nonneg ha hx.le)),
    (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)⟩

/-! ### Setup and residue cut points -/

structure UnitSetup (D : TranslatedArmDesign) (M : TranslatedArmMode) (x g s : ℚ) : Prop where
  hx : 0 < x
  hs : 0 < s
  hg : 0 ≤ g
  h2s : 2 * s < x
  hhalf : D.shifts.contains (1 / 2) = false
  hgdef : armModeRankMove M 1 = g
  hsdef : armModeRankSuffix M = s

theorem unitSetup_of_guard (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (hG : armHigherUnitGuard D M u x) :
    UnitSetup D M x (armModeRankMove M 1) (armModeRankSuffix M) := by
  obtain ⟨_, hOnly, hMG, hx, _, hcut⟩ := hG
  refine ⟨hx, armModeRankSuffix_pos M hMG, armModeRankMove_nonneg M hMG 1, ?_, ?_, rfl, rfl⟩
  · have : 2 * armModeRankSuffix M ≤ armHigherUnitCutoff D M := by
      unfold armHigherUnitCutoff
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact this.trans_lt hcut
  · by_contra h
    have h' : D.shifts.contains (1 / 2) = true := by simpa using h
    have hm := List.contains_iff_mem.mp h'
    have hall := List.all_eq_true.mp (show D.shifts.all (· == 1) = true from hOnly) (1 / 2) hm
    norm_num at hall

def unitCP (D : TranslatedArmDesign) (M : TranslatedArmMode) (x a : ℚ) : Prop :=
  armHigherResidue x a = 0 ∨ armHigherResidue x a ∈ armHigherResidueCuts D M x

theorem unitCP_ends {D : TranslatedArmDesign} {M : TranslatedArmMode} {x g s : ℚ}
    (h : UnitSetup D M x g s) :
    unitCP D M x g ∧ unitCP D M x (g + 1) ∧ unitCP D M x (g + 1 + 2 * s) := by
  obtain ⟨_, _, _, _, hh, hg, hs⟩ := h
  subst hg hs
  refine ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_⟩ <;> simp [armHigherResidueCuts, hh]

theorem unitCP_add_mul {D : TranslatedArmDesign} {M : TranslatedArmMode} {x a : ℚ}
    (hx : 0 < x) (h : unitCP D M x a) (k : ℤ) : unitCP D M x (a + (k : ℚ) * x) := by
  unfold unitCP at h ⊢
  rw [armHigherResidue_add_intMul hx a k]
  exact h

theorem unitCP_sub_x {D : TranslatedArmDesign} {M : TranslatedArmMode} {x a : ℚ}
    (hx : 0 < x) (h : unitCP D M x a) : unitCP D M x (a - x) := by
  have e : a - x = a + ((-1 : ℤ) : ℚ) * x := by push_cast; ring
  rw [e]
  exact unitCP_add_mul hx h (-1)

theorem unitCP_add_x {D : TranslatedArmDesign} {M : TranslatedArmMode} {x a : ℚ}
    (hx : 0 < x) (h : unitCP D M x a) : unitCP D M x (a + x) := by
  have e : a + x = a + ((1 : ℤ) : ℚ) * x := by push_cast; ring
  rw [e]
  exact unitCP_add_mul hx h 1

theorem unitCP_max {D : TranslatedArmDesign} {M : TranslatedArmMode} {x a b : ℚ}
    (h1 : unitCP D M x a) (h2 : unitCP D M x b) : unitCP D M x (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

theorem unitCP_min {D : TranslatedArmDesign} {M : TranslatedArmMode} {x a b : ℚ}
    (h1 : unitCP D M x a) (h2 : unitCP D M x b) : unitCP D M x (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

theorem unitInd_sum (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (hx : 0 < x) {a b : ℚ} (ha : unitCP D M x a) (hb : unitCP D M x b) (j : ℕ) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi - I.lo) *
      (if a ≤ (j : ℚ) * x + armHigherCellMid I ∧ (j : ℚ) * x + armHigherCellMid I < b
        then (1 : ℚ) else 0))).sum = armHigherUnitOverlap x a b j := by
  rw [proxyMass_interval_sum D M u j x a b hx ha hb]
  simp [armHigherUnitOverlap]

theorem unitInd_sum0 (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (hx : 0 < x) {a b : ℚ} (ha : unitCP D M x a) (hb : unitCP D M x b) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi - I.lo) *
      (if a ≤ armHigherCellMid I ∧ armHigherCellMid I < b then (1 : ℚ) else 0))).sum =
      max 0 (min x b - max 0 a) := by
  have := unitInd_sum D M u x hx ha hb 0
  simpa [armHigherUnitOverlap] using this

theorem unitMid_bounds (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (hx : 0 < x) {I : ArmHigherResidueCell} (hI : I ∈ armHigherResidueCells D M u x) :
    0 ≤ armHigherCellMid I ∧ armHigherCellMid I < x := by
  obtain ⟨hlo, hlt, hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  unfold armHigherCellMid
  constructor <;> linarith

theorem unitN_bound (g s x m : ℚ) (hx : 0 < x) (hm : 0 ≤ m) :
    ⌈(g + 1 + 2 * s - m) / x⌉₊ ≤ ⌊(g + 1 + 2 * s) / x⌋₊ + 1 :=
  (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hx.le)).trans
    (Nat.ceil_le_floor_add_one _)

theorem armHigherUnitCells_eq (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    {g s : ℚ} (hg : armModeRankMove M 1 = g) (hs : armModeRankSuffix M = s) :
    armHigherUnitCells D M u x = (armHigherResidueCells D M u x).map (fun I =>
      ((I.hi - I.lo) / 2,
        unitCell g s x (armHigherCellMid I) (⌊(g + 1 + 2 * s) / x⌋₊ + 1))) := by
  subst hg hs
  unfold armHigherUnitCells
  apply List.map_congr_left
  intro I hI
  have h0 := unitRows_filter D M u x I hI false
  have h1 := unitRows_filter D M u x I hI true
  have e0 : (fun T : ArmHigherResidualType => T.cell == I && !T.parity) =
      (fun T => T.cell == I && T.parity == false) := by
    funext T; simp
  have e1 : (fun T : ArmHigherResidualType => T.cell == I && T.parity) =
      (fun T => T.cell == I && T.parity == true) := by
    funext T; simp
  rw [e0, e1, h0, h1]
  try rfl

theorem unitCells_sum (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    {g s : ℚ} (hg : armModeRankMove M 1 = g) (hs : armModeRankSuffix M = s)
    (f : LownerArmClosedUnitCell → ℚ) :
    ((armHigherUnitCells D M u x).map (fun c => c.1 * f c.2)).sum =
      ((armHigherResidueCells D M u x).map (fun I => (I.hi - I.lo) / 2 *
        f (unitCell g s x (armHigherCellMid I) (⌊(g + 1 + 2 * s) / x⌋₊ + 1)))).sum := by
  rw [armHigherUnitCells_eq D M u x hg hs]
  simp only [List.map_map, Function.comp_def]

theorem unitSum_lin3 {α : Type} (l : List α) (f₁ f₂ f₃ : α → ℚ) (a b c : ℚ) :
    (l.map fun i => a * f₁ i + b * f₂ i + c * f₃ i).sum =
      a * (l.map f₁).sum + b * (l.map f₂).sum + c * (l.map f₃).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem unitMax0 {g y : ℚ} (hg : 0 ≤ g) : max 0 (max g y) = max g y :=
  max_eq_right (hg.trans (le_max_left _ _))

/-! ### Sums over the residue cells -/

theorem unitSum_size (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x g s : ℚ)
    (h : UnitSetup D M x g s) :
    ((armHigherUnitCells D M u x).map (fun c => c.1 * (c.2.size : ℚ))).sum = 1 + s := by
  obtain ⟨cg, cc, cd⟩ := unitCP_ends h
  refine (unitCells_sum D M u x h.hgdef h.hsdef (fun c => (c.size : ℚ))).trans ?_
  have hc : ∀ I ∈ armHigherResidueCells D M u x,
      (I.hi - I.lo) / 2 * ((((unitCell g s x (armHigherCellMid I)
        (⌊(g + 1 + 2 * s) / x⌋₊ + 1)).size : ℕ)) : ℚ) =
        (1 / 2) * ((I.hi - I.lo) * (⌈(g + 1 + 2 * s - armHigherCellMid I) / x⌉₊ : ℚ)) +
        (1 / 2) * ((I.hi - I.lo) * (⌈(g + 1 - armHigherCellMid I) / x⌉₊ : ℚ)) +
        (-1) * ((I.hi - I.lo) * (⌈(g - armHigherCellMid I) / x⌉₊ : ℚ)) := by
    intro I hI
    obtain ⟨hm0, _⟩ := unitMid_bounds D M u x h.hx hI
    rw [unitCell_size_q g s x _ _ h.hx h.hs.le (unitN_bound g s x _ h.hx hm0)]
    ring
  refine (congrArg List.sum (List.map_congr_left hc)).trans ?_
  rw [unitSum_lin3, proxyMass_ceil_sum D M u (g + 1 + 2 * s) x (by linarith [h.hg, h.hs]) h.hx cd,
    proxyMass_ceil_sum D M u (g + 1) x (by linarith [h.hg]) h.hx cc,
    proxyMass_ceil_sum D M u g x h.hg h.hx cg]
  ring

theorem unitSum_cover (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x g s : ℚ)
    (h : UnitSetup D M x g s) :
    ((armHigherUnitCells D M u x).map (fun c => c.1 * ((c.2.cover 0 : ℕ) : ℚ))).sum =
      (1 - max 0 (min x (g + 1) - max g (g + 1 + 2 * s - x))) / 2 := by
  obtain ⟨cg, cc, cd⟩ := unitCP_ends h
  have cE := unitCP_max cg (unitCP_sub_x h.hx cd)
  refine (unitCells_sum D M u x h.hgdef h.hsdef (fun c => ((c.cover 0 : ℕ) : ℚ))).trans ?_
  have hc : ∀ I ∈ armHigherResidueCells D M u x,
      (I.hi - I.lo) / 2 * ((((unitCell g s x (armHigherCellMid I)
        (⌊(g + 1 + 2 * s) / x⌋₊ + 1)).cover 0 : ℕ)) : ℚ) =
        (1 / 2) * ((I.hi - I.lo) * (⌈(g + 1 - armHigherCellMid I) / x⌉₊ : ℚ)) +
        (-1 / 2) * ((I.hi - I.lo) * (⌈(g - armHigherCellMid I) / x⌉₊ : ℚ)) +
        (-1 / 2) * ((I.hi - I.lo) * (if (max g (g + 1 + 2 * s - x) ≤ armHigherCellMid I ∧
          armHigherCellMid I < g + 1) then (1 : ℚ) else 0)) := by
    intro I hI
    obtain ⟨hm0, _⟩ := unitMid_bounds D M u x h.hx hI
    rw [unitCell_cover_q g s x _ _ (Nat.le_add_left 1 _) h.hx h.h2s h.hs
      (unitN_bound g s x _ h.hx hm0)]
    ring
  refine (congrArg List.sum (List.map_congr_left hc)).trans ?_
  rw [unitSum_lin3, proxyMass_ceil_sum D M u (g + 1) x (by linarith [h.hg]) h.hx cc,
    proxyMass_ceil_sum D M u g x h.hg h.hx cg, unitInd_sum0 D M u x h.hx cE cc,
    unitMax0 h.hg]
  ring

theorem unitSum_present (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x g s : ℚ)
    (h : UnitSetup D M x g s) {t : ℕ} (ht : t ≤ ⌊(g + 1 + 2 * s) / x⌋₊) :
    ((armHigherUnitCells D M u x).map
      (fun c => c.1 * (((c.2.periodStats 0 t).present : ℕ) : ℚ))).sum =
      1 * armHigherUnitOverlap x g (g + 1) t +
        (1 / 2) * armHigherUnitOverlap x (g + 1) (g + 1 + 2 * s) t := by
  obtain ⟨cg, cc, cd⟩ := unitCP_ends h
  refine (unitCells_sum D M u x h.hgdef h.hsdef
    (fun c => (((c.periodStats 0 t).present : ℕ) : ℚ))).trans ?_
  have hc : ∀ I ∈ armHigherResidueCells D M u x,
      (I.hi - I.lo) / 2 * (((((unitCell g s x (armHigherCellMid I)
        (⌊(g + 1 + 2 * s) / x⌋₊ + 1)).periodStats 0 t).present : ℕ)) : ℚ) =
        1 * ((I.hi - I.lo) * (if (g ≤ (t : ℚ) * x + armHigherCellMid I ∧
          (t : ℚ) * x + armHigherCellMid I < g + 1) then (1 : ℚ) else 0)) +
        (1 / 2) * ((I.hi - I.lo) * (if (g + 1 ≤ (t : ℚ) * x + armHigherCellMid I ∧
          (t : ℚ) * x + armHigherCellMid I < g + 1 + 2 * s) then (1 : ℚ) else 0)) +
        0 * ((I.hi - I.lo) * (0 : ℚ)) := by
    intro I hI
    rw [unitCell_present_q g s x _ _ (Nat.lt_succ_of_le ht)]
    ring
  refine (congrArg List.sum (List.map_congr_left hc)).trans ?_
  rw [unitSum_lin3, unitInd_sum D M u x h.hx cg cc t, unitInd_sum D M u x h.hx cc cd t]
  simp

theorem unitSum_central_zero (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x g s : ℚ) (h : UnitSetup D M x g s) :
    ((armHigherUnitCells D M u x).map
      (fun c => c.1 * (((c.2.periodStats 0 0).central.toNat : ℕ) : ℚ))).sum = 0 := by
  refine (unitCells_sum D M u x h.hgdef h.hsdef
    (fun c => (((c.periodStats 0 0).central.toNat : ℕ) : ℚ))).trans ?_
  have hc : ∀ I ∈ armHigherResidueCells D M u x,
      (I.hi - I.lo) / 2 * (((((unitCell g s x (armHigherCellMid I)
        (⌊(g + 1 + 2 * s) / x⌋₊ + 1)).periodStats 0 0).central.toNat : ℕ)) : ℚ) = 0 := by
    intro I hI
    rw [unitCell_central_q g s x _ _ (Nat.zero_lt_succ _)]
    simp
  rw [List.map_congr_left hc]
  simp

theorem unitSum_central_pos (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x g s : ℚ) (h : UnitSetup D M x g s) {t : ℕ} (ht : t ≤ ⌊(g + 1 + 2 * s) / x⌋₊)
    (ht0 : t ≠ 0) :
    ((armHigherUnitCells D M u x).map
      (fun c => c.1 * (((c.2.periodStats 0 t).central.toNat : ℕ) : ℚ))).sum =
      (1 / 2) * armHigherUnitOverlap x g (g + 1) t := by
  obtain ⟨cg, cc, cd⟩ := unitCP_ends h
  refine (unitCells_sum D M u x h.hgdef h.hsdef
    (fun c => (((c.periodStats 0 t).central.toNat : ℕ) : ℚ))).trans ?_
  have hc : ∀ I ∈ armHigherResidueCells D M u x,
      (I.hi - I.lo) / 2 * (((((unitCell g s x (armHigherCellMid I)
        (⌊(g + 1 + 2 * s) / x⌋₊ + 1)).periodStats 0 t).central.toNat : ℕ)) : ℚ) =
        (1 / 2) * ((I.hi - I.lo) * (if (g ≤ (t : ℚ) * x + armHigherCellMid I ∧
          (t : ℚ) * x + armHigherCellMid I < g + 1) then (1 : ℚ) else 0)) := by
    intro I hI
    rw [unitCell_central_q g s x _ _ (Nat.lt_succ_of_le ht), if_neg ht0]
    ring
  rw [List.map_congr_left hc]
  have := unitInd_sum D M u x h.hx cg cc t
  rw [List.sum_map_mul_left, this]

theorem unitSum_extra_zero (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x g s : ℚ) (h : UnitSetup D M x g s) :
    ((armHigherUnitCells D M u x).map
      (fun c => c.1 * (((c.2.periodStats 0 0).unitExtra : ℤ) : ℚ))).sum =
      1 * max 0 (min x (g + 1) - max 0 g) +
        (-1 / 2) * max 0 (min x (g + 1) - max 0 (max g (g + 1 - x))) +
        (-1 / 2) * max 0 (min x (g + 1) - max 0 (max g (g + 1 + 2 * s - x))) := by
  obtain ⟨cg, cc, cd⟩ := unitCP_ends h
  have cE1 := unitCP_max cg (unitCP_sub_x h.hx cc)
  have cE0 := unitCP_max cg (unitCP_sub_x h.hx cd)
  refine (unitCells_sum D M u x h.hgdef h.hsdef
    (fun c => (((c.periodStats 0 0).unitExtra : ℤ) : ℚ))).trans ?_
  have hc : ∀ I ∈ armHigherResidueCells D M u x,
      (I.hi - I.lo) / 2 * (((((unitCell g s x (armHigherCellMid I)
        (⌊(g + 1 + 2 * s) / x⌋₊ + 1)).periodStats 0 0).unitExtra : ℤ)) : ℚ) =
        1 * ((I.hi - I.lo) * (if (g ≤ armHigherCellMid I ∧ armHigherCellMid I < g + 1)
          then (1 : ℚ) else 0)) +
        (-1 / 2) * ((I.hi - I.lo) * (if (max g (g + 1 - x) ≤ armHigherCellMid I ∧
          armHigherCellMid I < g + 1) then (1 : ℚ) else 0)) +
        (-1 / 2) * ((I.hi - I.lo) * (if (max g (g + 1 + 2 * s - x) ≤ armHigherCellMid I ∧
          armHigherCellMid I < g + 1) then (1 : ℚ) else 0)) := by
    intro I hI
    obtain ⟨hm0, _⟩ := unitMid_bounds D M u x h.hx hI
    rw [unitCell_extra_zero_q g s x _ _ (Nat.le_add_left 1 _) h.hx h.h2s h.hs
      (unitN_bound g s x _ h.hx hm0)]
    ring
  refine (congrArg List.sum (List.map_congr_left hc)).trans ?_
  rw [unitSum_lin3, unitInd_sum0 D M u x h.hx cg cc, unitInd_sum0 D M u x h.hx cE1 cc,
    unitInd_sum0 D M u x h.hx cE0 cc]

theorem unitSum_extra_pos (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x g s : ℚ) (h : UnitSetup D M x g s) {t : ℕ} (ht : t ≤ ⌊(g + 1 + 2 * s) / x⌋₊)
    (ht0 : t ≠ 0) :
    ((armHigherUnitCells D M u x).map
      (fun c => c.1 * (((c.2.periodStats 0 t).unitExtra : ℤ) : ℚ))).sum =
      (1 / 2) * armHigherUnitOverlap x g (g + 1) t +
        (1 / 2) * armHigherUnitOverlap x (g + 1) (g + 1 + 2 * s) t +
        (-1 / 2) * armHigherUnitOverlap x (g + 1) (min (g + 1 + 2 * s) (g + x)) t := by
  obtain ⟨cg, cc, cd⟩ := unitCP_ends h
  have cR := unitCP_min cd (unitCP_add_x h.hx cg)
  refine (unitCells_sum D M u x h.hgdef h.hsdef
    (fun c => (((c.periodStats 0 t).unitExtra : ℤ) : ℚ))).trans ?_
  have hc : ∀ I ∈ armHigherResidueCells D M u x,
      (I.hi - I.lo) / 2 * (((((unitCell g s x (armHigherCellMid I)
        (⌊(g + 1 + 2 * s) / x⌋₊ + 1)).periodStats 0 t).unitExtra : ℤ)) : ℚ) =
        (1 / 2) * ((I.hi - I.lo) * (if (g ≤ (t : ℚ) * x + armHigherCellMid I ∧
          (t : ℚ) * x + armHigherCellMid I < g + 1) then (1 : ℚ) else 0)) +
        (1 / 2) * ((I.hi - I.lo) * (if (g + 1 ≤ (t : ℚ) * x + armHigherCellMid I ∧
          (t : ℚ) * x + armHigherCellMid I < g + 1 + 2 * s) then (1 : ℚ) else 0)) +
        (-1 / 2) * ((I.hi - I.lo) * (if (g + 1 ≤ (t : ℚ) * x + armHigherCellMid I ∧
          (t : ℚ) * x + armHigherCellMid I < min (g + 1 + 2 * s) (g + x))
            then (1 : ℚ) else 0)) := by
    intro I hI
    rw [unitCell_extra_pos_q g s x _ _ h.hx h.h2s (Nat.lt_succ_of_le ht) ht0]
    ring
  refine (congrArg List.sum (List.map_congr_left hc)).trans ?_
  rw [unitSum_lin3, unitInd_sum D M u x h.hx cg cc t, unitInd_sum D M u x h.hx cc cd t,
    unitInd_sum D M u x h.hx cc cR t]


/-! ### Line algebra and the period charge -/

theorem unitLineAlg_pos (H S o1 o2 oR oall R : ℚ) (hH : 1 ≤ H) (hadd : o1 + o2 = oall)
    (hRo : R = oR) :
    min (H * S + 2 * (1 / 2 * o1 + 1 / 2 * o2 + -1 / 2 * oR) +
        1 * (S - 2 * (1 * o1 + 1 / 2 * o2) + 2 * (1 / 2 * o1)))
      (H * S + 2 * (1 / 2 * o1 + 1 / 2 * o2 + -1 / 2 * oR) +
        H * (S - 2 * (1 * o1 + 1 / 2 * o2) + 2 * (1 / 2 * o1))) =
      (H + 1) * S - R + (H - 1) * min 0 (S - oall) := by
  subst hadd hRo
  have hZ : S - 2 * (1 * o1 + 1 / 2 * o2) + 2 * (1 / 2 * o1) = S - (o1 + o2) := by ring
  rw [hZ, unitMinLines _ _ _ hH]
  ring

theorem unitLineAlg_zero (H S o1 o2 oall X0 X1 X2 R W1 W0 O0 : ℚ) (hH : 1 ≤ H)
    (hadd : o1 + o2 = oall) (hX0 : X0 = o1) (hR : R = o2) (hW1 : W1 = X1) (hW0 : W0 = X2)
    (hO : O0 = o1) :
    min (H * S + 2 * (1 * X0 + -1 / 2 * X1 + -1 / 2 * X2) +
        1 * (S - 2 * (1 * o1 + 1 / 2 * o2) + 2 * 0))
      (H * S + 2 * (1 * X0 + -1 / 2 * X1 + -1 / 2 * X2) +
        H * (S - 2 * (1 * o1 + 1 / 2 * o2) + 2 * 0)) =
      (H + 1) * S - R - W1 - W0 + (H - 1) * min 0 (S - oall - O0) := by
  subst hadd
  rw [hX0, hR, hW1, hW0, hO]
  have hZ : S - 2 * (1 * o1 + 1 / 2 * o2) + 2 * 0 = S - (o1 + o2) - o1 := by ring
  rw [hZ, unitMinLines _ _ _ hH]
  ring

theorem unitPeriod_eq (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x g s : ℚ)
    (h : UnitSetup D M x g s) (hH : 1 ≤ (armHigherOrder D : ℚ)) {t : ℕ}
    (ht : t ≤ ⌊(g + 1 + 2 * s) / x⌋₊) :
    unitPeriodPure (armHigherOrder D) g s x (t : ℤ) =
      min (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t 1)
        (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t
          (armHigherOrder D)) := by
  unfold armHigherUnitPaperLine
  dsimp only
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp only [unitSum_size D M u x g s h, unitSum_present D M u x g s h ht,
      unitSum_central_zero D M u x g s h, unitSum_extra_zero D M u x g s h, Nat.cast_one]
    have hadd := unitOv_add x g (g + 1) (g + 1 + 2 * s) ((0 : ℕ) : ℤ) (by linarith)
      (by linarith [h.hs])
    have key := unitLineAlg_zero (armHigherOrder D : ℚ) (1 + s)
      (armHigherUnitOverlap x g (g + 1) ((0 : ℕ) : ℤ))
      (armHigherUnitOverlap x (g + 1) (g + 1 + 2 * s) ((0 : ℕ) : ℤ))
      (armHigherUnitOverlap x g (g + 1 + 2 * s) ((0 : ℕ) : ℤ))
      (max 0 (min x (g + 1) - max 0 g))
      (max 0 (min x (g + 1) - max 0 (max g (g + 1 - x))))
      (max 0 (min x (g + 1) - max 0 (max g (g + 1 + 2 * s - x))))
      (unitRe g s x ((0 : ℕ) : ℤ)) (unitW1 g x) (unitW0 g s x) (unitO0 g x) hH hadd
      (by simp [armHigherUnitOverlap]) (unitRe_zero g s x h.hg)
      (by unfold unitW1; rw [unitMax0 h.hg])
      (by unfold unitW0; rw [unitMax0 h.hg])
      (by unfold unitO0 armHigherUnitOverlap; simp [max_eq_right h.hg])
    rw [key]
    unfold unitPeriodPure unitPeriodOf
    rw [if_pos (show ((0 : ℕ) : ℤ) ≤ 0 by simp)]
  · have ht0' : t ≠ 0 := Nat.pos_iff_ne_zero.mp ht0
    simp only [unitSum_size D M u x g s h, unitSum_present D M u x g s h ht,
      unitSum_central_pos D M u x g s h ht ht0', unitSum_extra_pos D M u x g s h ht ht0',
      Nat.cast_one]
    have hadd := unitOv_add x g (g + 1) (g + 1 + 2 * s) (t : ℤ) (by linarith)
      (by linarith [h.hs])
    have key := unitLineAlg_pos (armHigherOrder D : ℚ) (1 + s)
      (armHigherUnitOverlap x g (g + 1) (t : ℤ))
      (armHigherUnitOverlap x (g + 1) (g + 1 + 2 * s) (t : ℤ))
      (armHigherUnitOverlap x (g + 1) (min (g + 1 + 2 * s) (g + x)) (t : ℤ))
      (armHigherUnitOverlap x g (g + 1 + 2 * s) (t : ℤ))
      (unitRe g s x (t : ℤ)) hH hadd (unitRe_eq g s x (t : ℤ))
    rw [key]
    unfold unitPeriodPure unitPeriodOf
    rw [if_neg (show ¬ ((t : ℤ) ≤ 0) by omega)]

theorem unitDom (H g s x : ℚ) (hx : 0 < x) (hs : 0 < s) (hg : 0 ≤ g) (h2s : 2 * s < x)
    (hH : 1 ≤ H) {t : ℕ} (ht : t ≤ ⌊(g + 1 + 2 * s) / x⌋₊) (hG : t ≠ ⌊g / x⌋₊)
    (hC : t ≠ ⌊(g + 1) / x⌋₊) (hD : t ≠ ⌊(g + 1 + 2 * s) / x⌋₊) :
    unitBasePure H g s x ≤ unitPeriodPure H g s x (t : ℤ) := by
  obtain ⟨hGa, hGb⟩ := unitFloor_facts g x hx hg
  obtain ⟨hCa, hCb⟩ := unitFloor_facts (g + 1) x hx (by linarith)
  obtain ⟨hDa, hDb⟩ := unitFloor_facts (g + 1 + 2 * s) x hx (by linarith)
  have htx : (0 : ℚ) ≤ (t : ℚ) * x := by positivity
  unfold unitBasePure unitPeriodPure
  by_cases hlt : t < ⌊g / x⌋₊
  · have h1 : (t : ℚ) + 1 ≤ (⌊g / x⌋₊ : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h2 : ((t : ℚ) + 1) * x ≤ g := (mul_le_mul_of_nonneg_right h1 hx.le).trans hGa
    have hxg : x ≤ g := by nlinarith
    refine unitPeriodOf_dom H (1 + s) (unitRe g s x (t : ℤ)) (unitW0 g s x) (unitW1 g x)
      (unitO0 g x) (armHigherUnitOverlap x g (g + 1 + 2 * s) (t : ℤ)) (t : ℤ) hH
      (by linarith) (le_max_left _ _)
      (unitRe_zero_of (by push_cast; nlinarith)) ?_ ?_ ?_
    · intro _; exact unitW1_zero hxg
    · intro _
      rw [unitOv_zero (x := x) (a := g) (b := g + 1 + 2 * s) (t := (t : ℤ))
        (by push_cast; nlinarith)]
      linarith
    · intro _
      rw [unitOv_zero (x := x) (a := g) (b := g + 1 + 2 * s) (t := (t : ℤ))
        (by push_cast; nlinarith), unitO0_zero hxg]
      linarith
  · have hGt : ⌊g / x⌋₊ < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hG)
    by_cases hlt2 : t < ⌊(g + 1) / x⌋₊
    · have h1 : (⌊g / x⌋₊ : ℚ) + 1 ≤ (t : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hGt
      have h2 : ((⌊g / x⌋₊ : ℚ) + 1) * x ≤ (t : ℚ) * x :=
        mul_le_mul_of_nonneg_right h1 hx.le
      have hgt : g < (t : ℚ) * x := hGb.trans_le h2
      have h3 : (t : ℚ) + 1 ≤ (⌊(g + 1) / x⌋₊ : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt2
      have h4 : ((t : ℚ) + 1) * x ≤ g + 1 := (mul_le_mul_of_nonneg_right h3 hx.le).trans hCa
      have hx1 : x ≤ 1 := by nlinarith
      refine unitPeriodOf_dom H (1 + s) (unitRe g s x (t : ℤ)) (unitW0 g s x) (unitW1 g x)
        (unitO0 g x) (armHigherUnitOverlap x g (g + 1 + 2 * s) (t : ℤ)) (t : ℤ) hH
        (by linarith) (le_max_left _ _)
        (unitRe_zero_of (by push_cast; nlinarith)) ?_ ?_ ?_
      · intro h; exact absurd h (by omega)
      · intro _; exact (unitOv_le hx.le _ _ _).trans (by linarith)
      · intro h; exact absurd h (by omega)
    · exfalso
      have hCt : ⌊(g + 1) / x⌋₊ < t := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm hC)
      have hDt : t < ⌊(g + 1 + 2 * s) / x⌋₊ := lt_of_le_of_ne ht hD
      have h1 : (⌊(g + 1) / x⌋₊ : ℚ) + 1 ≤ (t : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hCt
      have h2 : (t : ℚ) + 1 ≤ (⌊(g + 1 + 2 * s) / x⌋₊ : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt hDt
      have h3 := mul_le_mul_of_nonneg_right h1 hx.le
      have h4 := mul_le_mul_of_nonneg_right h2 hx.le
      nlinarith

theorem unitFold_le_init {α : Type} (f : α → ℚ) (l : List α) (init : ℚ) :
    l.foldl (fun m a => min m (f a)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (min_le_left _ _)

theorem unitFold_le_mem {α : Type} (f : α → ℚ) (l : List α) (init : ℚ) {a : α} (ha : a ∈ l) :
    l.foldl (fun m a => min m (f a)) init ≤ f a := by
  induction l generalizing init with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (unitFold_le_init f l _).trans (min_le_right _ _)
    · exact ih _ ha'

theorem unitFold_ge {α : Type} (f : α → ℚ) (l : List α) (v init : ℚ) (hinit : v ≤ init)
    (h : ∀ a ∈ l, v ≤ f a) : v ≤ l.foldl (fun m a => min m (f a)) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons b l ih =>
    simp only [List.foldl_cons]
    exact ih _ (le_min hinit (h b (List.mem_cons_self ..)))
      (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem unitCharge_eq_paper_aux (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x g s : ℚ) (h : UnitSetup D M x g s) (hH : 1 ≤ (armHigherOrder D : ℚ)) :
    unitChargePure (armHigherOrder D) g s x = armHigherUnitPaperCharge D M u x := by
  unfold armHigherUnitPaperCharge
  dsimp only
  rw [h.hgdef, h.hsdef]
  have hbase : armHigherUnitPaperBase (armHigherOrder D) (armHigherUnitCells D M u x) =
      unitBasePure (armHigherOrder D) g s x := by
    unfold armHigherUnitPaperBase unitBasePure unitW0
    rw [unitSum_size D M u x g s h, unitSum_cover D M u x g s h]
    ring
  have hf : ∀ t ∈ List.range (⌊(g + 1 + 2 * s) / x⌋₊ + 1),
      min (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t 1)
        (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t
          (armHigherOrder D)) = unitPeriodPure (armHigherOrder D) g s x (t : ℤ) :=
    fun t ht => (unitPeriod_eq D M u x g s h hH (Nat.lt_succ_iff.mp (List.mem_range.mp ht))).symm
  have hGm : ⌊g / x⌋₊ ∈ List.range (⌊(g + 1 + 2 * s) / x⌋₊ + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [h.hs]) h.hx.le)))
  have hCm : ⌊(g + 1) / x⌋₊ ∈ List.range (⌊(g + 1 + 2 * s) / x⌋₊ + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [h.hs]) h.hx.le)))
  have hDm : ⌊(g + 1 + 2 * s) / x⌋₊ ∈ List.range (⌊(g + 1 + 2 * s) / x⌋₊ + 1) :=
    List.mem_range.mpr (Nat.lt_succ_self _)
  apply le_antisymm
  · refine unitFold_ge (fun t => min
      (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t 1)
      (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t
        (armHigherOrder D))) _ _ _ ?_ ?_
    · rw [hbase]
      unfold unitChargePure
      exact min_le_left _ _
    · intro t ht
      show _ ≤ min _ _
      rw [hf t ht]
      by_cases e1 : t = ⌊g / x⌋₊
      · subst e1
        unfold unitChargePure
        exact (min_le_right _ _).trans (min_le_left _ _)
      · by_cases e2 : t = ⌊(g + 1) / x⌋₊
        · subst e2
          unfold unitChargePure
          exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        · by_cases e3 : t = ⌊(g + 1 + 2 * s) / x⌋₊
          · subst e3
            unfold unitChargePure
            exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          · have hdom := unitDom (armHigherOrder D) g s x h.hx h.hs h.hg h.h2s hH
              (Nat.lt_succ_iff.mp (List.mem_range.mp ht)) e1 e2 e3
            unfold unitChargePure
            exact (min_le_left _ _).trans hdom
  · unfold unitChargePure
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · rw [← hbase]
      exact unitFold_le_init _ _ _
    · exact (unitFold_le_mem (fun t => min
        (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t 1)
        (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t
          (armHigherOrder D))) (List.range (⌊(g + 1 + 2 * s) / x⌋₊ + 1))
        (armHigherUnitPaperBase (armHigherOrder D) (armHigherUnitCells D M u x)) hGm).trans
        (le_of_eq (hf _ hGm))
    · exact (unitFold_le_mem (fun t => min
        (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t 1)
        (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t
          (armHigherOrder D))) (List.range (⌊(g + 1 + 2 * s) / x⌋₊ + 1))
        (armHigherUnitPaperBase (armHigherOrder D) (armHigherUnitCells D M u x)) hCm).trans
        (le_of_eq (hf _ hCm))
    · exact (unitFold_le_mem (fun t => min
        (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t 1)
        (armHigherUnitPaperLine (armHigherOrder D) (armHigherUnitCells D M u x) t
          (armHigherOrder D))) (List.range (⌊(g + 1 + 2 * s) / x⌋₊ + 1))
        (armHigherUnitPaperBase (armHigherOrder D) (armHigherUnitCells D M u x)) hDm).trans
        (le_of_eq (hf _ hDm))

/-- The closed unit charge is exactly the paper's formula at every admitted point. -/
theorem armHigherUnitCharge_eq_paper (D : TranslatedArmDesign) (_hD : D.Covers)
    (M : TranslatedArmMode) (_hM : M ∈ D.modes) (u : ℕ) (x : ℚ)
    (hG : armHigherUnitGuard D M u x) :
    armHigherUnitCharge D M x = armHigherUnitPaperCharge D M u x := by
  have h := unitSetup_of_guard D M u x hG
  have hH23 : armHigherOrder D = 2 ∨ armHigherOrder D = 3 := by
    obtain ⟨⟨h, _⟩, _⟩ := hG
    exact h
  have hH : 1 ≤ (armHigherOrder D : ℚ) := by
    rcases hH23 with h2 | h3
    · rw [h2]; norm_num
    · rw [h3]; norm_num
  exact unitCharge_eq_paper_aux D M u x _ _ h hH

#print axioms armHigherUnitCharge_eq_paper

end CatalanCore.Uniform.Content.Generic.UR
