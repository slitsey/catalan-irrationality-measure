module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxy
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxy
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCharge
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCharge

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL

private def costRows (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) :=
  (armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell == I)
private def costN (ts : List ArmHigherResidualType) (b : Bool) : ℕ :=
  (ts.filter (fun T => T.parity == b)).length
private def costQ (ts : List ArmHigherResidualType) (b : Bool) (j : ℕ) : ℕ :=
  (ts.filter (fun T => T.parity == b && T.period == j)).length
private def costDegree (Q : ArmHigherPivotShape) : Bool :=
  Q.kind == .degreeOne && Q.probeDegree == 1
private def costSector (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (I : ArmHigherResidueCell) : Bool :=
  D.shifts.contains (1/2) && decide
    (armHigherResidue x (x/2+armModeRankMove M 1-armModeRankMove M (1/2))
      ≤ armHigherCellMid I)
private def costWidth (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (f : ArmHigherResidueCell → ℚ) : ℚ :=
  ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*f I)).sum
def armHigherProxyModeGain (hasHalf : Bool) (mass imbalance pure : ℚ)
    (solo : ℕ → Bool → ℚ) (presence exceptional exceptionalSmall : ℕ → ℚ) :
    ArmHigherPivotProxyMode → ℚ
  | .noLow => imbalance + pure
  | .halfLow j => solo j false + solo j true + exceptionalSmall j
  | .zeroLow j chosen =>
      presence j + solo j false + solo j true - mass + exceptional j -
        (if hasHalf then solo j (!chosen) else 0)

structure ArmHigherProxyCostWidths (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (mass imbalance pure : ℚ) (solo : ℕ → Bool → ℚ)
    (presence exceptional exceptionalSmall : ℕ → ℚ) : Prop where
  mass_eq :
    ((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum = mass
  imbalance_eq :
    costWidth D M u x (fun I =>
      abs ((costN (costRows D M u x Q I) false : ℚ) -
        (costN (costRows D M u x Q I) true : ℚ)) / 2) = imbalance
  pure_eq :
    costWidth D M u x (fun I =>
      if costDegree Q && (costRows D M u x Q I).all (fun T => T.period == 1)
      then ((min (costN (costRows D M u x Q I) false)
        (costN (costRows D M u x Q I) true) : ℕ) : ℚ) else 0) = pure
  solo_eq : ∀ j sector,
    costWidth D M u x (fun I =>
      if (costRows D M u x Q I).length = 1 ∧
        0 < costQ (costRows D M u x Q I) false j +
          costQ (costRows D M u x Q I) true j ∧
        costSector D M x I = sector then (1 : ℚ) else 0) = solo j sector
  presence_eq : ∀ j,
    costWidth D M u x (fun I =>
      if 0 < costQ (costRows D M u x Q I) false j +
        costQ (costRows D M u x Q I) true j then (1 : ℚ) else 0) = presence j
  exceptional_eq : ∀ j,
    costWidth D M u x (fun I =>
      if costDegree Q = true ∧ j = 1 ∧
        0 < costQ (costRows D M u x Q I) false j ∧
        0 < costQ (costRows D M u x Q I) true j then (1 : ℚ) else 0) = exceptional j
  exceptionalSmall_eq : ∀ j,
    costWidth D M u x (fun I =>
      if costDegree Q = true ∧ j = 1 ∧
        0 < costQ (costRows D M u x Q I) false j ∧
        0 < costQ (costRows D M u x Q I) true j ∧
        (costRows D M u x Q I).length ≤ 3 then (1 : ℚ) else 0) = exceptionalSmall j

private theorem cost_side_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (f : ArmHigherResidualType → ℚ) :
    ((armHigherPivotTypes D M u x Q).1.map (fun T => f {T with parity := !T.parity})).sum =
      ((armHigherPivotTypes D M u x Q).2.map f).sum := by
  let number := max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
    (Q.principalPeriods + Q.alternatingPeriods)
  have hperiod (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) :
      ((foldChargeResidualAt M x Q I b j true).map (fun T => f {T with parity := !T.parity})).sum =
        ((foldChargeResidualAt M x Q I (!b) j false).map f).sum := by
    have h := congrArg (fun ts => (ts.map f).sum) (foldChargeResidualAt_flip M x Q I b j)
    simpa only [List.map_map,Function.comp_def] using h
  have hb (I : ArmHigherResidueCell) (b : Bool) :
      (((List.range number).flatMap fun j => foldChargeResidualAt M x Q I b j true).map
        (fun T => f {T with parity := !T.parity})).sum =
      (((List.range number).flatMap fun j => foldChargeResidualAt M x Q I (!b) j false).map f).sum := by
    simp only [List.map_flatMap,List.flatMap_def,List.map_flatten,List.sum_flatten,
      List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    exact hperiod I b j
  simp only [List.map_flatMap,List.flatMap_def,List.map_flatten,List.sum_flatten,
    List.map_map,Function.comp_def] at hb
  rw [foldChargeTypes_eq]
  dsimp only
  simp only [List.map_flatMap,List.flatMap_def,List.map_flatten,List.sum_flatten,
    List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I _
  simp only [List.flatMap_cons,List.flatMap_nil,List.map_append,List.sum_append,
    List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,add_zero]
  rw [hb I false,hb I true]
  simp only [Bool.not_false,Bool.not_true]
  ring


private theorem cost_pair_sum (ts : List ArmHigherResidualType)
    (a b q : ArmHigherResidualType → ℚ)
    (h : ∀ T∈ts, a T+b T=q T) :
    (ts.map (fun T => armHigherTypeMass T*a T)).sum +
      (ts.map (fun T => armHigherTypeMass T*b T)).sum =
      (ts.map (fun T => armHigherTypeMass T*q T)).sum := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    have ht := h T (by simp)
    have hs := ih (fun U hu => h U (List.mem_cons_of_mem T hu))
    simp only [List.map_cons,List.sum_cons]
    rw [← hs,← ht]
    ring


private theorem cost_sum_mul {α : Type} (ts : List α) (f : α → ℚ) (a : ℚ) :
    (ts.map (fun t => f t*a)).sum = (ts.map f).sum*a := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; ring


private theorem cost_flat_select {α β : Type} [DecidableEq α]
    (xs : List α) (f : α → List β) (a : α) (hnd : xs.Nodup) :
    (xs.flatMap (fun b => if b=a then f b else [])) = if a∈xs then f a else [] := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨hb,htail⟩ := List.nodup_cons.mp hnd
    by_cases h : b=a
    · subst b
      simp [List.flatMap_cons,ih htail,hb]
    · simp [List.flatMap_cons,h,ih htail,Ne.symm h]


private def cost_cell_rows (M : TranslatedArmMode) (x : ℚ) (Q : ArmHigherPivotShape)
    (number : ℕ) (I : ArmHigherResidueCell) : List ArmHigherResidualType :=
  [false,true].flatMap fun b => (List.range number).flatMap fun j =>
    foldChargeResidualAt M x Q I b j true


private theorem cost_residual_coords (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ)
    (T : ArmHigherResidualType) (hT : T∈foldChargeResidualAt M x Q I b j true) :
    T.cell=I ∧ T.parity=b ∧ T.period=j := by
  unfold foldChargeResidualAt at hT
  split_ifs at hT <;> simp_all only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] <;> aesop


private theorem cost_cell_rows_coords (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell)
    (T : ArmHigherResidualType) (hT : T∈cost_cell_rows M x Q number I) : T.cell=I := by
  obtain ⟨b,_,hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨j,_,hT⟩ := List.mem_flatMap.mp hT
  exact (cost_residual_coords M x Q I b j T hT).1


private theorem cost_filter_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (hI : I∈armHigherResidueCells D M u x) :
    ((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)) =
      cost_cell_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I := by
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
    (Q.principalPeriods+Q.alternatingPeriods)
  have he (J : ArmHigherResidueCell) :
      (cost_cell_rows M x Q number J).filter (fun T => T.cell==I) =
      if J=I then cost_cell_rows M x Q number J else [] := by
    by_cases h : J=I
    · subst J
      rw [if_pos rfl]
      apply List.filter_eq_self.mpr
      intro T hT
      exact beq_iff_eq.mpr (cost_cell_rows_coords M x Q number I T hT)
    · rw [if_neg h]
      apply List.filter_eq_nil_iff.mpr
      intro T hT
      intro ht
      exact h ((cost_cell_rows_coords M x Q number J T hT).symm.trans (beq_iff_eq.mp ht))
  change ((armHigherResidueCells D M u x).flatMap
    (cost_cell_rows M x Q number)).filter (fun T => T.cell==I) = _
  rw [List.filter_flatMap]
  simp_rw [he]
  rw [cost_flat_select _ _ I (armHigherResidueCells_nodup D M u x),if_pos hI]


private theorem cost_rows_split_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (f : ArmHigherResidualType → ℚ) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    ((armHigherPivotTypes D M u x Q).1.map f).sum =
      ((armHigherResidueCells D M u x).map (fun I =>
        ((cost_cell_rows M x Q number I).map f).sum)).sum := by
  change (((armHigherResidueCells D M u x).flatMap (cost_cell_rows M x Q
    (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)))).map f).sum = _
  simp only [List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]


private theorem cost_parity_sum (ts : List ArmHigherResidualType) (v0 v1 : ℚ) :
    (ts.map (fun T => if T.parity then v1 else v0)).sum =
      ((ts.filter (fun T => !T.parity)).length:ℚ)*v0 +
      ((ts.filter (fun T => T.parity)).length:ℚ)*v1 := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    cases hb : T.parity <;> simp [hb,ih] <;> ring


private theorem cost_noLow_arith (n0 n1 : ℕ) (pure : Bool) :
    (n0:ℚ)*(if pure then 2 else if n0≤n1 then 4 else 2) +
    (n1:ℚ)*(if pure then 2 else if n1<n0 then 4 else 2) =
    3*((n0:ℚ)+(n1:ℚ))-abs ((n0:ℚ)-(n1:ℚ))-
      (if pure then 2*((min n0 n1:ℕ):ℚ) else 0) := by
  by_cases h : n0≤n1
  · have hq : (n0:ℚ)≤(n1:ℚ) := by exact_mod_cast h
    have hh : ¬n1<n0 := Nat.not_lt.mpr h
    rw [abs_of_nonpos (sub_nonpos.mpr hq),min_eq_left h]
    cases pure <;> simp [h,hh] <;> ring
  · have hh : n1<n0 := Nat.lt_of_not_ge h
    have hq : (n1:ℚ)≤(n0:ℚ) := by exact_mod_cast hh.le
    rw [abs_of_nonneg (sub_nonneg.mpr hq),min_eq_right hh.le]
    cases pure <;> simp [h,hh] <;> ring


private theorem cost_sum_ones (ts : List ArmHigherResidualType) :
    (ts.map (fun _ => (1:ℚ))).sum=(ts.length:ℚ) := by
  induction ts with
  | nil => simp
  | cons T ts ih => simp [ih]; ring


private theorem cost_weighted_cell (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (f : ArmHigherResidualType → ℚ)
    (hcell : ∀ T∈ts, T.cell=I) :
    (ts.map (fun T => armHigherTypeMass T*f T)).sum =
      (I.hi-I.lo)/2*(ts.map f).sum := by
  have he : ts.map (fun T => armHigherTypeMass T*f T) =
      ts.map (fun T => f T*((I.hi-I.lo)/2)) := by
    apply List.map_congr_left
    intro T hT
    simp only [armHigherTypeMass,hcell T hT]
    ring
  rw [he,cost_sum_mul]
  ring


private theorem cost_parity_cost (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (v0 v1 : ℚ) (hcell : ∀ T∈ts, T.cell=I) :
    (ts.map (fun T => armHigherTypeMass T*(if T.parity then v1 else v0))).sum =
      (I.hi-I.lo)/2 * (((ts.filter (fun T => !T.parity)).length:ℚ)*v0 +
        ((ts.filter (fun T => T.parity)).length:ℚ)*v1) := by
  rw [cost_weighted_cell ts I _ hcell,cost_parity_sum]


private theorem cost_noLow_cell_cost (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (pure : Bool) (hcell : ∀ T∈ts, T.cell=I) :
    let n0 := (ts.filter (fun T => !T.parity)).length
    let n1 := (ts.filter (fun T => T.parity)).length
    (ts.map (fun T => armHigherTypeMass T*
      (if T.parity then (if pure then 2 else if n1<n0 then 4 else 2)
       else (if pure then 2 else if n0≤n1 then 4 else 2)))).sum =
    3*(ts.map armHigherTypeMass).sum - (I.hi-I.lo)/2*abs ((n0:ℚ)-(n1:ℚ)) -
      (I.hi-I.lo)*(if pure then ((min n0 n1:ℕ):ℚ) else 0) := by
  dsimp only
  rw [cost_parity_cost ts I _ _ hcell,cost_noLow_arith]
  have hm := cost_parity_cost ts I 1 1 hcell
  simp only [ite_self,mul_one] at hm
  rw [hm]
  cases pure <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring


private theorem cost_target_parity_sum (ts : List ArmHigherResidualType)
    (j : ℕ) (base v0 v1 : ℚ) :
    (ts.map (fun T => if T.period=j then (if T.parity then v1 else v0) else base)).sum =
      base*(ts.length:ℚ) +
      ((ts.filter (fun T => !T.parity && (T.period==j))).length:ℚ)*(v0-base) +
      ((ts.filter (fun T => T.parity && (T.period==j))).length:ℚ)*(v1-base) := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    cases hb : T.parity <;> by_cases hj : T.period=j <;> simp [hb,hj,ih] <;> ring


private theorem cost_zeroLow_arith (n0 n1 q0 q1 : ℕ) (penalty exception : Bool)
    (hq0 : q0≤1) (hq1 : q1≤1) (h0 : q0≤n0) (h1 : q1≤n1)
    (hb0 : n0≤n1+1) (hb1 : n1≤n0+1) :
    let v0 : ℚ := if 0<q1 then (if exception then 2 else 3)
      else if 0<n1 then 2 else if penalty then 2 else 0
    let v1 : ℚ := if 0<q0 then (if exception then 2 else 3)
      else if 0<n0 then 2 else if penalty then 2 else 0
    4*((n0:ℚ)+(n1:ℚ))+(q0:ℚ)*(v0-4)+(q1:ℚ)*(v1-4) =
      4*((n0:ℚ)+(n1:ℚ)) - 2*(if 0<q0+q1 then (1:ℚ) else 0) -
      2*(if n0+n1=1 ∧ 0<q0+q1 then (1:ℚ) else 0) +
      2*(if penalty && decide (n0+n1=1 ∧ 0<q0+q1) then (1:ℚ) else 0) -
      2*(if exception && decide (0<q0 ∧ 0<q1) then (1:ℚ) else 0) := by
  dsimp only
  have hq0' : q0=0 ∨ q0=1 := by omega
  have hq1' : q1=0 ∨ q1=1 := by omega
  rcases hq0' with rfl | rfl <;> rcases hq1' with rfl | rfl <;>
    by_cases hz0 : n0=0 <;> by_cases hz1 : n1=0 <;> by_cases hs : n0+n1=1 <;>
    cases penalty <;> cases exception
  all_goals try (simp only [hz0,hz1,zero_add,add_zero] at hs)
  all_goals first | (exfalso; omega) | (simp [Nat.pos_iff_ne_zero,hz0,hz1,hs] <;> ring)


private theorem cost_halfLow_arith (n0 n1 q0 q1 : ℕ) (exception : Bool)
    (hq0 : q0≤1) (hq1 : q1≤1) (h0 : q0≤n0) (h1 : q1≤n1)
    (hb0 : n0≤n1+1) (hb1 : n1≤n0+1) :
    let v0 : ℚ := if n0+n1=1 then 1 else if exception && decide (0<q1) then
      (if q1<n1 then 3 else if q0<n0 then 1 else 2) else 3
    let v1 : ℚ := if n0+n1=1 then 1 else if exception && decide (0<q0) then
      (if q0<n0 then 3 else if q1<n1 then 1 else 2) else 3
    3*((n0:ℚ)+(n1:ℚ))+(q0:ℚ)*(v0-3)+(q1:ℚ)*(v1-3) =
      3*((n0:ℚ)+(n1:ℚ)) - 2*(if n0+n1=1 ∧ 0<q0+q1 then (1:ℚ) else 0) -
      2*(if exception && decide (0<q0 ∧ 0<q1 ∧ n0+n1≤3) then (1:ℚ) else 0) := by
  dsimp only
  have hq0' : q0=0 ∨ q0=1 := by omega
  have hq1' : q1=0 ∨ q1=1 := by omega
  by_cases hz0 : q0<n0 <;> by_cases hz1 : q1<n1 <;>
    rcases hq0' with rfl | rfl <;> rcases hq1' with rfl | rfl <;>
    by_cases hs : n0+n1=1 <;> by_cases hn : n0+n1≤3 <;> cases exception
  all_goals first | (exfalso; omega) | (simp [hs,hn,hz0,hz1] <;> ring)


private theorem cost_target_parity_cost (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (j : ℕ) (base v0 v1 : ℚ) (hcell : ∀ T∈ts,T.cell=I) :
    (ts.map (fun T => armHigherTypeMass T*
      (if T.period=j then (if T.parity then v1 else v0) else base))).sum =
      base*(ts.map armHigherTypeMass).sum+(I.hi-I.lo)/2 *
        (((ts.filter (fun T => !T.parity && (T.period==j))).length:ℚ)*(v0-base) +
         ((ts.filter (fun T => T.parity && (T.period==j))).length:ℚ)*(v1-base)) := by
  rw [cost_weighted_cell ts I _ hcell,cost_target_parity_sum]
  have hm := cost_weighted_cell ts I (fun _ => (1:ℚ)) hcell
  simp only [mul_one,cost_sum_ones] at hm
  rw [hm]
  ring


private theorem cost_target_count_le (ts : List ArmHigherResidualType) (j : ℕ) :
    (ts.filter (fun T => !T.parity && (T.period==j))).length≤(ts.filter (fun T => !T.parity)).length ∧
    (ts.filter (fun T => T.parity && (T.period==j))).length≤(ts.filter (fun T => T.parity)).length := by
  have hf0 : ts.filter (fun T => !T.parity && (T.period==j)) =
      (ts.filter (fun T => !T.parity)).filter (fun T => T.period==j) := by
    simp only [List.filter_filter,Bool.and_comm]
  have hf1 : ts.filter (fun T => T.parity && (T.period==j)) =
      (ts.filter (fun T => T.parity)).filter (fun T => T.period==j) := by
    simp only [List.filter_filter,Bool.and_comm]
  rw [hf0,hf1]
  exact ⟨List.length_filter_le _ _,List.length_filter_le _ _⟩


private theorem cost_cell_mass_parity (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (hcell : ∀ T∈ts,T.cell=I) :
    (ts.map armHigherTypeMass).sum=(I.hi-I.lo)/2 *
      (((ts.filter (fun T => !T.parity)).length:ℚ)+((ts.filter (fun T => T.parity)).length:ℚ)) := by
  have hm := cost_weighted_cell ts I (fun _ => (1:ℚ)) hcell
  simp only [mul_one,cost_sum_ones] at hm
  have hn := cost_parity_sum ts 1 1
  simp only [ite_self,cost_sum_ones,mul_one] at hn
  rw [hm,hn]


private theorem cost_zeroLow_cell_cost (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (j : ℕ) (penalty exception : Bool)
    (hcell : ∀ T∈ts,T.cell=I)
    (hq0 : (ts.filter (fun T => !T.parity && (T.period==j))).length≤1)
    (hq1 : (ts.filter (fun T => T.parity && (T.period==j))).length≤1)
    (hb0 : (ts.filter (fun T => !T.parity)).length≤(ts.filter (fun T => T.parity)).length+1)
    (hb1 : (ts.filter (fun T => T.parity)).length≤(ts.filter (fun T => !T.parity)).length+1) :
    let n0 := (ts.filter (fun T => !T.parity)).length
    let n1 := (ts.filter (fun T => T.parity)).length
    let q0 := (ts.filter (fun T => !T.parity && (T.period==j))).length
    let q1 := (ts.filter (fun T => T.parity && (T.period==j))).length
    let v0 : ℚ := if 0<q1 then (if exception then 2 else 3)
      else if 0<n1 then 2 else if penalty then 2 else 0
    let v1 : ℚ := if 0<q0 then (if exception then 2 else 3)
      else if 0<n0 then 2 else if penalty then 2 else 0
    (ts.map (fun T => armHigherTypeMass T*
      (if T.period=j then (if T.parity then v1 else v0) else 4))).sum =
      4*(ts.map armHigherTypeMass).sum - (I.hi-I.lo)*(if 0<q0+q1 then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if n0+n1=1 ∧ 0<q0+q1 then (1:ℚ) else 0) +
      (I.hi-I.lo)*(if penalty && decide (n0+n1=1 ∧ 0<q0+q1) then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if exception && decide (0<q0 ∧ 0<q1) then (1:ℚ) else 0) := by
  dsimp only
  rw [cost_target_parity_cost ts I j 4 _ _ hcell,cost_cell_mass_parity ts I hcell]
  have hle := cost_target_count_le ts j
  have ha := cost_zeroLow_arith
    (ts.filter (fun T => !T.parity)).length (ts.filter (fun T => T.parity)).length
    (ts.filter (fun T => !T.parity && (T.period==j))).length
    (ts.filter (fun T => T.parity && (T.period==j))).length
    penalty exception hq0 hq1 hle.1 hle.2 hb0 hb1
  dsimp only at ha
  linear_combination ((I.hi-I.lo)/2)*ha


private theorem cost_halfLow_cell_cost (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (j : ℕ) (exception : Bool)
    (hcell : ∀ T∈ts,T.cell=I)
    (hq0 : (ts.filter (fun T => !T.parity && (T.period==j))).length≤1)
    (hq1 : (ts.filter (fun T => T.parity && (T.period==j))).length≤1)
    (hb0 : (ts.filter (fun T => !T.parity)).length≤(ts.filter (fun T => T.parity)).length+1)
    (hb1 : (ts.filter (fun T => T.parity)).length≤(ts.filter (fun T => !T.parity)).length+1) :
    let n0 := (ts.filter (fun T => !T.parity)).length
    let n1 := (ts.filter (fun T => T.parity)).length
    let q0 := (ts.filter (fun T => !T.parity && (T.period==j))).length
    let q1 := (ts.filter (fun T => T.parity && (T.period==j))).length
    let v0 : ℚ := if n0+n1=1 then 1 else if exception && decide (0<q1) then
      (if q1<n1 then 3 else if q0<n0 then 1 else 2) else 3
    let v1 : ℚ := if n0+n1=1 then 1 else if exception && decide (0<q0) then
      (if q0<n0 then 3 else if q1<n1 then 1 else 2) else 3
    (ts.map (fun T => armHigherTypeMass T*
      (if T.period=j then (if T.parity then v1 else v0) else 3))).sum =
      3*(ts.map armHigherTypeMass).sum -
      (I.hi-I.lo)*(if n0+n1=1 ∧ 0<q0+q1 then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if exception && decide (0<q0 ∧ 0<q1 ∧ n0+n1≤3) then (1:ℚ) else 0) := by
  dsimp only
  rw [cost_target_parity_cost ts I j 3 _ _ hcell,cost_cell_mass_parity ts I hcell]
  have hle := cost_target_count_le ts j
  have ha := cost_halfLow_arith
    (ts.filter (fun T => !T.parity)).length (ts.filter (fun T => T.parity)).length
    (ts.filter (fun T => !T.parity && (T.period==j))).length
    (ts.filter (fun T => T.parity && (T.period==j))).length
    exception hq0 hq1 hle.1 hle.2 hb0 hb1
  dsimp only at ha
  linear_combination ((I.hi-I.lo)/2)*ha


private theorem cost_any_target (ts : List ArmHigherResidualType) (j : ℕ) :
    ts.any (fun T => T.period==j) = decide (0<(ts.filter (fun T => T.period==j)).length) := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    by_cases h : T.period=j <;> simp [h,ih]


private theorem cost_any_non_target (ts : List ArmHigherResidualType) (j : ℕ) :
    ts.any (fun T => T.period != j) = decide ((ts.filter (fun T => T.period==j)).length<ts.length) := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    by_cases h : T.period=j
    · simp [h,ih]
    · have hle : (ts.filter (fun T => T.period==j)).length≤ts.length := List.length_filter_le _ _
      simp [h,ih,show (ts.filter (fun T => T.period==j)).length<ts.length+1 from by omega]


private theorem cost_parity_length (ts : List ArmHigherResidualType) :
    ts.length=(ts.filter (fun T => !T.parity)).length+(ts.filter (fun T => T.parity)).length := by
  induction ts with
  | nil => simp
  | cons T ts ih => cases hb : T.parity <;> simp [hb,ih] <;> omega


private theorem cost_target_total (ts : List ArmHigherResidualType) (j : ℕ) :
    (ts.filter (fun T => T.period==j)).length =
      (ts.filter (fun T => !T.parity && (T.period==j))).length+
      (ts.filter (fun T => T.parity && (T.period==j))).length := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    cases hb : T.parity <;> by_cases hj : T.period=j <;> simp [hb,hj,ih] <;> omega


private theorem cost_all_target (ts : List ArmHigherResidualType) (j : ℕ) :
    ts.all (fun T => T.period==j)=decide ((ts.filter (fun T => T.period==j)).length=ts.length) := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    by_cases h : T.period=j
    · simp [h,ih]
    · have hl : (ts.filter (fun T => T.period==j)).length≤ts.length := List.length_filter_le _ _
      simp [h,show (ts.filter (fun T => T.period==j)).length≠ts.length+1 from by omega]


private theorem cost_zip_map (ts : List ArmHigherResidualType)
    (f : ArmHigherResidualType → ℕ) :
    (ts.zipWith (fun T (v : ℕ) => armHigherTypeMass T*(v:ℚ)) (ts.map f)).sum =
      (ts.map (fun T => armHigherTypeMass T*(f T:ℚ))).sum := by
  induction ts with
  | nil => rfl
  | cons T ts ih => simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,ih]

private theorem cost_vector_sym (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (mode : ArmHigherPivotProxyMode) :
    (((armHigherPivotTypes D M u x Q).1.zipWith
      (fun T (v : ℕ) => armHigherTypeMass T*(v:ℚ))
      (armHigherPivotProxyVector D M u x Q mode).1).sum +
    ((armHigherPivotTypes D M u x Q).2.zipWith
      (fun T (v : ℕ) => armHigherTypeMass T*(v:ℚ))
      (armHigherPivotProxyVector D M u x Q mode).2).sum) =
    ((armHigherPivotTypes D M u x Q).1.map
      (fun T => armHigherTypeMass T*(armHigherPivotProxySym D M u x Q mode T:ℚ))).sum := by
  simp only [armHigherPivotProxyVector,cost_zip_map]
  have hf (T : ArmHigherResidualType) :
      proxyReflect (proxyReflect T)=T := proxyReflect_reflect T
  have hc := cost_side_sum D M u x Q (fun T => armHigherTypeMass T*
    (((armHigherPivotProxySym D M u x Q mode (proxyReflect T)+1)/2:ℕ):ℚ))
  change ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
    (((armHigherPivotProxySym D M u x Q mode (proxyReflect (proxyReflect T))+1)/2:ℕ):ℚ))).sum = _ at hc
  simp only [hf] at hc
  rw [←hc]
  apply cost_pair_sum
  intro T _
  have hn : armHigherPivotProxySym D M u x Q mode T / 2 +
      (armHigherPivotProxySym D M u x Q mode T+1)/2 =
      armHigherPivotProxySym D M u x Q mode T := by omega
  exact_mod_cast hn

private theorem cost_sym_shift (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (mode : ArmHigherPivotProxyMode) :
    ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
      (armHigherPivotProxySym D M u x Q mode T:ℚ))).sum =
    ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
      (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) mode T:ℚ))).sum +
      if armHigherOrder D=3 then
        ((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum else 0 := by
  by_cases h : armHigherOrder D=3
  · simp only [armHigherPivotProxySym,if_pos h,Nat.cast_add,Nat.cast_one,mul_add,mul_one,List.sum_map_add]
  · simp only [armHigherPivotProxySym,if_neg h,add_zero]

private theorem cost_rows_coords (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (T : ArmHigherResidualType) (hT : T∈costRows D M u x Q I) : T.cell=I := by
  exact beq_iff_eq.mp (List.mem_filter.mp hT).2

private theorem cost_split (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (f : ArmHigherResidualType → ℚ) :
    ((armHigherPivotTypes D M u x Q).1.map f).sum =
      ((armHigherResidueCells D M u x).map
        (fun I => ((costRows D M u x Q I).map f).sum)).sum := by
  rw [cost_rows_split_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  rw [costRows,cost_filter_cell D M u x Q I hI]

private theorem cost_own_filter (rows : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (b : Bool) :
    proxyCellRows rows I b =
      (rows.filter (fun T => T.cell==I)).filter (fun T => T.parity==b) := by
  simp only [proxyCellRows,List.filter_filter,Bool.and_comm]

private theorem cost_all_parities (ts : List ArmHigherResidualType) (b : Bool)
    (f : ArmHigherResidualType → Bool) :
    ((ts.filter (fun T => T.parity==b)) ++
      (ts.filter (fun T => T.parity==(!b)))).all f = ts.all f := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    cases b <;> cases hp : T.parity <;>
      simpa [hp,List.all_append,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] using
        congrArg (fun z : Bool => f T && z) ih

private theorem cost_nonempty (ts : List ArmHigherResidualType) :
    !ts.isEmpty=decide (0<ts.length) := by cases ts <;> simp

private theorem cost_nonempty_true (ts : List ArmHigherResidualType) :
    (Bool.not ts.isEmpty = true) ↔ 0<ts.length := by
  cases ts <;> simp
private theorem cost_n_false (ts : List ArmHigherResidualType) :
    costN ts false=(ts.filter (fun T => !T.parity)).length := by simp [costN]
private theorem cost_n_true (ts : List ArmHigherResidualType) :
    costN ts true=(ts.filter (fun T => T.parity)).length := by simp [costN]
private theorem cost_q_false (ts : List ArmHigherResidualType) (j : ℕ) :
    costQ ts false j=(ts.filter (fun T => !T.parity && (T.period==j))).length := by simp [costQ]
private theorem cost_q_true (ts : List ArmHigherResidualType) (j : ℕ) :
    costQ ts true j=(ts.filter (fun T => T.parity && (T.period==j))).length := by simp [costQ]

private theorem cost_any_parity (ts : List ArmHigherResidualType) (b : Bool) (j : ℕ) :
    (ts.filter (fun T => T.parity==b)).any (fun T => T.period==j) =
      decide (0<costQ ts b j) := by
  rw [cost_any_target]
  simp only [costQ,List.filter_filter,Bool.and_comm] <;> rfl

private theorem cost_any_non_parity (ts : List ArmHigherResidualType) (b : Bool) (j : ℕ) :
    (ts.filter (fun T => T.parity==b)).any (fun T => T.period != j) =
      decide (costQ ts b j<costN ts b) := by
  rw [cost_any_non_target]
  simp only [costQ,costN,List.filter_filter,Bool.and_comm] <;> rfl

private theorem cost_length (ts : List ArmHigherResidualType) :
    ts.length=costN ts false+costN ts true := by
  simpa only [cost_n_false,cost_n_true] using cost_parity_length ts
private theorem cost_degree_eq (Q : ArmHigherPivotShape) :
    proxyDegreeOne Q=costDegree Q := rfl

private theorem cost_noLow_profile (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (hasHalf sector : Bool)
    (I : ArmHigherResidueCell) (T : ArmHigherResidualType) (hT : T.cell=I) :
    let ts := rows.filter (fun S => S.cell==I)
    let pure := costDegree Q && ts.all (fun S => S.period==1)
    proxySymBase rows Q hasHalf sector .noLow T =
      if T.parity then
        (if pure then 2 else if costN ts true<costN ts false then 4 else 2)
      else (if pure then 2 else if costN ts false≤costN ts true then 4 else 2) := by
  dsimp only
  simp only [proxySymBase,hT,cost_own_filter,cost_all_parities,cost_degree_eq]
  change (if costDegree Q && (rows.filter (fun S => S.cell==I)).all (fun S => S.period==1)
    then 2 else if decide (costN (rows.filter (fun S => S.cell==I)) T.parity <
      costN (rows.filter (fun S => S.cell==I)) (!T.parity)) ||
      (costN (rows.filter (fun S => S.cell==I)) T.parity ==
        costN (rows.filter (fun S => S.cell==I)) (!T.parity) && !T.parity)
      then 4 else 2) = _
  cases hp : costDegree Q && (rows.filter (fun S => S.cell==I)).all (fun S => S.period==1)
  · cases hb : T.parity
    · by_cases hl : costN (rows.filter (fun S => S.cell==I)) false <
          costN (rows.filter (fun S => S.cell==I)) true
      · have hle : costN (rows.filter (fun S => S.cell==I)) false ≤
            costN (rows.filter (fun S => S.cell==I)) true := hl.le
        simp [hb,hp,hl,hle]
      · by_cases he : costN (rows.filter (fun S => S.cell==I)) false =
            costN (rows.filter (fun S => S.cell==I)) true
        · simp [hb,hp,hl,he]
        · have hn : ¬costN (rows.filter (fun S => S.cell==I)) false ≤
              costN (rows.filter (fun S => S.cell==I)) true := by omega
          simp [hb,hp,hl,he,hn]
    · simp [hb,hp]
  · cases T.parity <;> simp [hp]

private theorem cost_halfLow_profile (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (hasHalf sector : Bool)
    (I : ArmHigherResidueCell) (T : ArmHigherResidualType) (hT : T.cell=I) (j : ℕ) :
    let ts := rows.filter (fun S => S.cell==I)
    let n0 := costN ts false
    let n1 := costN ts true
    let q0 := costQ ts false j
    let q1 := costQ ts true j
    let exception := costDegree Q && (j==1)
    let v0 : ℕ := if n0+n1=1 then 1 else if exception && decide (0<q1) then
      (if q1<n1 then 3 else if q0<n0 then 1 else 2) else 3
    let v1 : ℕ := if n0+n1=1 then 1 else if exception && decide (0<q0) then
      (if q0<n0 then 3 else if q1<n1 then 1 else 2) else 3
    proxySymBase rows Q hasHalf sector (.halfLow j) T =
      if T.period=j then (if T.parity then v1 else v0) else 3 := by
  dsimp only
  simp only [proxySymBase,hT,cost_own_filter,cost_degree_eq,
    cost_any_parity,cost_any_non_parity,cost_nonempty]
  by_cases ht : T.period=j
  · cases hb : T.parity <;> cases hd : costDegree Q <;> by_cases hj : j=1 <;>
      simp [proxySymBase,hT,cost_own_filter,cost_any_parity,cost_any_non_parity,
        cost_degree_eq,ht,hb,hd,hj,costN,costQ,Nat.add_comm]
  · simp [proxySymBase,ht]

private theorem cost_zeroLow_profile (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (hasHalf sector chosen : Bool)
    (I : ArmHigherResidueCell) (T : ArmHigherResidualType) (hT : T.cell=I) (j : ℕ) :
    let ts := rows.filter (fun S => S.cell==I)
    let n0 := costN ts false
    let n1 := costN ts true
    let q0 := costQ ts false j
    let q1 := costQ ts true j
    let exception := costDegree Q && (j==1)
    let penalty := hasHalf && (sector != chosen)
    let v0 : ℕ := if 0<q1 then (if exception then 2 else 3)
      else if 0<n1 then 2 else if penalty then 2 else 0
    let v1 : ℕ := if 0<q0 then (if exception then 2 else 3)
      else if 0<n0 then 2 else if penalty then 2 else 0
    proxySymBase rows Q hasHalf sector (.zeroLow j chosen) T =
      if T.period=j then (if T.parity then v1 else v0) else 4 := by
  dsimp only
  simp only [proxySymBase,hT,cost_own_filter,cost_degree_eq,
    cost_any_parity,cost_any_non_parity,cost_nonempty]
  by_cases ht : T.period=j
  · cases hb : T.parity <;> cases hasHalf <;> cases sector <;> cases chosen <;>
      simp [proxySymBase,hT,cost_own_filter,cost_any_parity,cost_nonempty,
        cost_degree_eq,ht,hb,costN,costQ,and_assoc,and_comm,and_left_comm]
    all_goals with_unfolding_all simp_all [cost_nonempty_true]
  · simp [proxySymBase,ht]
private theorem cost_bool_ite (a : Bool) (p : Prop) [Decidable p] (v w : ℚ) :
    (if a && decide p then v else w) = if a=true ∧ p then v else w := by
  cases a <;> by_cases hp : p <;> simp [hp]
private theorem cost_cast_ite (p : Prop) [Decidable p] (a b : ℕ) :
    ((if p then a else b : ℕ):ℚ) = if p then (a:ℚ) else (b:ℚ) := by
  split_ifs <;> rfl
private theorem cost_base_noLow_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) :
    let ts := costRows D M u x Q I
    (ts.map (fun T => armHigherTypeMass T*
      (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) .noLow T:ℚ))).sum =
      3*(ts.map armHigherTypeMass).sum -
      (I.hi-I.lo)*(abs ((costN ts false:ℚ)-(costN ts true:ℚ))/2) -
      (I.hi-I.lo)*(if costDegree Q && ts.all (fun T => T.period==1)
        then ((min (costN ts false) (costN ts true):ℕ):ℚ) else 0) := by
  dsimp only
  let ts := costRows D M u x Q I
  let pure := costDegree Q && ts.all (fun T => T.period==1)
  have hcell : ∀ T∈ts,T.cell=I := fun T hT => cost_rows_coords D M u x Q I T hT
  have hmap :
      (ts.map (fun T => armHigherTypeMass T*
        (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
          (proxySector D M x T) .noLow T:ℚ))) =
      ts.map (fun T => armHigherTypeMass T*
        (if T.parity then (if pure then (2:ℚ) else if costN ts true<costN ts false then 4 else 2)
        else (if pure then 2 else if costN ts false≤costN ts true then 4 else 2))) := by
    apply List.map_congr_left
    intro T hT
    apply congrArg (fun a : ℚ => armHigherTypeMass T*a)
    have h := congrArg (fun n : ℕ => (n:ℚ))
      (cost_noLow_profile (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) I T (hcell T hT))
    simpa only [ts,pure,costRows,cost_cast_ite,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h
  change (ts.map _).sum=_
  rw [hmap]
  have hc := cost_noLow_cell_cost ts I pure hcell
  simp only [cost_n_false,cost_n_true] at *
  convert hc using 1 <;> dsimp only [ts,pure] <;> ring
private theorem cost_base_halfLow_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (j : ℕ)
    (hBalance :
      costN (costRows D M u x Q I) false ≤ costN (costRows D M u x Q I) true+1 ∧
      costN (costRows D M u x Q I) true ≤ costN (costRows D M u x Q I) false+1)
    (hUnique : costQ (costRows D M u x Q I) false j≤1 ∧
      costQ (costRows D M u x Q I) true j≤1) :
    let ts := costRows D M u x Q I
    (ts.map (fun T => armHigherTypeMass T*
      (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) (.halfLow j) T:ℚ))).sum =
      3*(ts.map armHigherTypeMass).sum -
      (I.hi-I.lo)*(if ts.length=1 ∧ 0<costQ ts false j+costQ ts true j then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if costDegree Q=true ∧ j=1 ∧ 0<costQ ts false j ∧
        0<costQ ts true j ∧ ts.length≤3 then (1:ℚ) else 0) := by
  dsimp only
  let ts := costRows D M u x Q I
  let exception := costDegree Q && (j==1)
  let v0 : ℚ := if costN ts false+costN ts true=1 then 1
    else if exception && decide (0<costQ ts true j) then
      (if costQ ts true j<costN ts true then 3
        else if costQ ts false j<costN ts false then 1 else 2) else 3
  let v1 : ℚ := if costN ts false+costN ts true=1 then 1
    else if exception && decide (0<costQ ts false j) then
      (if costQ ts false j<costN ts false then 3
        else if costQ ts true j<costN ts true then 1 else 2) else 3
  have hcell : ∀ T∈ts,T.cell=I := fun T hT => cost_rows_coords D M u x Q I T hT
  have hmap :
      (ts.map (fun T => armHigherTypeMass T*
        (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
          (proxySector D M x T) (.halfLow j) T:ℚ))) =
      ts.map (fun T => armHigherTypeMass T*
        (if T.period=j then (if T.parity then v1 else v0) else 3)) := by
    apply List.map_congr_left
    intro T hT
    apply congrArg (fun a : ℚ => armHigherTypeMass T*a)
    have h := congrArg (fun n : ℕ => (n:ℚ))
      (cost_halfLow_profile (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) I T (hcell T hT) j)
    simpa only [ts,v0,v1,exception,costRows,cost_cast_ite,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using h
  change (ts.map _).sum=_
  rw [hmap]
  have hc := cost_halfLow_cell_cost ts I j exception hcell
    (by simpa only [cost_q_false] using hUnique.1)
    (by simpa only [cost_q_true] using hUnique.2)
    (by simpa only [cost_n_false,cost_n_true] using hBalance.1)
    (by simpa only [cost_n_false,cost_n_true] using hBalance.2)
  simp only [←cost_n_false,←cost_n_true,←cost_q_false,←cost_q_true] at hc
  dsimp only [v0,v1]
  rw [←cost_length ts] at hc ⊢
  simp only [ts,exception,costRows,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at hc ⊢
  convert hc using 1
  all_goals
    with_unfolding_all
      first | rfl | (split_ifs <;> simp_all <;> split_ifs <;> ring)

private theorem cost_base_zeroLow_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (j : ℕ) (chosen : Bool)
    (hBalance :
      costN (costRows D M u x Q I) false ≤ costN (costRows D M u x Q I) true+1 ∧
      costN (costRows D M u x Q I) true ≤ costN (costRows D M u x Q I) false+1)
    (hUnique : costQ (costRows D M u x Q I) false j≤1 ∧
      costQ (costRows D M u x Q I) true j≤1) :
    let ts := costRows D M u x Q I
    let penalty := D.shifts.contains (1/2) && (costSector D M x I != chosen)
    (ts.map (fun T => armHigherTypeMass T*
      (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) (.zeroLow j chosen) T:ℚ))).sum =
      4*(ts.map armHigherTypeMass).sum -
      (I.hi-I.lo)*(if 0<costQ ts false j+costQ ts true j then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if ts.length=1 ∧ 0<costQ ts false j+costQ ts true j then (1:ℚ) else 0) +
      (I.hi-I.lo)*(if penalty && decide
        (ts.length=1 ∧ 0<costQ ts false j+costQ ts true j) then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if costDegree Q=true ∧ j=1 ∧ 0<costQ ts false j ∧
        0<costQ ts true j then (1:ℚ) else 0) := by
  dsimp only
  let ts := costRows D M u x Q I
  let exception := costDegree Q && (j==1)
  let penalty := D.shifts.contains (1/2) && (costSector D M x I != chosen)
  let v0 : ℚ := if 0<costQ ts true j then (if exception then 2 else 3)
    else if 0<costN ts true then 2 else if penalty then 2 else 0
  let v1 : ℚ := if 0<costQ ts false j then (if exception then 2 else 3)
    else if 0<costN ts false then 2 else if penalty then 2 else 0
  have hcell : ∀ T∈ts,T.cell=I := fun T hT => cost_rows_coords D M u x Q I T hT
  have hmap :
      (ts.map (fun T => armHigherTypeMass T*
        (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
          (proxySector D M x T) (.zeroLow j chosen) T:ℚ))) =
      ts.map (fun T => armHigherTypeMass T*
        (if T.period=j then (if T.parity then v1 else v0) else 4)) := by
    apply List.map_congr_left
    intro T hT
    apply congrArg (fun a : ℚ => armHigherTypeMass T*a)
    have hs : proxySector D M x T=costSector D M x I := by
      simp only [proxySector,proxyHasHalf,costSector,hcell T hT]
    have h := congrArg (fun n : ℕ => (n:ℚ))
      (cost_zeroLow_profile (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) chosen I T (hcell T hT) j)
    simpa only [ts,v0,v1,exception,penalty,costRows,cost_cast_ite,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hs,proxyHasHalf] using h
  change (ts.map _).sum=_
  rw [hmap]
  have hc := cost_zeroLow_cell_cost ts I j penalty exception hcell
    (by simpa only [cost_q_false] using hUnique.1)
    (by simpa only [cost_q_true] using hUnique.2)
    (by simpa only [cost_n_false,cost_n_true] using hBalance.1)
    (by simpa only [cost_n_false,cost_n_true] using hBalance.2)
  simp only [←cost_n_false,←cost_n_true,←cost_q_false,←cost_q_true] at hc
  dsimp only [v0,v1]
  rw [←cost_length ts] at hc
  simp only [cost_bool_ite] at hc ⊢
  simp only [ts,exception,penalty,costRows,Bool.and_eq_true,beq_iff_eq,and_assoc] at hc ⊢
  convert hc using 1 <;> with_unfolding_all rfl

private theorem cost_sum_sub {α : Type} (xs : List α) (f g : α → ℚ) :
    (xs.map (fun a => f a-g a)).sum=(xs.map f).sum-(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
private theorem cost_sum_add {α : Type} (xs : List α) (f g : α → ℚ) :
    (xs.map (fun a => f a+g a)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
private theorem cost_sum_left {α : Type} (xs : List α) (f : α → ℚ) (a : ℚ) :
    (xs.map (fun t => a*f t)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem cost_width_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (f g : ArmHigherResidueCell → ℚ)
    (h : ∀ I∈armHigherResidueCells D M u x,f I=g I) :
    costWidth D M u x f=costWidth D M u x g := by
  unfold costWidth
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  rw [h I hI]
private theorem cost_width_add (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (f g : ArmHigherResidueCell → ℚ) :
    costWidth D M u x (fun I => f I+g I)=costWidth D M u x f+costWidth D M u x g := by
  unfold costWidth
  simp_rw [mul_add]
  exact cost_sum_add _ _ _
private theorem cost_width_zero (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) : costWidth D M u x (fun _ => 0)=0 := by
  simp [costWidth]

section WidthAssembly
variable {D : TranslatedArmDesign} {M : TranslatedArmMode}
  {u : ℕ} {x : ℚ} {Q : ArmHigherPivotShape}
  {mass imbalance pure : ℚ} {solo : ℕ → Bool → ℚ}
  {presence exceptional exceptionalSmall : ℕ → ℚ}

private theorem cost_solo_total
    (hW : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall) (j : ℕ) :
    costWidth D M u x (fun I =>
      if (costRows D M u x Q I).length=1 ∧
        0<costQ (costRows D M u x Q I) false j+
          costQ (costRows D M u x Q I) true j then (1:ℚ) else 0) =
      solo j false+solo j true := by
  rw [←hW.solo_eq j false,←hW.solo_eq j true,←cost_width_add]
  apply cost_width_congr
  intro I _
  cases hs : costSector D M x I <;> simp [hs]

private theorem cost_penalty_total
    (hW : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall) (j : ℕ) (chosen : Bool) :
    costWidth D M u x (fun I =>
      if (D.shifts.contains (1/2) && (costSector D M x I != chosen)) &&
        decide ((costRows D M u x Q I).length=1 ∧
          0<costQ (costRows D M u x Q I) false j+
            costQ (costRows D M u x Q I) true j) then (1:ℚ) else 0) =
      if D.shifts.contains (1/2) then solo j (!chosen) else 0 := by
  cases hh : D.shifts.contains (1/2)
  · simp only [hh,Bool.false_and,ite_false]
    exact cost_width_zero D M u x
  · simp only [hh,ite_true]
    rw [←hW.solo_eq j (!chosen)]
    apply cost_width_congr
    intro I _
    cases chosen <;> cases hs : costSector D M x I <;>
      simp [hs,and_assoc,and_comm,and_left_comm]

private theorem cost_mass_cells
    (hW : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall) :
    ((armHigherResidueCells D M u x).map
      (fun I => ((costRows D M u x Q I).map armHigherTypeMass).sum)).sum = mass :=
  (cost_split D M u x Q armHigherTypeMass).symm.trans hW.mass_eq

private theorem cost_base_noLow
    (hW : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall) :
    ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
      (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) .noLow T:ℚ))).sum = 3*mass-imbalance-pure := by
  rw [cost_split]
  simp_rw [cost_base_noLow_cell]
  rw [cost_sum_sub,cost_sum_sub,cost_sum_left]
  change 3*((armHigherResidueCells D M u x).map
    (fun I => ((costRows D M u x Q I).map armHigherTypeMass).sum)).sum -
    costWidth D M u x (fun I => abs ((costN (costRows D M u x Q I) false:ℚ)-
      (costN (costRows D M u x Q I) true:ℚ))/2) -
    costWidth D M u x (fun I =>
      if costDegree Q && (costRows D M u x Q I).all (fun T => T.period==1) then
        ((min (costN (costRows D M u x Q I) false)
          (costN (costRows D M u x Q I) true):ℕ):ℚ) else 0)=_
  rw [cost_mass_cells hW,hW.imbalance_eq,hW.pure_eq]

end WidthAssembly

section FinalCostAssembly
variable {D : TranslatedArmDesign} {M : TranslatedArmMode}
  {u : ℕ} {x : ℚ} {Q : ArmHigherPivotShape}
  {mass imbalance pure : ℚ} {solo : ℕ → Bool → ℚ}
  {presence exceptional exceptionalSmall : ℕ → ℚ}

private theorem cost_base_halfLow
    (hW : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall)
    (hB : ∀ I∈armHigherResidueCells D M u x,
      costN (costRows D M u x Q I) false≤costN (costRows D M u x Q I) true+1 ∧
      costN (costRows D M u x Q I) true≤costN (costRows D M u x Q I) false+1)
    (hU : ∀ I∈armHigherResidueCells D M u x,∀ b j,costQ (costRows D M u x Q I) b j≤1)
    (j : ℕ) :
    ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
      (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) (.halfLow j) T:ℚ))).sum =
      3*mass-(solo j false+solo j true)-exceptionalSmall j := by
  rw [cost_split]
  have he : (armHigherResidueCells D M u x).map (fun I =>
      ((costRows D M u x Q I).map (fun T => armHigherTypeMass T*
        (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
          (proxySector D M x T) (.halfLow j) T:ℚ))).sum) =
    (armHigherResidueCells D M u x).map (fun I =>
      3*((costRows D M u x Q I).map armHigherTypeMass).sum -
      (I.hi-I.lo)*(if (costRows D M u x Q I).length=1 ∧
        0<costQ (costRows D M u x Q I) false j+costQ (costRows D M u x Q I) true j
        then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if costDegree Q=true ∧ j=1 ∧
        0<costQ (costRows D M u x Q I) false j ∧
        0<costQ (costRows D M u x Q I) true j ∧
        (costRows D M u x Q I).length≤3 then (1:ℚ) else 0)) := by
    apply List.map_congr_left
    intro I hI
    exact cost_base_halfLow_cell D M u x Q I j (hB I hI)
      ⟨hU I hI false j,hU I hI true j⟩
  rw [he,cost_sum_sub,cost_sum_sub,cost_sum_left]
  change 3*((armHigherResidueCells D M u x).map
    (fun I => ((costRows D M u x Q I).map armHigherTypeMass).sum)).sum -
    costWidth D M u x (fun I =>
      if (costRows D M u x Q I).length=1 ∧
        0<costQ (costRows D M u x Q I) false j+costQ (costRows D M u x Q I) true j
        then (1:ℚ) else 0) -
    costWidth D M u x (fun I => if costDegree Q=true ∧ j=1 ∧
      0<costQ (costRows D M u x Q I) false j ∧
      0<costQ (costRows D M u x Q I) true j ∧
      (costRows D M u x Q I).length≤3 then (1:ℚ) else 0)=_
  rw [cost_mass_cells hW,cost_solo_total hW j,hW.exceptionalSmall_eq j]

private theorem cost_base_zeroLow
    (hW : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall)
    (hB : ∀ I∈armHigherResidueCells D M u x,
      costN (costRows D M u x Q I) false≤costN (costRows D M u x Q I) true+1 ∧
      costN (costRows D M u x Q I) true≤costN (costRows D M u x Q I) false+1)
    (hU : ∀ I∈armHigherResidueCells D M u x,∀ b j,costQ (costRows D M u x Q I) b j≤1)
    (j : ℕ) (chosen : Bool) :
    ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
      (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) (.zeroLow j chosen) T:ℚ))).sum =
      4*mass-presence j-(solo j false+solo j true)+
        (if D.shifts.contains (1/2) then solo j (!chosen) else 0)-exceptional j := by
  rw [cost_split]
  have he : (armHigherResidueCells D M u x).map (fun I =>
      ((costRows D M u x Q I).map (fun T => armHigherTypeMass T*
        (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
          (proxySector D M x T) (.zeroLow j chosen) T:ℚ))).sum) =
    (armHigherResidueCells D M u x).map (fun I =>
      4*((costRows D M u x Q I).map armHigherTypeMass).sum -
      (I.hi-I.lo)*(if 0<costQ (costRows D M u x Q I) false j+
        costQ (costRows D M u x Q I) true j then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if (costRows D M u x Q I).length=1 ∧
        0<costQ (costRows D M u x Q I) false j+costQ (costRows D M u x Q I) true j
        then (1:ℚ) else 0) +
      (I.hi-I.lo)*(if (D.shifts.contains (1/2) && (costSector D M x I != chosen)) &&
        decide ((costRows D M u x Q I).length=1 ∧
          0<costQ (costRows D M u x Q I) false j+costQ (costRows D M u x Q I) true j)
        then (1:ℚ) else 0) -
      (I.hi-I.lo)*(if costDegree Q=true ∧ j=1 ∧
        0<costQ (costRows D M u x Q I) false j ∧
        0<costQ (costRows D M u x Q I) true j then (1:ℚ) else 0)) := by
    apply List.map_congr_left
    intro I hI
    exact cost_base_zeroLow_cell D M u x Q I j chosen (hB I hI)
      ⟨hU I hI false j,hU I hI true j⟩
  rw [he,cost_sum_sub,cost_sum_add,cost_sum_sub,cost_sum_sub,cost_sum_left]
  change 4*((armHigherResidueCells D M u x).map
    (fun I => ((costRows D M u x Q I).map armHigherTypeMass).sum)).sum -
    costWidth D M u x (fun I =>
      if 0<costQ (costRows D M u x Q I) false j+costQ (costRows D M u x Q I) true j
        then (1:ℚ) else 0) -
    costWidth D M u x (fun I =>
      if (costRows D M u x Q I).length=1 ∧
        0<costQ (costRows D M u x Q I) false j+costQ (costRows D M u x Q I) true j
        then (1:ℚ) else 0) +
    costWidth D M u x (fun I =>
      if (D.shifts.contains (1/2) && (costSector D M x I != chosen)) &&
        decide ((costRows D M u x Q I).length=1 ∧
          0<costQ (costRows D M u x Q I) false j+costQ (costRows D M u x Q I) true j)
        then (1:ℚ) else 0) -
    costWidth D M u x (fun I => if costDegree Q=true ∧ j=1 ∧
      0<costQ (costRows D M u x Q I) false j ∧
      0<costQ (costRows D M u x Q I) true j then (1:ℚ) else 0)=_
  rw [cost_mass_cells hW,hW.presence_eq j,cost_solo_total hW j,
    cost_penalty_total hW j chosen,hW.exceptional_eq j]

end FinalCostAssembly
theorem armHigherProxy_mode_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (mass imbalance pure : ℚ) (solo : ℕ → Bool → ℚ)
    (presence exceptional exceptionalSmall : ℕ → ℚ)
    (hWidths : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall)
    (hBalance : ∀ I ∈ armHigherResidueCells D M u x,
      costN (costRows D M u x Q I) false ≤ costN (costRows D M u x Q I) true + 1 ∧
      costN (costRows D M u x Q I) true ≤ costN (costRows D M u x Q I) false + 1)
    (hUnique : ∀ I ∈ armHigherResidueCells D M u x, ∀ b j,
      costQ (costRows D M u x Q I) b j ≤ 1)
    (mode : ArmHigherPivotProxyMode) :
    (((armHigherPivotTypes D M u x Q).1.zipWith
      (fun T (v : ℕ) => armHigherTypeMass T * (v : ℚ))
      (armHigherPivotProxyVector D M u x Q mode).1).sum +
    ((armHigherPivotTypes D M u x Q).2.zipWith
      (fun T (v : ℕ) => armHigherTypeMass T * (v : ℚ))
      (armHigherPivotProxyVector D M u x Q mode).2).sum) =
    (3 + if armHigherOrder D = 3 then 1 else 0) * mass -
      armHigherProxyModeGain (D.shifts.contains (1/2)) mass imbalance pure
        solo presence exceptional exceptionalSmall mode := by
  rw [cost_vector_sym,cost_sym_shift]
  cases mode with
  | noLow =>
    rw [cost_base_noLow hWidths,hWidths.mass_eq]
    simp only [armHigherProxyModeGain]
    split_ifs <;> ring
  | halfLow j =>
    rw [cost_base_halfLow hWidths hBalance hUnique j,hWidths.mass_eq]
    simp only [armHigherProxyModeGain]
    split_ifs <;> ring
  | zeroLow j chosen =>
    rw [cost_base_zeroLow hWidths hBalance hUnique j chosen,hWidths.mass_eq]
    simp only [armHigherProxyModeGain]
    split_ifs <;> ring
theorem armHigherProxy_mode_charge (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (mass imbalance pure : ℚ) (solo : ℕ → Bool → ℚ)
    (presence exceptional exceptionalSmall : ℕ → ℚ)
    (hWidths : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall)
    (hBalance : ∀ I ∈ armHigherResidueCells D M u x,
      costN (costRows D M u x Q I) false ≤ costN (costRows D M u x Q I) true + 1 ∧
      costN (costRows D M u x Q I) true ≤ costN (costRows D M u x Q I) false + 1)
    (hUnique : ∀ I ∈ armHigherResidueCells D M u x, ∀ b j,
      costQ (costRows D M u x Q I) b j ≤ 1)
    (hOrder : armHigherOrder D = 2 ∨ armHigherOrder D = 3)
    (mode : ArmHigherPivotProxyMode) :
    armHigherPivotCharge D M u x Q
      (armHigherPivotProxyVector D M u x Q mode).1
      (armHigherPivotProxyVector D M u x Q mode).2 =
      max 0 (((armHigherOrder D : ℚ)+1) * (1+armModeRankSuffix M) -
        armHigherProxyModeGain (D.shifts.contains (1/2)) mass imbalance pure
          solo presence exceptional exceptionalSmall mode) := by
  simp only [armHigherPivotCharge,bind_pure_comp,List.map_eq_map,List.zipWith_map_right]
  rw [add_assoc,armHigherProxy_mode_cost D M u x Q mass imbalance pure solo
    presence exceptional exceptionalSmall hWidths hBalance hUnique mode,hWidths.mass_eq]
  apply congrArg (max (0:ℚ))
  rcases hOrder with h | h <;> norm_num [h] <;> ring

#print axioms armHigherProxy_mode_cost
#print axioms armHigherProxy_mode_charge

end CatalanCore.Uniform.Content.Generic.UR













