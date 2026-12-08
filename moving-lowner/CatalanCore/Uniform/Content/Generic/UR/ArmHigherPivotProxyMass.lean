module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxyCost
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxyCost

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCharge
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCharge
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxy
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxy

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL

/-- Proof-only transport of arbitrary weights, using the committed residual flip
(ArmHigherFoldCharge:582). -/
private theorem proxyMass_side_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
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

private theorem proxyMass_pair_sum (ts : List ArmHigherResidualType)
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

/-- The parity reflection converts integer row/column assignments into their
pointwise symmetric profile. P1 supplies the coordinate profile, not a mass sum. -/
theorem armHigherProxy_reflected_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (row col : ArmHigherResidualType → ℕ) (profile : ArmHigherResidualType → ℚ)
    (hprofile : ∀ T ∈ (armHigherPivotTypes D M u x Q).1,
      (row T : ℚ) + (col {T with parity := !T.parity} : ℚ) = profile T) :
    (((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T * (row T : ℚ))).sum +
      ((armHigherPivotTypes D M u x Q).2.map (fun T => armHigherTypeMass T * (col T : ℚ))).sum) =
      ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T * profile T)).sum := by
  have hc := proxyMass_side_sum D M u x Q (fun T => armHigherTypeMass T*(col T:ℚ))
  change ((armHigherPivotTypes D M u x Q).1.map
    (fun T => armHigherTypeMass T*(col {T with parity := !T.parity}:ℚ))).sum = _ at hc
  rw [← hc]
  exact proxyMass_pair_sum _ (fun T => (row T:ℚ))
    (fun T => (col {T with parity := !T.parity}:ℚ)) profile hprofile

/-- Nat arithmetic behind the prefix/fold six-range census. -/
private theorem proxyMass_prefix_count (A C D K L : ℕ)
    (hCK : C≤K) (hCD : C≤D) (hshape : L=0 ∨ K≤D) :
    2*A + (min K D-C) + (D-max C (K+L)) + 2*(K-D) + (K+L-max K D) =
      2*A + (K-C) + (D-(K+L)) + ((K+L)-D) := by
  omega

/-- All three endpoint orders for the fixed two-period first probe. -/
private theorem proxyMass_degreeOne_count (A C D : ℕ) (hCD : C≤D) :
    2*A + 2*(C-2) + (min 2 D-C) + (D-max C 2) + 2*(2-D) =
      2*A + (2-C) + (C-2) + (D-2) + (2-D) := by
  omega

private theorem proxyMass_ceil_period (t y x : ℚ) (hx : 0<x) (j : ℕ) :
    ⌈(t-y)/x⌉₊≤j ↔ t≤(j:ℚ)*x+y := by
  rw [Nat.ceil_le,div_le_iff₀ hx]
  constructor <;> intro h <;> linarith

private theorem proxyMass_floor_ceil_half (n : ℕ) : n/2+(n+1)/2=n := by
  omega
private theorem proxyMass_charge_of_maps (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (row col : ArmHigherResidualType → ℕ) (profile : ArmHigherResidualType → ℚ)
    (hprofile : ∀ T ∈ (armHigherPivotTypes D M u x Q).1,
      (row T : ℚ) + (col {T with parity := !T.parity} : ℚ) = profile T) :
    armHigherPivotCharge D M u x Q
      ((armHigherPivotTypes D M u x Q).1.map row)
      ((armHigherPivotTypes D M u x Q).2.map col) =
    max 0 (((armHigherOrder D : ℚ)+1) *
      (1+armModeRankSuffix M-((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum) +
      ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*profile T)).sum) := by
  simp only [armHigherPivotCharge,bind_pure_comp]
  rw [foldChargeMapCost,foldChargeMapCost]
  rw [add_assoc,armHigherProxy_reflected_cost D M u x Q row col profile hprofile]

/-- P1's floor/ceiling vectors have exactly their doubled symmetric mass.
This is an unconditional identity on the actual positional vectors. -/
theorem armHigherProxy_rounding_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (sym : ArmHigherResidualType → ℕ) :
    armHigherPivotCharge D M u x Q
      ((armHigherPivotTypes D M u x Q).1.map (fun T => sym T / 2))
      ((armHigherPivotTypes D M u x Q).2.map
        (fun T => (sym {T with parity := !T.parity}+1)/2)) =
    max 0 (((armHigherOrder D : ℚ)+1) *
      (1+armModeRankSuffix M-((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum) +
      ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*(sym T:ℚ))).sum) := by
  apply proxyMass_charge_of_maps
  intro T _
  have hf : { {T with parity := !T.parity} with parity := !(!T.parity)}=T := by
    cases T
    simp
  have h := congrArg (fun n : ℕ => (n:ℚ)) (proxyMass_floor_ceil_half (sym T))
  simpa only [hf,Nat.cast_add] using h

private theorem proxyMass_ceil_point (t x y : ℚ) (ht : 0≤t) (hx : 0<x)
    (hy0 : 0≤y) (hyx : y<x) :
    (⌈(t-y)/x⌉₊:ℚ) = (⌊t/x⌋:ℚ) +
      if y<armHigherResidue x t then 1 else 0 := by
  let r := armHigherResidue x t
  have hr := armHigherResidue_bounds hx t
  have he : t=(⌊t/x⌋:ℚ)*x+r := by
    dsimp [r,armHigherResidue]
    ring
  have ha : -1<(t-y)/x := (lt_div_iff₀ hx).mpr (by linarith)
  have hc : (⌈(t-y)/x⌉₊:ℚ) = ((⌈(t-y)/x⌉:ℤ):ℚ) := by
    exact_mod_cast (Int.natCast_ceil_eq_ceil_of_neg_one_lt ha)
  rw [hc]
  by_cases h : y<r
  · have hceil : ⌈(t-y)/x⌉ = ⌊t/x⌋+1 := by
      apply Int.ceil_eq_iff.mpr
      constructor
      · push_cast
        apply (lt_div_iff₀ hx).mpr
        nlinarith [he]
      · push_cast
        apply (div_le_iff₀ hx).mpr
        nlinarith [he,hr.2]
    rw [hceil]
    simp only [Int.cast_add,Int.cast_one,show y<armHigherResidue x t from h,ite_true]
  · have hceil : ⌈(t-y)/x⌉ = ⌊t/x⌋ := by
      apply Int.ceil_eq_iff.mpr
      constructor
      · apply (lt_div_iff₀ hx).mpr
        nlinarith [he,hr.1]
      · apply (div_le_iff₀ hx).mpr
        have hle : r≤y := le_of_not_gt h
        nlinarith [he]
    rw [hceil]
    simp only [show ¬y<armHigherResidue x t from h,ite_false,add_zero]

private theorem proxyMass_cell_indicator (I : ArmHigherResidueCell) (r : ℚ)
    (hlo : 0≤I.lo) (hlt : I.lo<I.hi) (hcut : r≤I.lo ∨ I.hi≤r) :
    (I.hi-I.lo)*(if armHigherCellMid I<r then (1:ℚ) else 0) =
      armHigherClipWidth I 0 r := by
  rcases hcut with h | h
  · have hm : ¬armHigherCellMid I<r := by unfold armHigherCellMid; linarith
    simp only [if_neg hm,mul_zero,armHigherClipWidth,max_eq_left hlo,
      min_eq_right (h.trans hlt.le),max_eq_left (sub_nonpos.mpr h)]
  · have hm : armHigherCellMid I<r := by unfold armHigherCellMid; linarith
    simp only [if_pos hm,mul_one,armHigherClipWidth,max_eq_left hlo,
      min_eq_left h,max_eq_right (sub_nonneg.mpr hlt.le)]

private theorem proxyMass_width_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hx : 0<x) :
    ((armHigherResidueCells D M u x).map (fun I => I.hi-I.lo)).sum=x := by
  have h := armHigherResidueCells_clip_sum D M u x 0 x hx
  have he : (armHigherResidueCells D M u x).map (fun I => armHigherClipWidth I 0 x) =
      (armHigherResidueCells D M u x).map (fun I => I.hi-I.lo) := by
    apply List.map_congr_left
    intro I hI
    obtain ⟨hlo,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
    simp only [armHigherClipWidth,min_eq_left hhi,max_eq_left hlo,
      max_eq_right (sub_nonneg.mpr hlt.le)]
  rw [he] at h
  simpa only [min_self,max_self,sub_zero,max_eq_right hx.le] using h

private theorem proxyMass_sum_linear (Is : List ArmHigherResidueCell)
    (a : ℚ) (f : ArmHigherResidueCell → ℚ) :
    (Is.map (fun I => (I.hi-I.lo)*a+f I)).sum =
      (Is.map (fun I => I.hi-I.lo)).sum*a+(Is.map f).sum := by
  induction Is with
  | nil => simp
  | cons I Is ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- A listed physical endpoint's ceiling count integrates to that endpoint.
The auxiliary cut hypothesis is discharged for g,c,d by their literal cut list. -/
private theorem proxyMass_ceil_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (t x : ℚ) (ht : 0≤t) (hx : 0<x)
    (hcut : armHigherResidue x t=0 ∨ armHigherResidue x t∈armHigherResidueCuts D M x) :
    ((armHigherResidueCells D M u x).map (fun I =>
      (I.hi-I.lo)*(⌈(t-armHigherCellMid I)/x⌉₊:ℚ))).sum=t := by
  have he : (armHigherResidueCells D M u x).map (fun I =>
      (I.hi-I.lo)*(⌈(t-armHigherCellMid I)/x⌉₊:ℚ)) =
      (armHigherResidueCells D M u x).map (fun I =>
        (I.hi-I.lo)*(⌊t/x⌋:ℚ)+armHigherClipWidth I 0 (armHigherResidue x t)) := by
    apply List.map_congr_left
    intro I hI
    obtain ⟨hlo,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
    have hm0 : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
    have hmx : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
    have hn : armHigherResidue x t≤I.lo ∨ I.hi≤armHigherResidue x t := by
      rcases hcut with hz | hc
      · exact Or.inl (hz.symm ▸ hlo)
      · exact armHigherResidueCells_no_cut D M u hx hI hc
    rw [proxyMass_ceil_point t x (armHigherCellMid I) ht hx hm0 hmx,mul_add,
      proxyMass_cell_indicator I _ hlo hlt hn]
  rw [he,proxyMass_sum_linear,proxyMass_width_sum D M u x hx,
    armHigherResidueCells_clip_sum D M u x 0 (armHigherResidue x t) hx]
  have hr := armHigherResidue_bounds hx t
  rw [min_eq_right hr.2.le,max_self,sub_zero,max_eq_right hr.1]
  unfold armHigherResidue
  ring

private theorem proxyMass_sum_sub {α : Type} (ts : List α) (f g : α → ℚ) :
    (ts.map (fun a => f a-g a)).sum = (ts.map f).sum-(ts.map g).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem proxyMass_sum_mul {α : Type} (ts : List α) (f : α → ℚ) (a : ℚ) :
    (ts.map (fun t => f t*a)).sum = (ts.map f).sum*a := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem proxyMass_ceil_ge (t x y : ℚ) (K : ℕ) (hx : 0<x)
    (hyx : y<x) (hK : (K:ℚ)*x≤t) : K≤⌈(t-y)/x⌉₊ := by
  cases K with
  | zero => omega
  | succ k =>
    apply Nat.add_one_le_ceil_iff.mpr
    apply (lt_div_iff₀ hx).mpr
    push_cast at hK
    nlinarith

/-- The ceiling deviations from a fixed integer have one common sign across
one residue period, so the absolute value commutes with exact integration. -/
private theorem proxyMass_abs_ceil_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u K : ℕ) (t x : ℚ) (ht : 0≤t) (hx : 0<x)
    (hcut : armHigherResidue x t=0 ∨ armHigherResidue x t∈armHigherResidueCuts D M x) :
    ((armHigherResidueCells D M u x).map (fun I =>
      (I.hi-I.lo)*abs ((⌈(t-armHigherCellMid I)/x⌉₊:ℚ)-(K:ℚ)))).sum =
        abs (t-(K:ℚ)*x) := by
  have hc := proxyMass_ceil_sum D M u t x ht hx hcut
  have hw := proxyMass_width_sum D M u x hx
  by_cases h : t≤(K:ℚ)*x
  · have he : (armHigherResidueCells D M u x).map (fun I =>
        (I.hi-I.lo)*abs ((⌈(t-armHigherCellMid I)/x⌉₊:ℚ)-(K:ℚ))) =
        (armHigherResidueCells D M u x).map (fun I =>
          (I.hi-I.lo)*(K:ℚ) - (I.hi-I.lo)*(⌈(t-armHigherCellMid I)/x⌉₊:ℚ)) := by
      apply List.map_congr_left
      intro I hI
      obtain ⟨hlo,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
      have hm : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
      have hk : ⌈(t-armHigherCellMid I)/x⌉₊≤K :=
        (proxyMass_ceil_period t (armHigherCellMid I) x hx K).mpr (by linarith)
      have hkq : (⌈(t-armHigherCellMid I)/x⌉₊:ℚ)≤(K:ℚ) := by exact_mod_cast hk
      rw [abs_of_nonpos (sub_nonpos.mpr hkq)]
      ring
    rw [he,proxyMass_sum_sub,proxyMass_sum_mul,hw,hc,
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have hge : (K:ℚ)*x≤t := (le_of_not_ge h)
    have he : (armHigherResidueCells D M u x).map (fun I =>
        (I.hi-I.lo)*abs ((⌈(t-armHigherCellMid I)/x⌉₊:ℚ)-(K:ℚ))) =
        (armHigherResidueCells D M u x).map (fun I =>
          (I.hi-I.lo)*(⌈(t-armHigherCellMid I)/x⌉₊:ℚ) - (I.hi-I.lo)*(K:ℚ)) := by
      apply List.map_congr_left
      intro I hI
      obtain ⟨hlo,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
      have hm : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
      have hk := proxyMass_ceil_ge t x (armHigherCellMid I) K hx hm hge
      have hkq : (K:ℚ)≤(⌈(t-armHigherCellMid I)/x⌉₊:ℚ) := by exact_mod_cast hk
      rw [abs_of_nonneg (sub_nonneg.mpr hkq)]
      ring
    rw [he,proxyMass_sum_sub,proxyMass_sum_mul,hw,hc,
      abs_of_nonneg (sub_nonneg.mpr hge)]
    ring

private theorem proxyMass_range_interval (n lo hi : ℕ) :
    ((List.range n).map (fun j => if lo≤j ∧ j<hi then 1 else 0)).sum = min n hi-lo := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    split_ifs <;> omega

private theorem proxyMass_nat_sum_mul {α : Type} (ts : List α) (f : α → ℕ) (a : ℕ) :
    (ts.map (fun t => a*f t)).sum = a*(ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- Six ranges, first as pointwise indicator algebra and then as interval lengths.
Separating these steps avoids a large min/max arithmetic case expansion. -/
private theorem proxyMass_range_census (A C D K L n : ℕ)
    (hAC : A≤C) (hCD : C≤D) (hAK : A≤K) (hshape : L=0 ∨ C≤K) :
    ((List.range n).map (fun j =>
      if j<K then (if A≤j ∧ j<C then 0 else if C≤j ∧ j<D then 1 else 2)
      else if j<K+L then (if A≤j ∧ j<C then 1 else if C≤j ∧ j<D then 0 else 1)
      else (if A≤j ∧ j<C then 2 else if C≤j ∧ j<D then 1 else 0))).sum =
    2*min n A + 2*(min n C-K) + (min n (min K D)-C) +
      (min n D-max C (K+L)) + 2*(min n K-D) + (min n (K+L)-max K D) := by
  have he (j : ℕ) :
      (if j<K then (if A≤j ∧ j<C then 0 else if C≤j ∧ j<D then 1 else 2)
      else if j<K+L then (if A≤j ∧ j<C then 1 else if C≤j ∧ j<D then 0 else 1)
      else (if A≤j ∧ j<C then 2 else if C≤j ∧ j<D then 1 else 0)) =
      2*(if 0≤j ∧ j<A then 1 else 0) + 2*(if K≤j ∧ j<C then 1 else 0) +
      (if C≤j ∧ j<min K D then 1 else 0) +
      (if max C (K+L)≤j ∧ j<D then 1 else 0) +
      2*(if D≤j ∧ j<K then 1 else 0) +
      (if max K D≤j ∧ j<K+L then 1 else 0) := by
    simp only [lt_min_iff,max_le_iff,←not_lt]
    by_cases ha : j<A <;> by_cases hc : j<C <;> by_cases hd : j<D <;>
      by_cases hk : j<K <;> by_cases hl : j<K+L <;>
      simp [ha,hc,hd,hk,hl] <;> omega
  simp_rw [he]
  simp only [List.sum_map_add,proxyMass_nat_sum_mul,proxyMass_range_interval,Nat.sub_zero]

private theorem proxyMass_ceil_mono (a b y x : ℚ) (hx : 0<x) (hab : a≤b) :
    ⌈(a-y)/x⌉₊≤⌈(b-y)/x⌉₊ := by
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right (by linarith) hx.le

private theorem proxyMass_ceil_bound (t y x : ℚ) (hx : 0<x) (hy : 0≤y) :
    ⌈(t-y)/x⌉₊≤⌊t/x⌋₊+1 := by
  apply (proxyMass_ceil_period t y x hx _).mpr
  have h := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (t/x))
  push_cast
  linarith

private theorem proxyMass_factor_ceil (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (hx : 0<x) (j : ℕ) :
    let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
    let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
    let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
    let K := Q.principalPeriods
    let L := Q.alternatingPeriods
    foldChargeRowFactor M x Q I j =
      if j<K then (if A≤j ∧ j<C then 0 else if C≤j ∧ j<D then 1 else 2)
      else if j<K+L then (if A≤j ∧ j<C then 1 else if C≤j ∧ j<D then 0 else 1)
      else (if A≤j ∧ j<C then 2 else if C≤j ∧ j<D then 1 else 0) := by
    dsimp only
    let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
    let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
    let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
    have hA := proxyMass_ceil_period (armModeRankMove M 1) (armHigherCellMid I) x hx j
    have hC := proxyMass_ceil_period (armModeRankMove M 1+1) (armHigherCellMid I) x hx j
    have hD := proxyMass_ceil_period (armModeRankMove M 1+1+2*armModeRankSuffix M)
      (armHigherCellMid I) x hx j
    have hc : (armModeRankMove M 1≤(j:ℚ)*x+armHigherCellMid I ∧
        (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1) ↔ A≤j ∧ j<C := by
      dsimp [A,C]
      constructor <;> intro h <;> constructor
      · exact hA.mpr h.1
      · exact Nat.lt_of_not_ge (fun hh => (not_le.mpr h.2) (hC.mp hh))
      · exact hA.mp h.1
      · exact lt_of_not_ge (fun hh => (not_le.mpr h.2) (hC.mpr hh))
    have hsuf : (armModeRankMove M 1+1≤(j:ℚ)*x+armHigherCellMid I ∧
        (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1+2*armModeRankSuffix M) ↔ C≤j ∧ j<D := by
      dsimp [C,D]
      constructor <;> intro h <;> constructor
      · exact hC.mpr h.1
      · exact Nat.lt_of_not_ge (fun hh => (not_le.mpr h.2) (hD.mp hh))
      · exact hC.mp h.1
      · exact lt_of_not_ge (fun hh => (not_le.mpr h.2) (hD.mpr hh))
    simp only [foldChargeRowFactor,hc,hsuf,decide_eq_true_eq]
    rfl

private theorem proxyMass_factor_census (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (hx : 0<x) (hy : 0≤armHigherCellMid I)
    (hs : 0≤armModeRankSuffix M)
    (hAK : ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊≤Q.principalPeriods)
    (hshape : Q.alternatingPeriods=0 ∨
      ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊≤Q.principalPeriods) :
    let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
    let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
    let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
    let K := Q.principalPeriods
    let L := Q.alternatingPeriods
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) (K+L)
    ((List.range number).map (foldChargeRowFactor M x Q I)).sum =
      2*A + 2*(C-K) + (min K D-C) + (D-max C (K+L)) +
        2*(K-D) + (K+L-max K D) := by
  dsimp only
  let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
  let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
  let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
  let K := Q.principalPeriods
  let L := Q.alternatingPeriods
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) (K+L)
  have hAC : A≤C := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hCD : C≤D := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hDn : D≤number := (proxyMass_ceil_bound _ _ _ hx hy).trans (le_max_left _ _)
  have hTn : K+L≤number := le_max_right _ _
  have he (j : ℕ) : foldChargeRowFactor M x Q I j =
      if j<K then (if A≤j ∧ j<C then 0 else if C≤j ∧ j<D then 1 else 2)
      else if j<K+L then (if A≤j ∧ j<C then 1 else if C≤j ∧ j<D then 0 else 1)
      else (if A≤j ∧ j<C then 2 else if C≤j ∧ j<D then 1 else 0) := by
    have hA := proxyMass_ceil_period (armModeRankMove M 1) (armHigherCellMid I) x hx j
    have hC := proxyMass_ceil_period (armModeRankMove M 1+1) (armHigherCellMid I) x hx j
    have hD := proxyMass_ceil_period (armModeRankMove M 1+1+2*armModeRankSuffix M)
      (armHigherCellMid I) x hx j
    have hc : (armModeRankMove M 1≤(j:ℚ)*x+armHigherCellMid I ∧
        (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1) ↔ A≤j ∧ j<C := by
      dsimp [A,C]
      constructor <;> intro h <;> constructor
      · exact hA.mpr h.1
      · exact Nat.lt_of_not_ge (fun hh => (not_le.mpr h.2) (hC.mp hh))
      · exact hA.mp h.1
      · exact lt_of_not_ge (fun hh => (not_le.mpr h.2) (hC.mpr hh))
    have hsuf : (armModeRankMove M 1+1≤(j:ℚ)*x+armHigherCellMid I ∧
        (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1+2*armModeRankSuffix M) ↔ C≤j ∧ j<D := by
      dsimp [C,D]
      constructor <;> intro h <;> constructor
      · exact hC.mpr h.1
      · exact Nat.lt_of_not_ge (fun hh => (not_le.mpr h.2) (hD.mp hh))
      · exact hC.mp h.1
      · exact lt_of_not_ge (fun hh => (not_le.mpr h.2) (hD.mpr hh))
    simp only [foldChargeRowFactor,hc,hsuf,decide_eq_true_eq]
    rfl
  change ((List.range number).map (fun j => foldChargeRowFactor M x Q I j)).sum = _
  simp_rw [he]
  rw [proxyMass_range_census A C D K L number hAC hCD hAK hshape]
  have hAn : A≤number := hAC.trans (hCD.trans hDn)
  have hCn : C≤number := hCD.trans hDn
  have hKn : K≤number := (Nat.le_add_right K L).trans hTn
  simp only [min_eq_right hAn,min_eq_right hCn,min_eq_right hDn,min_eq_right hKn,
    min_eq_right hTn,min_eq_right (le_trans (min_le_right K D) hDn)]
  rfl

private theorem proxyMass_nat_sum_cast (ns : List ℕ) :
    (ns.sum:ℚ)=(ns.map (fun n : ℕ => (n:ℚ))).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih => simp only [List.sum_cons,Nat.cast_add,List.map_cons,ih]

private theorem proxyMass_nat_abs (a b : ℕ) :
    ((a-b:ℕ):ℚ)+((b-a:ℕ):ℚ)=abs ((a:ℚ)-(b:ℚ)) := by
  by_cases h : b≤a
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hh : a≤b := by omega
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_add,Nat.cast_sub hh,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hh))]
    ring

private theorem proxyMass_prefix_cell (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (hx : 0<x) (hy : 0≤armHigherCellMid I) (hs : 0≤armModeRankSuffix M)
    (hCK : ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊≤Q.principalPeriods)
    (hshape : Q.alternatingPeriods=0 ∨ Q.principalPeriods≤
      ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    ((List.range number).map (fun j => (foldChargeRowFactor M x Q I j:ℚ)*
      ((I.hi-I.lo)/2))).sum =
    (I.hi-I.lo)/2 * (2*(⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊:ℚ) +
      (Q.principalPeriods:ℚ)-(⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊:ℚ) +
      abs ((⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊:ℚ)-
        ((Q.principalPeriods+Q.alternatingPeriods:ℕ):ℚ))) := by
  dsimp only
  let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
  let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
  let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
  let K := Q.principalPeriods
  let L := Q.alternatingPeriods
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) (K+L)
  have hAC : A≤C := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hCD : C≤D := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hf := proxyMass_factor_census M x Q I hx hy hs (hAC.trans hCK) (Or.inr hCK)
  dsimp only at hf
  rw [Nat.sub_eq_zero_of_le hCK,mul_zero,add_zero,
    proxyMass_prefix_count A C D K L hCK hCD hshape] at hf
  rw [proxyMass_sum_mul]
  have hc := congrArg (fun n : ℕ => (n:ℚ)) hf
  rw [proxyMass_nat_sum_cast,List.map_map] at hc
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    ] at hc
  rw [Nat.cast_sub (show C≤K from hCK)] at hc
  rw [hc]
  have ha := proxyMass_nat_abs D (K+L)
  dsimp [A,C,D,K,L] at ha ⊢
  rw [←ha]
  ring

private theorem proxyMass_sum_formula (Is : List ArmHigherResidueCell)
    (A C V : ArmHigherResidueCell → ℚ) (K : ℚ) :
    (Is.map (fun I => (I.hi-I.lo)/2*(2*A I+K-C I+V I))).sum =
      (Is.map (fun I => (I.hi-I.lo)*A I)).sum +
      ((Is.map (fun I => I.hi-I.lo)).sum*K -
       (Is.map (fun I => (I.hi-I.lo)*C I)).sum +
       (Is.map (fun I => (I.hi-I.lo)*V I)).sum)/2 := by
  induction Is with
  | nil => simp
  | cons I Is ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem proxyMass_prefix_mass (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hx : 0<x) (hg : 0≤armModeRankMove M 1) (hs : 0≤armModeRankSuffix M)
    (hCK : ∀ I∈armHigherResidueCells D M u x,
      ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊≤Q.principalPeriods)
    (hshape : ∀ I∈armHigherResidueCells D M u x, Q.alternatingPeriods=0 ∨
      Q.principalPeriods≤⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊)
    (hcutg : armHigherResidue x (armModeRankMove M 1)=0 ∨
      armHigherResidue x (armModeRankMove M 1)∈armHigherResidueCuts D M x)
    (hcutc : armHigherResidue x (armModeRankMove M 1+1)=0 ∨
      armHigherResidue x (armModeRankMove M 1+1)∈armHigherResidueCuts D M x)
    (hcutd : armHigherResidue x (armModeRankMove M 1+1+2*armModeRankSuffix M)=0 ∨
      armHigherResidue x (armModeRankMove M 1+1+2*armModeRankSuffix M)∈armHigherResidueCuts D M x) :
    ((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum =
      armModeRankMove M 1 + ((Q.principalPeriods:ℚ)*x-(armModeRankMove M 1+1)+
        abs (armModeRankMove M 1+1+2*armModeRankSuffix M-
          ((Q.principalPeriods+Q.alternatingPeriods:ℕ):ℚ)*x))/2 := by
  rw [foldChargeRows_sum D M u x Q armHigherTypeMass
    (fun I _ => (I.hi-I.lo)/2) (by intros; rfl)]
  have he : (armHigherResidueCells D M u x).map (fun I =>
      ((List.range (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
        (Q.principalPeriods+Q.alternatingPeriods))).map (fun j =>
          (foldChargeRowFactor M x Q I j:ℚ)*((I.hi-I.lo)/2))).sum) =
    (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)/2 *
      (2*(⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊:ℚ) + (Q.principalPeriods:ℚ)-
       (⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊:ℚ) +
       abs ((⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊:ℚ)-
         ((Q.principalPeriods+Q.alternatingPeriods:ℕ):ℚ)))) := by
    apply List.map_congr_left
    intro I hI
    obtain ⟨hlo,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
    have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
    exact proxyMass_prefix_cell M x Q I hx hy hs (hCK I hI) (hshape I hI)
  rw [he,proxyMass_sum_formula,proxyMass_width_sum D M u x hx,
    proxyMass_ceil_sum D M u _ x hg hx hcutg,
    proxyMass_ceil_sum D M u _ x (by linarith) hx hcutc,
    proxyMass_abs_ceil_sum D M u (Q.principalPeriods+Q.alternatingPeriods) _ x
      (by linarith) hx hcutd]
  ring

private theorem proxyMass_present_setup (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    armHigherStructuredSupport D ∧ armHigherModeGuard D M ∧
      0<x ∧ x≤armHigherSupportEnd D M u := by
  by_cases h : armHigherStructuredSupport D ∧ armHigherModeGuard D M ∧
      0<x ∧ x≤armHigherSupportEnd D M u
  · exact h
  · simp only [armHigherPivots,if_neg h,List.not_mem_nil] at hQ

private theorem proxyMass_present_cases (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let K := ⌊(armModeRankMove M 1+1)/x⌋₊+1
    let stop := ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1
    Q=⟨.principal,K,0,0⟩ ∨
    (Q=⟨.degreeOne,2,0,1⟩ ∧ max (armHigherCountedLow D M) (max (2*armModeRankSuffix M) (1/12))<x) ∨
    (Q=⟨.alternating,K,2*((stop-K+1)/2),0⟩ ∧ K<stop) ∨
    (Q=⟨.folded,K,2*(⌊(2*armModeRankSuffix M)/x⌋₊/2),0⟩ ∧ x<2*armModeRankSuffix M) := by
  have h := proxyMass_present_setup D M u x Q hQ
  simp only [armHigherPivots,if_pos h] at hQ
  dsimp only at hQ ⊢
  split_ifs at hQ <;> simp_all only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] <;> aesop

/-- Exact one-sided residual mass for every present prefix/even-tail shape. -/
theorem armHigherProxy_prefix_mass (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q ∈ armHigherPivots D M u x) (hkind : Q.kind ≠ .degreeOne) :
    ((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum =
      armModeRankMove M 1 + ((Q.principalPeriods:ℚ)*x-(armModeRankMove M 1+1)+
        abs (armModeRankMove M 1+1+2*armModeRankSuffix M-
          ((Q.principalPeriods+Q.alternatingPeriods:ℕ):ℚ)*x))/2 := by
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have hcases := proxyMass_present_cases D M u x Q hQ
  dsimp only at hcases
  have hk : Q.principalPeriods=⌊(armModeRankMove M 1+1)/x⌋₊+1 ∧
      (Q.alternatingPeriods=0 ∨ Q.principalPeriods≤⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊) := by
    rcases hcases with h | ⟨h,hr⟩ | ⟨h,ha⟩ | ⟨h,hf⟩
    · subst Q; exact ⟨rfl,Or.inl rfl⟩
    · subst Q; exact False.elim (hkind rfl)
    · subst Q; exact ⟨rfl,Or.inr (by dsimp only; omega)⟩
    · subst Q
      refine ⟨rfl,Or.inr ?_⟩
      dsimp only
      apply Nat.le_floor
      apply (le_div_iff₀ hx).mpr
      have hc := (le_div_iff₀ hx).mp (Nat.floor_le
        (show 0≤(armModeRankMove M 1+1)/x from div_nonneg (by linarith) hx.le))
      push_cast
      nlinarith
  apply proxyMass_prefix_mass D M u x Q hx hg hs
  · intro I hI
    obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
    have hm : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
    rw [hk.1]
    exact proxyMass_ceil_bound _ _ _ hx hm
  · intro I hI
    rcases hk.2 with hz | hh
    · exact Or.inl hz
    · obtain ⟨_,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
      have hm : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
      refine Or.inr (hh.trans (proxyMass_ceil_ge _ _ _ _ hx hm ?_))
      exact (le_div_iff₀ hx).mp (Nat.floor_le
        (div_nonneg (by linarith : 0≤armModeRankMove M 1+1+2*armModeRankSuffix M) hx.le))
  · exact Or.inr (by simp [armHigherResidueCuts])
  · exact Or.inr (by simp [armHigherResidueCuts])
  · exact Or.inr (by simp [armHigherResidueCuts])

private theorem proxyMass_degreeOne_cell (M : TranslatedArmMode) (x : ℚ)
    (I : ArmHigherResidueCell) (hx : 0<x) (hy : 0≤armHigherCellMid I)
    (hs : 0≤armModeRankSuffix M)
    (hA : ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊≤2) :
    let Q : ArmHigherPivotShape := ⟨.degreeOne,2,0,1⟩
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2
    ((List.range number).map (fun j => (foldChargeRowFactor M x Q I j:ℚ)*
      ((I.hi-I.lo)/2))).sum =
    (I.hi-I.lo)/2 * (2*(⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊:ℚ) +
      abs ((⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊:ℚ)-2) +
      abs ((⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊:ℚ)-2)) := by
  dsimp only
  let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
  let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
  let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
  have hCD : C≤D := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hf := proxyMass_factor_census M x ⟨.degreeOne,2,0,1⟩ I hx hy hs hA (Or.inl rfl)
  dsimp only at hf
  change _ = 2*A+2*(C-2)+(min 2 D-C)+(D-max C 2)+2*(2-D)+(2-max 2 D) at hf
  rw [Nat.sub_eq_zero_of_le (le_max_left 2 D),add_zero,
    proxyMass_degreeOne_count A C D hCD] at hf
  rw [proxyMass_sum_mul]
  have hc := congrArg (fun n : ℕ => (n:ℚ)) hf
  rw [proxyMass_nat_sum_cast,List.map_map] at hc
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hc
  rw [hc]
  have ha := proxyMass_nat_abs C 2
  have hb := proxyMass_nat_abs D 2
  dsimp [A,C,D] at ha hb ⊢
  norm_num only [Nat.cast_ofNat] at ha hb
  rw [←ha,←hb]
  ring

private theorem proxyMass_sum_formula_two (Is : List ArmHigherResidueCell)
    (A V W : ArmHigherResidueCell → ℚ) :
    (Is.map (fun I => (I.hi-I.lo)/2*(2*A I+V I+W I))).sum =
      (Is.map (fun I => (I.hi-I.lo)*A I)).sum +
      ((Is.map (fun I => (I.hi-I.lo)*V I)).sum+
       (Is.map (fun I => (I.hi-I.lo)*W I)).sum)/2 := by
  induction Is with
  | nil => simp
  | cons I Is ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem proxyMass_fold_start (ss : List ℚ) (M : TranslatedArmMode) (z : ℚ) :
    z≤ss.foldl (fun lo a => max lo ((a.den:ℚ)*armModeRankMove M a)) z := by
  induction ss generalizing z with
  | nil => exact le_rfl
  | cons a ss ih =>
    exact (le_max_left _ _).trans (ih _)

private theorem proxyMass_fold_member (ss : List ℚ) (M : TranslatedArmMode) (z a : ℚ)
    (ha : a∈ss) :
    (a.den:ℚ)*armModeRankMove M a≤ss.foldl (fun lo a => max lo ((a.den:ℚ)*armModeRankMove M a)) z := by
  induction ss generalizing z with
  | nil => simp at ha
  | cons b ss ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (le_max_right _ _).trans (proxyMass_fold_start ss M _)
    · exact ih _ ha

private theorem proxyMass_unit_counted_low (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : armHigherStructuredSupport D) : armModeRankMove M 1≤armHigherCountedLow D M := by
  obtain ⟨t,ht,hunit,_⟩ := hD.2.1
  have hOne : (1:ℚ)∈D.shifts := by
    unfold HOL.TranslatedArmDesign.shifts
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨t,ht,hunit⟩
  have h := proxyMass_fold_member D.shifts M (armModeRankSuffix M) 1 hOne
  simpa only [armHigherCountedLow,Rat.den_one,Nat.cast_one,one_mul] using h

/-- Exact one-sided residual mass for the present first degree-one probe. -/
theorem armHigherProxy_degreeOne_mass (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q ∈ armHigherPivots D M u x) (hkind : Q.kind = .degreeOne) :
    ((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum =
      armModeRankMove M 1 + (abs (2*x-(armModeRankMove M 1+1))+
        abs (armModeRankMove M 1+1+2*armModeRankSuffix M-2*x))/2 := by
  obtain ⟨hD,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have hcases := proxyMass_present_cases D M u x Q hQ
  dsimp only at hcases
  have hshape : Q=⟨.degreeOne,2,0,1⟩ ∧ armModeRankMove M 1<x := by
    rcases hcases with h | ⟨h,hr⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · subst Q; cases hkind
    · refine ⟨h,lt_of_le_of_lt (proxyMass_unit_counted_low D M hD) ?_⟩
      exact (le_max_left _ _).trans_lt hr
    · subst Q; cases hkind
    · subst Q; cases hkind
  rcases hshape with ⟨rfl,hgx⟩
  rw [foldChargeRows_sum D M u x ⟨.degreeOne,2,0,1⟩ armHigherTypeMass
    (fun I _ => (I.hi-I.lo)/2) (by intros; rfl)]
  dsimp only
  have he : (armHigherResidueCells D M u x).map (fun I =>
      ((List.range (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2)).map
        (fun j => (foldChargeRowFactor M x ⟨.degreeOne,2,0,1⟩ I j:ℚ)*((I.hi-I.lo)/2))).sum) =
    (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)/2 *
      (2*(⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊:ℚ) +
       abs ((⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊:ℚ)-2) +
       abs ((⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊:ℚ)-2))) := by
    apply List.map_congr_left
    intro I hI
    obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
    have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
    apply proxyMass_degreeOne_cell M x I hx hy hs
    apply (proxyMass_ceil_period _ _ _ hx 2).mpr
    norm_num only [Nat.cast_ofNat]
    linarith
  rw [he,proxyMass_sum_formula_two,
    proxyMass_ceil_sum D M u _ x hg hx (Or.inr (by simp [armHigherResidueCuts]))]
  have hc := proxyMass_abs_ceil_sum D M u 2 (armModeRankMove M 1+1) x
    (by linarith) hx (Or.inr (by simp [armHigherResidueCuts]))
  have hd := proxyMass_abs_ceil_sum D M u 2 (armModeRankMove M 1+1+2*armModeRankSuffix M) x
    (by linarith) hx (Or.inr (by simp [armHigherResidueCuts]))
  norm_num only [Nat.cast_ofNat] at hc hd
  rw [hc,hd,abs_sub_comm (armModeRankMove M 1+1) (2*x)]


private theorem proxyMass_shift_no_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0<x) {I : ArmHigherResidueCell}
    (hI : I∈armHigherResidueCells D M u x) (a : ℚ) (k : ℤ)
    (hcut : armHigherResidue x a=0 ∨ armHigherResidue x a∈armHigherResidueCuts D M x) :
    a+(k:ℚ)*x≤I.lo ∨ I.hi≤a+(k:ℚ)*x := by
  obtain ⟨hlo,_,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hn : armHigherResidue x a≤I.lo ∨ I.hi≤armHigherResidue x a := by
    rcases hcut with hz | hc
    · exact Or.inl (hz.symm ▸ hlo)
    · exact armHigherResidueCells_no_cut D M u hx hI hc
  by_cases hl : a+(k:ℚ)*x≤I.lo
  · exact Or.inl hl
  · apply Or.inr
    by_contra hr
    have h0 : 0≤a+(k:ℚ)*x := by linarith
    have h1 : a+(k:ℚ)*x<x := by linarith
    have he : armHigherResidue x a=a+(k:ℚ)*x :=
      (armHigherResidue_add_intMul hx a k).symm.trans (armHigherResidue_eq_self hx h0 h1)
    rw [he] at hn
    rcases hn with hn | hn <;> linarith

private theorem proxyMass_interval_indicator (I : ArmHigherResidueCell) (a b : ℚ)
    (hlt : I.lo<I.hi) (ha : a≤I.lo ∨ I.hi≤a) (hb : b≤I.lo ∨ I.hi≤b) :
    (I.hi-I.lo)*(if a≤armHigherCellMid I ∧ armHigherCellMid I<b then (1:ℚ) else 0) =
      armHigherClipWidth I a b := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · have h : ¬(a≤armHigherCellMid I ∧ armHigherCellMid I<b) := by
        unfold armHigherCellMid; intro h; linarith
      simp only [if_neg h,mul_zero,armHigherClipWidth,max_eq_left ha,
        min_eq_right (hb.trans hlt.le),max_eq_left (sub_nonpos.mpr hb)]
    · have h : a≤armHigherCellMid I ∧ armHigherCellMid I<b := by
        unfold armHigherCellMid; constructor <;> linarith
      simp only [if_pos h,mul_one,armHigherClipWidth,max_eq_left ha,
        min_eq_left hb,max_eq_right (sub_nonneg.mpr hlt.le)]
  · have h : ¬(a≤armHigherCellMid I ∧ armHigherCellMid I<b) := by
      unfold armHigherCellMid; intro h; linarith
    have hla : I.lo≤a := hlt.le.trans ha
    have hn : min I.hi b-a≤0 := by linarith [min_le_left I.hi b]
    simp only [if_neg h,mul_zero,armHigherClipWidth,max_eq_right hla,max_eq_left hn]

/-- Shifted physical interval membership integrates to its clipped residue width. -/
private theorem proxyMass_interval_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u j : ℕ) (x a b : ℚ) (hx : 0<x)
    (ha : armHigherResidue x a=0 ∨ armHigherResidue x a∈armHigherResidueCuts D M x)
    (hb : armHigherResidue x b=0 ∨ armHigherResidue x b∈armHigherResidueCuts D M x) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if a≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<b then (1:ℚ) else 0))).sum =
    max 0 (min x (b-(j:ℚ)*x)-max 0 (a-(j:ℚ)*x)) := by
  rw [←armHigherResidueCells_clip_sum D M u x (a-(j:ℚ)*x) (b-(j:ℚ)*x) hx]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  have hla := proxyMass_shift_no_cut D M u hx hI a (-(j:ℤ)) ha
  have hlb := proxyMass_shift_no_cut D M u hx hI b (-(j:ℤ)) hb
  simp only [Int.cast_neg,Int.cast_natCast,neg_mul,←sub_eq_add_neg] at hla hlb
  have he : (a≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<b) ↔
      a-(j:ℚ)*x≤armHigherCellMid I ∧ armHigherCellMid I<b-(j:ℚ)*x := by
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simp only [he]
  exact proxyMass_interval_indicator I _ _
    (armHigherResidueCells_bounds D M u hx hI).2.1 hla hlb

private theorem proxyMass_ceil_strip (t x y : ℚ) (k : ℕ)
    (ht : 0≤t) (hx : 0<x) (hy : y<x) :
    ⌈(t-y)/x⌉₊=k ↔ t-(k:ℚ)*x≤y ∧ y<t-((k:ℚ)-1)*x := by
  have ha : -1<(t-y)/x := (lt_div_iff₀ hx).mpr (by linarith)
  have hc := Int.natCast_ceil_eq_ceil_of_neg_one_lt ha
  have he : ⌈(t-y)/x⌉₊=k ↔ ⌈(t-y)/x⌉=(k:ℤ) := by
    rw [←hc]
    constructor <;> intro h <;> exact_mod_cast h
  rw [he,Int.ceil_eq_iff]
  push_cast
  rw [lt_div_iff₀ hx,div_le_iff₀ hx]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]

private theorem proxyMass_solo_census (A C D K T : ℕ) (hCK : C≤K) :
    2*A+(K-C)+(D-T)+(T-D)=1 ↔
    A=0 ∧ ((C+1=K ∧ D=T) ∨ (C=K ∧ D+1=T) ∨ (C=K ∧ D=T+1)) := by
  omega

private theorem proxyMass_max_no_cut (I : ArmHigherResidueCell) (a b : ℚ)
    (ha : a≤I.lo ∨ I.hi≤a) (hb : b≤I.lo ∨ I.hi≤b) :
    max a b≤I.lo ∨ I.hi≤max a b := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (max_le ha hb)
    · exact Or.inr (hb.trans (le_max_right _ _))
  · exact Or.inr (ha.trans (le_max_left _ _))

private theorem proxyMass_min_no_cut (I : ArmHigherResidueCell) (a b : ℚ)
    (ha : a≤I.lo ∨ I.hi≤a) (hb : b≤I.lo ∨ I.hi≤b) :
    min a b≤I.lo ∨ I.hi≤min a b := by
  rcases ha with ha | ha
  · exact Or.inl ((min_le_left _ _).trans ha)
  · rcases hb with hb | hb
    · exact Or.inl ((min_le_right _ _).trans hb)
    · exact Or.inr (le_min ha hb)

/-- Two exact ceiling strips and the before-pole exclusion give one closed
clipped interval, including the zero ceiling case with signed k-1 endpoints. -/
private theorem proxyMass_two_strips_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u k l : ℕ) (x g c d : ℚ) (hx : 0<x) (hc0 : 0≤c) (hd0 : 0≤d)
    (hg : armHigherResidue x g=0 ∨ armHigherResidue x g∈armHigherResidueCuts D M x)
    (hc : armHigherResidue x c=0 ∨ armHigherResidue x c∈armHigherResidueCuts D M x)
    (hd : armHigherResidue x d=0 ∨ armHigherResidue x d∈armHigherResidueCuts D M x) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
        ⌈(d-armHigherCellMid I)/x⌉₊=l then (1:ℚ) else 0))).sum =
    max 0 (min x (min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x))-
      max 0 (max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x)))) := by
  rw [←armHigherResidueCells_clip_sum D M u x
    (max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x)))
    (min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)) hx]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  obtain ⟨_,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hm : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
  have hgn := proxyMass_shift_no_cut D M u hx hI g 0 hg
  have hcn := proxyMass_shift_no_cut D M u hx hI c (-(k:ℤ)) hc
  have hdn := proxyMass_shift_no_cut D M u hx hI d (-(l:ℤ)) hd
  have hcu := proxyMass_shift_no_cut D M u hx hI c (1-(k:ℤ)) hc
  have hdu := proxyMass_shift_no_cut D M u hx hI d (1-(l:ℤ)) hd
  simp only [Int.cast_zero,zero_mul,add_zero] at hgn
  simp only [Int.cast_neg,Int.cast_natCast,neg_mul,←sub_eq_add_neg] at hcn hdn
  have hce : c+((1-(k:ℤ):ℤ):ℚ)*x=c-((k:ℚ)-1)*x := by push_cast; ring
  have hde : d+((1-(l:ℤ):ℤ):ℚ)*x=d-((l:ℚ)-1)*x := by push_cast; ring
  rw [hce] at hcu
  rw [hde] at hdu
  have he : (g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
      ⌈(d-armHigherCellMid I)/x⌉₊=l) ↔
      max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))≤armHigherCellMid I ∧
      armHigherCellMid I<min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x) := by
    rw [proxyMass_ceil_strip c x _ k hc0 hx hm,proxyMass_ceil_strip d x _ l hd0 hx hm]
    simp only [max_le_iff,lt_min_iff]
    tauto
  simp only [he]
  exact proxyMass_interval_indicator I _ _ hlt
    (proxyMass_max_no_cut I _ _ hgn (proxyMass_max_no_cut I _ _ hcn hdn))
    (proxyMass_min_no_cut I _ _ hcu hdu)

private theorem proxyMass_min_charge (E a b : ℚ) :
    min (max 0 (E-a)) (max 0 (E-b)) = max 0 (E-max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,min_eq_right (max_le_max_left 0 (sub_le_sub_left h E))]
  · rw [max_eq_left h,min_eq_left (max_le_max_left 0 (sub_le_sub_left h E))]

/-- Finite charge/gain duality is pure order algebra, with no optimization
or family search in the evaluated closed formula. -/
private theorem proxyMass_fold_charge (gs : List ℚ) (E : ℚ) (hE : 0≤E) :
    gs.foldr (fun g z => min (max 0 (E-g)) z) E =
      max 0 (E-gs.foldr max 0) := by
  induction gs with
  | nil => simp only [List.foldr_nil,sub_zero,max_eq_right hE]
  | cons g gs ih =>
    simp only [List.foldr_cons,ih]
    exact proxyMass_min_charge E g _

/-- Reference-only grouping of the committed residual roles on one cell. -/
private def proxyMass_cell_rows (M : TranslatedArmMode) (x : ℚ) (Q : ArmHigherPivotShape)
    (number : ℕ) (I : ArmHigherResidueCell) : List ArmHigherResidualType :=
  [false,true].flatMap fun b => (List.range number).flatMap fun j =>
    foldChargeResidualAt M x Q I b j true

private theorem proxyMass_residual_coords (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ)
    (T : ArmHigherResidualType) (hT : T∈foldChargeResidualAt M x Q I b j true) :
    T.cell=I ∧ T.parity=b ∧ T.period=j := by
  unfold foldChargeResidualAt at hT
  split_ifs at hT <;> simp_all only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] <;> aesop

private theorem proxyMass_cell_rows_coords (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell)
    (T : ArmHigherResidualType) (hT : T∈proxyMass_cell_rows M x Q number I) : T.cell=I := by
  obtain ⟨b,_,hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨j,_,hT⟩ := List.mem_flatMap.mp hT
  exact (proxyMass_residual_coords M x Q I b j T hT).1

private theorem proxyMass_flat_select {α β : Type} [DecidableEq α]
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

private theorem proxyMass_filter_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (hI : I∈armHigherResidueCells D M u x) :
    ((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)) =
      proxyMass_cell_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I := by
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
    (Q.principalPeriods+Q.alternatingPeriods)
  have he (J : ArmHigherResidueCell) :
      (proxyMass_cell_rows M x Q number J).filter (fun T => T.cell==I) =
      if J=I then proxyMass_cell_rows M x Q number J else [] := by
    by_cases h : J=I
    · subst J
      rw [if_pos rfl]
      apply List.filter_eq_self.mpr
      intro T hT
      exact beq_iff_eq.mpr (proxyMass_cell_rows_coords M x Q number I T hT)
    · rw [if_neg h]
      apply List.filter_eq_nil_iff.mpr
      intro T hT
      intro ht
      exact h ((proxyMass_cell_rows_coords M x Q number J T hT).symm.trans (beq_iff_eq.mp ht))
  change ((armHigherResidueCells D M u x).flatMap
    (proxyMass_cell_rows M x Q number)).filter (fun T => T.cell==I) = _
  rw [List.filter_flatMap]
  simp_rw [he]
  rw [proxyMass_flat_select _ _ I (armHigherResidueCells_nodup D M u x),if_pos hI]

private theorem proxyMass_parity_sum (ts : List ArmHigherResidualType) (v0 v1 : ℚ) :
    (ts.map (fun T => if T.parity then v1 else v0)).sum =
      ((ts.filter (fun T => !T.parity)).length:ℚ)*v0 +
      ((ts.filter (fun T => T.parity)).length:ℚ)*v1 := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    cases hb : T.parity <;> simp [hb,ih] <;> ring

private theorem proxyMass_noLow_arith (n0 n1 : ℕ) (pure : Bool) :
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

private theorem proxyMass_periods_row (Q : ArmHigherPivotShape) (b : Bool) (j : ℕ) :
    (armHigherPivotPeriods Q b).1.contains j =
      if j<Q.principalPeriods then true else if j<Q.principalPeriods+Q.alternatingPeriods
        then armHigherRowParity j b else false := by
  by_cases hk : j<Q.principalPeriods
  · simp only [if_pos hk]
    exact List.contains_iff_mem.mpr ((foldChargePeriods_mem Q b true j).mpr (Or.inl hk))
  · by_cases ht : j<Q.principalPeriods+Q.alternatingPeriods
    · simp only [if_neg hk,if_pos ht]
      cases hp : armHigherRowParity j b
      · apply Bool.eq_false_iff.mpr
        intro hm
        rcases (foldChargePeriods_mem Q b true j).mp (List.contains_iff_mem.mp hm) with h | ⟨_,_,h⟩
        · exact hk h
        · simp only [hp,Bool.false_eq_true] at h
      · exact List.contains_iff_mem.mpr ((foldChargePeriods_mem Q b true j).mpr
          (Or.inr ⟨by omega,ht,hp⟩))
    · simp only [if_neg hk,if_neg ht]
      apply Bool.eq_false_iff.mpr
      intro hm
      rcases (foldChargePeriods_mem Q b true j).mp (List.contains_iff_mem.mp hm) with h | ⟨_,h,_⟩ <;> contradiction

private theorem proxyMass_periods_col (Q : ArmHigherPivotShape) (b : Bool) (j : ℕ) :
    (armHigherPivotPeriods Q b).2.contains j =
      if j<Q.principalPeriods then true else if j<Q.principalPeriods+Q.alternatingPeriods
        then !(armHigherRowParity j b) else false := by
  by_cases hk : j<Q.principalPeriods
  · simp only [if_pos hk]
    exact List.contains_iff_mem.mpr ((foldChargePeriods_mem Q b false j).mpr (Or.inl hk))
  · by_cases ht : j<Q.principalPeriods+Q.alternatingPeriods
    · simp only [if_neg hk,if_pos ht]
      cases hp : armHigherRowParity j b
      · exact List.contains_iff_mem.mpr ((foldChargePeriods_mem Q b false j).mpr
          (Or.inr ⟨by omega,ht,hp⟩))
      · apply Bool.eq_false_iff.mpr
        intro hm
        rcases (foldChargePeriods_mem Q b false j).mp (List.contains_iff_mem.mp hm) with h | ⟨_,_,h⟩
        · exact hk h
        · simp only [hp,Bool.true_eq_false] at h
    · simp only [if_neg hk,if_neg ht]
      apply Bool.eq_false_iff.mpr
      intro hm
      rcases (foldChargePeriods_mem Q b false j).mp (List.contains_iff_mem.mp hm) with h | ⟨_,h,_⟩ <;> contradiction

/-- One orientation contains at most one role at a given period: an ordinary
role and its opposite selector cannot both be generated. -/
private theorem proxyMass_residual_length (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) :
    (foldChargeResidualAt M x Q I b j true).length≤1 := by
  simp only [foldChargeResidualAt,ite_true]
  rw [proxyMass_periods_row,proxyMass_periods_col]
  by_cases hk : j<Q.principalPeriods <;>
    by_cases ht : j<Q.principalPeriods+Q.alternatingPeriods <;>
    cases hp : armHigherRowParity j b <;>
    cases hc : decide (armModeRankMove M 1≤(j:ℚ)*x+armHigherCellMid I ∧
      (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1) <;>
    cases hs : decide (armModeRankMove M 1+1≤(j:ℚ)*x+armHigherCellMid I ∧
      (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1+2*armModeRankSuffix M) <;>
    simp [hk,ht,hp,hc,hs]

private theorem proxyMass_filter_generated {α β : Type} [DecidableEq α]
    (xs : List α) (f : α → List β) (p : β → α) (a : α) (hnd : xs.Nodup)
    (hf : ∀ b∈xs, ∀ t∈f b, p t=b) :
    (xs.flatMap f).filter (fun t => p t==a) = if a∈xs then f a else [] := by
  rw [List.filter_flatMap]
  have he : xs.map (fun b => (f b).filter (fun t => p t==a)) =
      xs.map (fun b => if b=a then f b else []) := by
    apply List.map_congr_left
    intro b hb
    by_cases h : b=a
    · subst b
      rw [if_pos rfl]
      apply List.filter_eq_self.mpr
      intro t ht
      exact beq_iff_eq.mpr (hf a hb t ht)
    · rw [if_neg h]
      apply List.filter_eq_nil_iff.mpr
      intro t ht he
      exact h ((hf b hb t ht).symm.trans (beq_iff_eq.mp he))
  simp only [List.flatMap_def]
  rw [he]
  exact proxyMass_flat_select xs f a hnd

private def proxyMass_orientation_rows (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) (b : Bool) :
    List ArmHigherResidualType :=
  (List.range number).flatMap fun j => foldChargeResidualAt M x Q I b j true

private theorem proxyMass_cell_orientation (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) (b : Bool) :
    (proxyMass_cell_rows M x Q number I).filter (fun T => T.parity==b) =
      proxyMass_orientation_rows M x Q number I b := by
  change ([false,true].flatMap (proxyMass_orientation_rows M x Q number I)).filter _ = _
  rw [proxyMass_filter_generated _ _ ArmHigherResidualType.parity b (by simp) ?_]
  · simp
  · intro a _ T hT
    obtain ⟨j,_,hT⟩ := List.mem_flatMap.mp hT
    exact (proxyMass_residual_coords M x Q I a j T hT).2.1

private theorem proxyMass_orientation_period (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) :
    (proxyMass_orientation_rows M x Q number I b).filter (fun T => T.period==j) =
      if j<number then foldChargeResidualAt M x Q I b j true else [] := by
  unfold proxyMass_orientation_rows
  rw [proxyMass_filter_generated _ _ ArmHigherResidualType.period j List.nodup_range ?_]
  · simp only [List.mem_range]
  · intro k _ T hT
    exact (proxyMass_residual_coords M x Q I b k T hT).2.2

private theorem proxyMass_orientation_period_length (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) :
    ((proxyMass_orientation_rows M x Q number I b).filter (fun T => T.period==j)).length≤1 := by
  rw [proxyMass_orientation_period]
  split_ifs
  · exact proxyMass_residual_length M x Q I b j
  · simp

private theorem proxyMass_global_orientation (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b : Bool)
    (hI : I∈armHigherResidueCells D M u x) :
    ((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I && T.parity==b)) =
      proxyMass_orientation_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I b := by
  have he : ((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I && T.parity==b)) =
      (((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)).filter (fun T => T.parity==b)) := by
    simp only [List.filter_filter,Bool.and_comm]
  rw [he,proxyMass_filter_cell D M u x Q I hI,proxyMass_cell_orientation]

private theorem proxyMass_sum_ones (ts : List ArmHigherResidualType) :
    (ts.map (fun _ => (1:ℚ))).sum=(ts.length:ℚ) := by
  induction ts with
  | nil => simp
  | cons T ts ih => simp [ih]; ring

private theorem proxyMass_cell_length (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) :
    (proxyMass_cell_rows M x Q number I).length =
      ((List.range number).map (foldChargeRowFactor M x Q I)).sum := by
  have he : ((proxyMass_cell_rows M x Q number I).length:ℚ) =
      ((List.range number).map (fun j => (foldChargeRowFactor M x Q I j:ℚ))).sum := by
    rw [←proxyMass_sum_ones]
    unfold proxyMass_cell_rows
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append,
      List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,zero_add]
    rw [←List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    simpa only [mul_one,foldChargeRowFactor] using (foldChargeResidualAt_row_count M x Q I j
      (fun _ => (1:ℚ)) 1 (by intros; rfl))
  have hc := proxyMass_nat_sum_cast ((List.range number).map (foldChargeRowFactor M x Q I))
  simp only [List.map_map,Function.comp_def] at hc
  have hh := he.trans hc.symm
  exact_mod_cast hh

private theorem proxyMass_pure_orientation_length (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ)
    (h : ∀ T∈proxyMass_orientation_rows M x Q number I b, T.period=j) :
    (proxyMass_orientation_rows M x Q number I b).length≤1 := by
  have he : (proxyMass_orientation_rows M x Q number I b).filter (fun T => T.period==j) =
      proxyMass_orientation_rows M x Q number I b := by
    apply List.filter_eq_self.mpr
    intro T hT
    exact beq_iff_eq.mpr (h T hT)
  rw [←he]
  exact proxyMass_orientation_period_length M x Q number I b j

private theorem proxyMass_weighted_cell (ts : List ArmHigherResidualType)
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
  rw [he,proxyMass_sum_mul]
  ring

private theorem proxyMass_parity_cost (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (v0 v1 : ℚ) (hcell : ∀ T∈ts, T.cell=I) :
    (ts.map (fun T => armHigherTypeMass T*(if T.parity then v1 else v0))).sum =
      (I.hi-I.lo)/2 * (((ts.filter (fun T => !T.parity)).length:ℚ)*v0 +
        ((ts.filter (fun T => T.parity)).length:ℚ)*v1) := by
  rw [proxyMass_weighted_cell ts I _ hcell,proxyMass_parity_sum]

private theorem proxyMass_noLow_cell_cost (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (pure : Bool) (hcell : ∀ T∈ts, T.cell=I) :
    let n0 := (ts.filter (fun T => !T.parity)).length
    let n1 := (ts.filter (fun T => T.parity)).length
    (ts.map (fun T => armHigherTypeMass T*
      (if T.parity then (if pure then 2 else if n1<n0 then 4 else 2)
       else (if pure then 2 else if n0≤n1 then 4 else 2)))).sum =
    3*(ts.map armHigherTypeMass).sum - (I.hi-I.lo)/2*abs ((n0:ℚ)-(n1:ℚ)) -
      (I.hi-I.lo)*(if pure then ((min n0 n1:ℕ):ℚ) else 0) := by
  dsimp only
  rw [proxyMass_parity_cost ts I _ _ hcell,proxyMass_noLow_arith]
  have hm := proxyMass_parity_cost ts I 1 1 hcell
  simp only [ite_self,mul_one] at hm
  rw [hm]
  cases pure <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring

private theorem proxyMass_row_factor_length (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (j : ℕ) :
    (foldChargeResidualAt M x Q I false j true).length+
      (foldChargeResidualAt M x Q I true j true).length=foldChargeRowFactor M x Q I j := by
  have h := foldChargeResidualAt_row_count M x Q I j (fun _ => (1:ℚ)) 1 (by intros; rfl)
  have hh : (((foldChargeResidualAt M x Q I false j true).length+
      (foldChargeResidualAt M x Q I true j true).length:ℕ):ℚ)=(foldChargeRowFactor M x Q I j:ℚ) := by
    simpa only [Nat.cast_add,proxyMass_sum_ones,mul_one,foldChargeRowFactor] using h
  exact_mod_cast hh

private theorem proxyMass_cell_rows_split (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) :
    proxyMass_cell_rows M x Q number I =
      proxyMass_orientation_rows M x Q number I false ++
      proxyMass_orientation_rows M x Q number I true := by
  simp only [proxyMass_cell_rows,proxyMass_orientation_rows,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

private theorem proxyMass_cell_period_length (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) (j : ℕ) :
    ((proxyMass_cell_rows M x Q number I).filter (fun T => T.period==j)).length =
      if j<number then foldChargeRowFactor M x Q I j else 0 := by
  rw [proxyMass_cell_rows_split,List.filter_append,proxyMass_orientation_period,
    proxyMass_orientation_period]
  split_ifs
  · rw [List.length_append,proxyMass_row_factor_length]
  · simp

private theorem proxyMass_factor_past_bound (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (j : ℕ)
    (hx : 0<x) (hy : 0≤armHigherCellMid I) (hs : 0≤armModeRankSuffix M)
    (hj : max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)≤j) : foldChargeRowFactor M x Q I j=0 := by
  have hT : Q.principalPeriods+Q.alternatingPeriods≤j := (le_max_right _ _).trans hj
  have hD : ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊≤j :=
    (proxyMass_ceil_bound _ _ _ hx hy).trans ((le_max_left _ _).trans hj)
  have hn := (proxyMass_ceil_period _ _ _ hx j).mp hD
  have hc : ¬(armModeRankMove M 1≤(j:ℚ)*x+armHigherCellMid I ∧
      (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1) := by intro h; linarith [h.2]
  have hd : ¬(armModeRankMove M 1+1≤(j:ℚ)*x+armHigherCellMid I ∧
      (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1+2*armModeRankSuffix M) := by intro h; linarith [h.2]
  simp [foldChargeRowFactor,not_lt.mpr (show Q.principalPeriods≤j by omega),not_lt.mpr hT,hc,hd]

private theorem proxyMass_global_period_length (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (j : ℕ)
    (hx : 0<x) (hs : 0≤armModeRankSuffix M) (hI : I∈armHigherResidueCells D M u x) :
    ((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I && T.period==j)).length =
      foldChargeRowFactor M x Q I j := by
  have he : ((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I && T.period==j)) =
      (((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)).filter (fun T => T.period==j)) := by
    simp only [List.filter_filter,Bool.and_comm]
  rw [he,proxyMass_filter_cell D M u x Q I hI,proxyMass_cell_period_length]
  split_ifs with hj
  · rfl
  · obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
    have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
    exact (proxyMass_factor_past_bound M x Q I j hx hy hs (by omega)).symm

private theorem proxyMass_range_cut_sum (f : ℕ → ℚ) (n k : ℕ) :
    ((List.range n).map (fun j => if j<k then f j else 0)).sum =
      ((List.range (min n k)).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    by_cases h : n<k
    · rw [if_pos h,min_eq_left (show n+1≤k by omega),min_eq_left h.le,
        List.range_succ,List.map_append,List.sum_append]
      simp
    · rw [if_neg h,min_eq_right (show k≤n+1 by omega),min_eq_right (show k≤n by omega),add_zero]

private theorem proxyMass_range_between_sum (f : ℕ → ℚ) (n C D : ℕ)
    (hCD : C≤D) (hDn : D≤n) :
    ((List.range n).map (fun j => if C≤j ∧ j<D then f j else 0)).sum =
      ((List.range D).map f).sum-((List.range C).map f).sum := by
  have he (j : ℕ) : (if C≤j ∧ j<D then f j else 0) =
      (if j<D then f j else 0)-(if j<C then f j else 0) := by
    by_cases hc : j<C <;> by_cases hd : j<D <;>
      simp [hc,hd,show C≤j ↔ ¬j<C from not_lt.symm] <;> try omega
  simp_rw [he]
  rw [proxyMass_sum_sub,proxyMass_range_cut_sum,proxyMass_range_cut_sum,
    min_eq_right hDn,min_eq_right (hCD.trans hDn)]

private theorem proxyMass_alternating_prefix (n : ℕ) :
    ((List.range n).map (fun j => if j%2=0 then (1:ℚ) else -1)).sum =
      if n%2=0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    by_cases h : n%2=0
    · have hh : (n+1)%2≠0 := by omega
      simp [h,hh]
    · have hh : (n+1)%2=0 := by omega
      simp [h,hh]

private theorem proxyMass_alternating_interval (n C D : ℕ) (hCD : C≤D) (hDn : D≤n) :
    abs (((List.range n).map (fun j =>
      if C≤j ∧ j<D then (if j%2=0 then (1:ℚ) else -1) else 0)).sum) =
        ((D-C)%2:ℕ) := by
  rw [proxyMass_range_between_sum _ n C D hCD hDn,
    proxyMass_alternating_prefix,proxyMass_alternating_prefix]
  by_cases hc : C%2=0 <;> by_cases hd : D%2=0
  · have hp : (D-C)%2=0 := by omega
    simp [hc,hd,hp]
  · have hp : (D-C)%2=1 := by omega
    simp [hc,hd,hp]
  · have hp : (D-C)%2=1 := by omega
    simp [hc,hd,hp]
  · have hp : (D-C)%2=0 := by omega
    simp [hc,hd,hp]

private theorem proxyMass_triangle_parity (x s a : ℚ) (N : ℕ)
    (hx : 0<x) (ha0 : -x<a) (ha1 : a<x) (he : 2*s=(N:ℚ)*x+a) :
    (if N%2=0 then abs a else x-abs a)/2 =
      abs (s-x*(⌊s/x+1/2⌋:ℚ)) := by
  let k := N/2
  have hquot : s/x+1/2=(s+x/2)/x := by field_simp
  by_cases hn : N%2=0
  · have hN : N=2*k := by dsimp [k]; omega
    have hNq : (N:ℚ)=2*(k:ℚ) := by exact_mod_cast hN
    have hf : ⌊s/x+1/2⌋=(k:ℤ) := by
      rw [hquot]
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hx).mpr
        push_cast
        nlinarith
      · apply (div_lt_iff₀ hx).mpr
        push_cast
        nlinarith
    rw [if_pos hn,hf]
    push_cast
    have hs : s-x*(k:ℚ)=a/2 := by nlinarith
    rw [hs,abs_div]
    norm_num
  · have hN : N=2*k+1 := by dsimp [k]; omega
    have hNq : (N:ℚ)=2*(k:ℚ)+1 := by exact_mod_cast hN
    by_cases ha : 0≤a
    · have hf : ⌊s/x+1/2⌋=(k:ℤ)+1 := by
        rw [hquot]
        apply Int.floor_eq_iff.mpr
        constructor
        · apply (le_div_iff₀ hx).mpr
          push_cast
          nlinarith
        · apply (div_lt_iff₀ hx).mpr
          push_cast
          nlinarith
      rw [if_neg hn,hf,abs_of_nonneg ha]
      push_cast
      rw [abs_of_nonpos (by nlinarith : s-x*((k:ℚ)+1)≤0)]
      nlinarith
    · have hf : ⌊s/x+1/2⌋=(k:ℤ) := by
        rw [hquot]
        apply Int.floor_eq_iff.mpr
        constructor
        · apply (le_div_iff₀ hx).mpr
          push_cast
          nlinarith
        · apply (div_lt_iff₀ hx).mpr
          push_cast
          nlinarith
      rw [if_neg hn,hf,abs_of_nonpos (le_of_not_ge ha)]
      push_cast
      rw [abs_of_nonneg (by nlinarith : 0≤s-x*(k:ℚ))]
      nlinarith

private theorem proxyMass_factor_presence (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (j : ℕ)
    (hx : 0<x) (hy : 0≤armHigherCellMid I) (hs : 0≤armModeRankSuffix M)
    (hshape : Q.alternatingPeriods=0 ∨ armModeRankMove M 1+1≤(Q.principalPeriods:ℚ)*x) :
    let node := (j:ℚ)*x+armHigherCellMid I
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    0<foldChargeRowFactor M x Q I j ↔
      if j<Q.principalPeriods then ¬(g≤node ∧ node<c)
      else if j<Q.principalPeriods+Q.alternatingPeriods then ¬(g≤node ∧ node<d)
      else g≤node ∧ node<d := by
  dsimp only
  let node := (j:ℚ)*x+armHigherCellMid I
  let g := armModeRankMove M 1
  let c := g+1
  let d := c+2*armModeRankSuffix M
  simp only [foldChargeRowFactor,decide_eq_true_eq]
  change 0<(if j<Q.principalPeriods then
    (if g≤node ∧ node<c then 0 else if c≤node ∧ node<d then 1 else 2)
    else if j<Q.principalPeriods+Q.alternatingPeriods then
    (if g≤node ∧ node<c then 1 else if c≤node ∧ node<d then 0 else 1)
    else (if g≤node ∧ node<c then 2 else if c≤node ∧ node<d then 1 else 0)) ↔
      if j<Q.principalPeriods then ¬(g≤node ∧ node<c)
      else if j<Q.principalPeriods+Q.alternatingPeriods then ¬(g≤node ∧ node<d)
      else g≤node ∧ node<d
  by_cases hk : j<Q.principalPeriods
  · simp only [if_pos hk]
    by_cases hc : g≤node ∧ node<c <;> by_cases hd : c≤node ∧ node<d <;> simp [hc,hd]
  · by_cases ht : j<Q.principalPeriods+Q.alternatingPeriods
    · have hcn : c≤node := by
        rcases hshape with hz | hh
        · omega
        · have hjq : (Q.principalPeriods:ℚ)≤(j:ℚ) := by exact_mod_cast (show Q.principalPeriods≤j by omega)
          dsimp [node,c,g]
          nlinarith
      have hc : ¬(g≤node ∧ node<c) := by intro h; linarith [h.2]
      have hw : (g≤node ∧ node<d) ↔ (c≤node ∧ node<d) := by
        constructor
        · intro h; exact ⟨hcn,h.2⟩
        · intro h; exact ⟨by dsimp [c] at hcn; linarith,h.2⟩
      simp only [if_neg hk,if_pos ht,if_neg hc,hw]
      by_cases hd : c≤node ∧ node<d <;> simp [hd]
    · have hw : (g≤node ∧ node<d) ↔ (g≤node ∧ node<c) ∨ (c≤node ∧ node<d) := by
        constructor
        · intro h
          by_cases hc : node<c
          · exact Or.inl ⟨h.1,hc⟩
          · exact Or.inr ⟨le_of_not_gt hc,h.2⟩
        · rintro (h | h)
          · exact ⟨h.1,by dsimp [d,c] at *; linarith [h.2]⟩
          · exact ⟨by dsimp [c] at *; linarith [h.1],h.2⟩
      simp only [if_neg hk,if_neg ht,hw]
      by_cases hc : g≤node ∧ node<c <;> by_cases hd : c≤node ∧ node<d <;> simp [hc,hd]

private theorem proxyMass_nat_ceil_point (t x y : ℚ) (ht : 0≤t) (hx : 0<x)
    (hy0 : 0≤y) (hyx : y<x) :
    ⌈(t-y)/x⌉₊ = ⌊t/x⌋₊ + if y<armHigherResidue x t then 1 else 0 := by
  have hf : (⌊t/x⌋₊:ℚ)=(⌊t/x⌋:ℚ) := by
    exact_mod_cast (Int.natCast_floor_eq_floor (div_nonneg ht hx.le))
  have he := proxyMass_ceil_point t x y ht hx hy0 hyx
  rw [←hf] at he
  by_cases h : y<armHigherResidue x t
  · simp only [if_pos h] at he ⊢
    exact_mod_cast he
  · simp only [if_neg h] at he ⊢
    exact_mod_cast he

private theorem proxyMass_odd_ceil (C D : ℕ) (bC bD : Bool)
    (hCD : C≤D) (hcd : C+(if bC then 1 else 0)≤D+(if bD then 1 else 0)) :
    ((D+(if bD then 1 else 0))-(C+(if bC then 1 else 0)))%2 =
      if (D-C)%2=0 then (if bC=bD then 0 else 1) else (if bC=bD then 1 else 0) := by
  cases bC <;> cases bD <;>
    simp only [Bool.false_eq_true,Bool.true_eq,ite_true,ite_false] at *
  all_goals by_cases hn : (D-C)%2=0 <;> simp [hn] <;> omega

private theorem proxyMass_xor_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x a b : ℚ) (hx : 0<x) (ha0 : 0≤a) (hax : a≤x) (hb0 : 0≤b) (hbx : b≤x)
    (ha : armHigherResidue x a=0 ∨ armHigherResidue x a∈armHigherResidueCuts D M x)
    (hb : armHigherResidue x b=0 ∨ armHigherResidue x b∈armHigherResidueCuts D M x) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if (armHigherCellMid I<a ↔ armHigherCellMid I<b) then (0:ℚ) else 1))).sum = abs (b-a) := by
  by_cases hab : a≤b
  · have he (I : ArmHigherResidueCell) :
        (if (armHigherCellMid I<a ↔ armHigherCellMid I<b) then (0:ℚ) else 1) =
        if a≤armHigherCellMid I ∧ armHigherCellMid I<b then 1 else 0 := by
      by_cases h1 : armHigherCellMid I<a <;> by_cases h2 : armHigherCellMid I<b <;>
        simp [h1,h2,show a≤armHigherCellMid I ↔ ¬armHigherCellMid I<a from not_lt.symm] <;> try linarith
    simp_rw [he]
    have h := proxyMass_interval_sum D M u 0 x a b hx ha hb
    simp only [Nat.cast_zero,zero_mul,zero_add,sub_zero] at h
    rw [h,min_eq_right hbx,max_eq_right ha0,max_eq_right (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr hab)]
  · have hba : b≤a := le_of_not_ge hab
    have he (I : ArmHigherResidueCell) :
        (if (armHigherCellMid I<a ↔ armHigherCellMid I<b) then (0:ℚ) else 1) =
        if b≤armHigherCellMid I ∧ armHigherCellMid I<a then 1 else 0 := by
      by_cases h1 : armHigherCellMid I<a <;> by_cases h2 : armHigherCellMid I<b <;>
        simp [h1,h2,show b≤armHigherCellMid I ↔ ¬armHigherCellMid I<b from not_lt.symm] <;> try linarith
    simp_rw [he]
    have h := proxyMass_interval_sum D M u 0 x b a hx hb ha
    simp only [Nat.cast_zero,zero_mul,zero_add,sub_zero] at h
    rw [h,min_eq_right hax,max_eq_right hb0,max_eq_right (sub_nonneg.mpr hba),
      abs_of_nonpos (sub_nonpos.mpr hba)]
    ring

private theorem proxyMass_odd_ceil_point (c d x y : ℚ) (hc : 0≤c) (hcd : c≤d)
    (hx : 0<x) (hy0 : 0≤y) (hyx : y<x) :
    (⌈(d-y)/x⌉₊-⌈(c-y)/x⌉₊)%2 =
      if (⌊d/x⌋₊-⌊c/x⌋₊)%2=0 then
        (if (y<armHigherResidue x c ↔ y<armHigherResidue x d) then 0 else 1)
      else (if (y<armHigherResidue x c ↔ y<armHigherResidue x d) then 1 else 0) := by
  have hpC := proxyMass_nat_ceil_point c x y hc hx hy0 hyx
  have hpD := proxyMass_nat_ceil_point d x y (hc.trans hcd) hx hy0 hyx
  have hF : ⌊c/x⌋₊≤⌊d/x⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hcd hx.le)
  have hceil := proxyMass_ceil_mono c d y x hx hcd
  rw [hpC,hpD] at hceil ⊢
  have hh := proxyMass_odd_ceil ⌊c/x⌋₊ ⌊d/x⌋₊
    (decide (y<armHigherResidue x c)) (decide (y<armHigherResidue x d)) hF
  by_cases h1 : y<armHigherResidue x c <;> by_cases h2 : y<armHigherResidue x d <;>
    simpa [h1,h2] using hh (by simpa [h1,h2] using hceil)


private theorem proxyMass_complement_sum (Is : List ArmHigherResidueCell)
    (P : ArmHigherResidueCell → Prop) [DecidablePred P] :
    (Is.map (fun I => (I.hi-I.lo)*(if P I then (1:ℚ) else 0))).sum =
      (Is.map (fun I => I.hi-I.lo)).sum-
      (Is.map (fun I => (I.hi-I.lo)*(if P I then (0:ℚ) else 1))).sum := by
  have he (I : ArmHigherResidueCell) :
      (I.hi-I.lo)*(if P I then (1:ℚ) else 0) =
      (I.hi-I.lo)-(I.hi-I.lo)*(if P I then (0:ℚ) else 1) := by
    by_cases h : P I <;> simp [h]
  simp_rw [he]
  exact proxyMass_sum_sub _ _ _

private theorem proxyMass_residue_nat_floor (t x : ℚ) (ht : 0≤t) (hx : 0<x) :
    armHigherResidue x t=t-(⌊t/x⌋₊:ℚ)*x := by
  have hf : (⌊t/x⌋₊:ℚ)=(⌊t/x⌋:ℚ) := by
    exact_mod_cast (Int.natCast_floor_eq_floor (div_nonneg ht hx.le))
  simp only [armHigherResidue,hf]

/-- Odd suffix occupancy has exactly the nearest-period distance as its
half-width. No period list or numerical evaluator enters this identity. -/
private theorem proxyMass_odd_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (c d x : ℚ) (hc : 0≤c) (hcd : c≤d) (hx : 0<x)
    (hcutc : armHigherResidue x c=0 ∨ armHigherResidue x c∈armHigherResidueCuts D M x)
    (hcutd : armHigherResidue x d=0 ∨ armHigherResidue x d∈armHigherResidueCuts D M x) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (((⌈(d-armHigherCellMid I)/x⌉₊-⌈(c-armHigherCellMid I)/x⌉₊)%2:ℕ):ℚ))).sum/2 =
      abs ((d-c)/2-x*(⌊((d-c)/2)/x+1/2⌋:ℚ)) := by
  let N := ⌊d/x⌋₊-⌊c/x⌋₊
  let a := armHigherResidue x d-armHigherResidue x c
  have hrc := armHigherResidue_bounds hx c
  have hrd := armHigherResidue_bounds hx d
  have hC : armHigherResidue x (armHigherResidue x c)=0 ∨
      armHigherResidue x (armHigherResidue x c)∈armHigherResidueCuts D M x := by
    rw [armHigherResidue_eq_self hx hrc.1 hrc.2]
    exact hcutc
  have hD : armHigherResidue x (armHigherResidue x d)=0 ∨
      armHigherResidue x (armHigherResidue x d)∈armHigherResidueCuts D M x := by
    rw [armHigherResidue_eq_self hx hrd.1 hrd.2]
    exact hcutd
  have hxor := proxyMass_xor_sum D M u x (armHigherResidue x c) (armHigherResidue x d)
    hx hrc.1 hrc.2.le hrd.1 hrd.2.le hC hD
  have hpoint (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) := by
    obtain ⟨hlo,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
    have hy0 : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
    have hyx : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
    exact proxyMass_odd_ceil_point c d x (armHigherCellMid I) hc hcd hx hy0 hyx
  have he : ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (((⌈(d-armHigherCellMid I)/x⌉₊-⌈(c-armHigherCellMid I)/x⌉₊)%2:ℕ):ℚ))).sum =
      if N%2=0 then abs a else x-abs a := by
    by_cases hn : N%2=0
    · rw [if_pos hn,←hxor]
      apply congrArg List.sum
      apply List.map_congr_left
      intro I hI
      rw [hpoint I hI]
      dsimp [N] at hn
      simp only [if_pos hn]
      by_cases h : armHigherCellMid I<armHigherResidue x c ↔ armHigherCellMid I<armHigherResidue x d <;> simp [h]
    · rw [if_neg hn]
      calc
        _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
            (if (armHigherCellMid I<armHigherResidue x c ↔ armHigherCellMid I<armHigherResidue x d)
              then (1:ℚ) else 0))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro I hI
          rw [hpoint I hI]
          dsimp [N] at hn
          simp only [if_neg hn]
          by_cases h : armHigherCellMid I<armHigherResidue x c ↔ armHigherCellMid I<armHigherResidue x d <;> simp [h]
        _ = ((armHigherResidueCells D M u x).map (fun I => I.hi-I.lo)).sum -
            ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
              (if (armHigherCellMid I<armHigherResidue x c ↔ armHigherCellMid I<armHigherResidue x d)
                then (0:ℚ) else 1))).sum := proxyMass_complement_sum _ _
        _ = x-abs a := by rw [proxyMass_width_sum D M u x hx,hxor]
  rw [he]
  apply proxyMass_triangle_parity x ((d-c)/2) a N hx (by dsimp [a]; linarith) (by dsimp [a]; linarith)
  have hF : ⌊c/x⌋₊≤⌊d/x⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hcd hx.le)
  have hN : (N:ℚ)=(⌊d/x⌋₊:ℚ)-(⌊c/x⌋₊:ℚ) := Nat.cast_sub hF
  dsimp [a]
  rw [proxyMass_residue_nat_floor d x (hc.trans hcd) hx,proxyMass_residue_nat_floor c x hc hx,hN]
  ring

private theorem proxyMass_period_difference (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (j : ℕ) :
    ((foldChargeResidualAt M x Q I false j true).length:ℚ)-
      ((foldChargeResidualAt M x Q I true j true).length:ℚ) =
    (if decide (armModeRankMove M 1+1≤(j:ℚ)*x+armHigherCellMid I ∧
       (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1+2*armModeRankSuffix M)
      then (if armHigherRowParity j false then (1:ℚ) else -1) else 0) -
    (if Q.principalPeriods≤j ∧ j<Q.principalPeriods+Q.alternatingPeriods
      then (if armHigherRowParity j false then (1:ℚ) else -1) else 0) := by
  have hp := foldChargeRowParity_flip j false
  simp only [Bool.not_false] at hp
  have hdisjoint : ¬(decide (armModeRankMove M 1≤(j:ℚ)*x+armHigherCellMid I ∧
      (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1)=true ∧
    decide (armModeRankMove M 1+1≤(j:ℚ)*x+armHigherCellMid I ∧
      (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1+2*armModeRankSuffix M)=true) := by
    simp only [decide_eq_true_eq]
    rintro ⟨hc,hs⟩
    linarith [hc.2,hs.1]
  simp only [foldChargeResidualAt,ite_true]
  rw [proxyMass_periods_row,proxyMass_periods_col,proxyMass_periods_row,proxyMass_periods_col,hp]
  by_cases hk : j<Q.principalPeriods <;>
    by_cases ht : j<Q.principalPeriods+Q.alternatingPeriods <;>
    cases hb : armHigherRowParity j false <;>
    cases hc : decide (armModeRankMove M 1≤(j:ℚ)*x+armHigherCellMid I ∧
      (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1) <;>
    cases hs : decide (armModeRankMove M 1+1≤(j:ℚ)*x+armHigherCellMid I ∧
      (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1+2*armModeRankSuffix M) <;>
    simp [hk,ht,hb,hc,hs,show Q.principalPeriods≤j ↔ ¬j<Q.principalPeriods from not_lt.symm]
  all_goals exact False.elim (hdisjoint ⟨hc,hs⟩)

private theorem proxyMass_orientation_difference (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) :
    ((proxyMass_orientation_rows M x Q number I false).length:ℚ)-
      ((proxyMass_orientation_rows M x Q number I true).length:ℚ) =
    ((List.range number).map (fun j =>
      ((foldChargeResidualAt M x Q I false j true).length:ℚ)-
      ((foldChargeResidualAt M x Q I true j true).length:ℚ))).sum := by
  rw [←proxyMass_sum_ones,←proxyMass_sum_ones]
  simp only [proxyMass_orientation_rows,List.flatMap_def,List.map_flatten,List.sum_flatten,
    List.map_map,Function.comp_def]
  rw [←proxyMass_sum_sub]
  simp only [proxyMass_sum_ones]

private theorem proxyMass_complement_interval_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u j : ℕ) (x a b : ℚ) (hx : 0<x)
    (ha : armHigherResidue x a=0 ∨ armHigherResidue x a∈armHigherResidueCuts D M x)
    (hb : armHigherResidue x b=0 ∨ armHigherResidue x b∈armHigherResidueCuts D M x) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if ¬(a≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<b) then (1:ℚ) else 0))).sum =
    x-max 0 (min x (b-(j:ℚ)*x)-max 0 (a-(j:ℚ)*x)) := by
  have he (I : ArmHigherResidueCell) :
      (if ¬(a≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<b) then (1:ℚ) else 0) =
      (if a≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<b then (0:ℚ) else 1) := by
    by_cases h : a≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<b <;> simp [h]
  simp_rw [he]
  have h := proxyMass_complement_sum (armHigherResidueCells D M u x)
    (fun I => a≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<b)
  rw [proxyMass_interval_sum D M u j x a b hx ha hb,proxyMass_width_sum D M u x hx] at h
  linarith

private theorem proxyMass_presence_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u j : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hx : 0<x) (hs : 0≤armModeRankSuffix M)
    (hshape : Q.alternatingPeriods=0 ∨ armModeRankMove M 1+1≤(Q.principalPeriods:ℚ)*x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let overlap (a b : ℚ) := max 0 (min x (b-(j:ℚ)*x)-max 0 (a-(j:ℚ)*x))
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if 0<((armHigherPivotTypes D M u x Q).1.filter
        (fun T => T.cell==I && T.period==j)).length then (1:ℚ) else 0))).sum =
      if j<Q.principalPeriods then x-overlap g c
      else if j<Q.principalPeriods+Q.alternatingPeriods then x-overlap g d
      else overlap g d := by
  dsimp only
  let g := armModeRankMove M 1
  let c := g+1
  let d := c+2*armModeRankSuffix M
  let overlap (a b : ℚ) := max 0 (min x (b-(j:ℚ)*x)-max 0 (a-(j:ℚ)*x))
  change _ = if j<Q.principalPeriods then x-overlap g c
      else if j<Q.principalPeriods+Q.alternatingPeriods then x-overlap g d else overlap g d
  have hpoint (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) :
      (0<((armHigherPivotTypes D M u x Q).1.filter
        (fun T => T.cell==I && T.period==j)).length) ↔
      if j<Q.principalPeriods then ¬(g≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<c)
      else if j<Q.principalPeriods+Q.alternatingPeriods then ¬(g≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<d)
      else g≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<d := by
    rw [proxyMass_global_period_length D M u x Q I j hx hs hI]
    obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
    have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
    exact proxyMass_factor_presence M x Q I j hx hy hs hshape
  by_cases hk : j<Q.principalPeriods
  · rw [if_pos hk]
    have he : (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
        (if 0<((armHigherPivotTypes D M u x Q).1.filter
          (fun T => T.cell==I && T.period==j)).length then (1:ℚ) else 0)) =
        (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
          (if ¬(g≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<c) then (1:ℚ) else 0)) := by
      apply List.map_congr_left
      intro I hI
      have hp := hpoint I hI
      simp only [if_pos hk] at hp
      simp only [hp]
    rw [he]
    exact proxyMass_complement_interval_sum D M u j x g c hx
      (Or.inr (by simp [g,armHigherResidueCuts])) (Or.inr (by simp [c,g,armHigherResidueCuts]))
  · by_cases ht : j<Q.principalPeriods+Q.alternatingPeriods
    · rw [if_neg hk,if_pos ht]
      have he : (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
          (if 0<((armHigherPivotTypes D M u x Q).1.filter
            (fun T => T.cell==I && T.period==j)).length then (1:ℚ) else 0)) =
          (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
            (if ¬(g≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<d) then (1:ℚ) else 0)) := by
        apply List.map_congr_left
        intro I hI
        have hp := hpoint I hI
        simp only [if_neg hk,if_pos ht] at hp
        simp only [hp]
      rw [he]
      exact proxyMass_complement_interval_sum D M u j x g d hx
        (Or.inr (by simp [g,armHigherResidueCuts])) (Or.inr (by simp [d,c,g,armHigherResidueCuts]))
    · rw [if_neg hk,if_neg ht]
      have he : (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
          (if 0<((armHigherPivotTypes D M u x Q).1.filter
            (fun T => T.cell==I && T.period==j)).length then (1:ℚ) else 0)) =
          (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
            (if g≤(j:ℚ)*x+armHigherCellMid I ∧ (j:ℚ)*x+armHigherCellMid I<d then (1:ℚ) else 0)) := by
        apply List.map_congr_left
        intro I hI
        have hp := hpoint I hI
        simp only [if_neg hk,if_neg ht] at hp
        simp only [hp]
      rw [he]
      exact proxyMass_interval_sum D M u j x g d hx
        (Or.inr (by simp [g,armHigherResidueCuts])) (Or.inr (by simp [d,c,g,armHigherResidueCuts]))

/-- Presence is charged once per cell, including two-orientation periods. -/
theorem armHigherProxy_presence_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u j : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let overlap (a b : ℚ) := max 0 (min x (b-(j:ℚ)*x)-max 0 (a-(j:ℚ)*x))
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if 0<((armHigherPivotTypes D M u x Q).1.filter
        (fun T => T.cell==I && T.period==j)).length then (1:ℚ) else 0))).sum =
      if j<Q.principalPeriods then x-overlap g c
      else if j<Q.principalPeriods+Q.alternatingPeriods then x-overlap g d
      else overlap g d := by
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  have hs := (armModeRankSuffix_pos M hM).le
  apply proxyMass_presence_width D M u j x Q hx hs
  have hc := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one ((armModeRankMove M 1+1)/x))
  have hcases := proxyMass_present_cases D M u x Q hQ
  dsimp only at hcases
  rcases hcases with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · refine Or.inr ?_
    dsimp only
    push_cast
    exact hc.le
  · refine Or.inr ?_
    dsimp only
    push_cast
    exact hc.le

private theorem proxyMass_present_even (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    Q.alternatingPeriods%2=0 := by
  have hcases := proxyMass_present_cases D M u x Q hQ
  dsimp only at hcases
  rcases hcases with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> dsimp only <;> omega

private theorem proxyMass_cell_imbalance (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (hx : 0<x) (hy : 0≤armHigherCellMid I) (hs : 0≤armModeRankSuffix M)
    (hEven : Q.alternatingPeriods%2=0) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    abs (((proxyMass_orientation_rows M x Q number I false).length:ℚ)-
      ((proxyMass_orientation_rows M x Q number I true).length:ℚ)) =
      (((⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊-
        ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊)%2:ℕ):ℚ) := by
  dsimp only
  let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
  let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
    (Q.principalPeriods+Q.alternatingPeriods)
  have hCD : C≤D := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hDn : D≤number := (proxyMass_ceil_bound _ _ _ hx hy).trans (le_max_left _ _)
  have hTn : Q.principalPeriods+Q.alternatingPeriods≤number := le_max_right _ _
  have htail : ((List.range number).map (fun j =>
      if Q.principalPeriods≤j ∧ j<Q.principalPeriods+Q.alternatingPeriods
        then (if j%2=0 then (1:ℚ) else -1) else 0)).sum=0 := by
    rw [proxyMass_range_between_sum _ number Q.principalPeriods
      (Q.principalPeriods+Q.alternatingPeriods) (Nat.le_add_right _ _) hTn,
      proxyMass_alternating_prefix,proxyMass_alternating_prefix]
    have hmod : (Q.principalPeriods+Q.alternatingPeriods)%2=Q.principalPeriods%2 := by omega
    rw [hmod]
    simp
  have hdiff : ((proxyMass_orientation_rows M x Q number I false).length:ℚ)-
      ((proxyMass_orientation_rows M x Q number I true).length:ℚ) =
      ((List.range number).map (fun j => if C≤j ∧ j<D then
        (if j%2=0 then (1:ℚ) else -1) else 0)).sum := by
    rw [proxyMass_orientation_difference]
    simp_rw [proxyMass_period_difference]
    simp only [armHigherRowParity,Bool.false_eq_true,ite_false,Nat.add_zero,beq_iff_eq,decide_eq_true_eq]
    rw [proxyMass_sum_sub,htail,sub_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    have hc := proxyMass_ceil_period (armModeRankMove M 1+1) (armHigherCellMid I) x hx j
    have hd := proxyMass_ceil_period (armModeRankMove M 1+1+2*armModeRankSuffix M) (armHigherCellMid I) x hx j
    have he : (armModeRankMove M 1+1≤(j:ℚ)*x+armHigherCellMid I ∧
        (j:ℚ)*x+armHigherCellMid I<armModeRankMove M 1+1+2*armModeRankSuffix M) ↔ C≤j ∧ j<D := by
      constructor
      · intro h
        exact ⟨hc.mpr h.1,Nat.lt_of_not_ge (fun hh => (not_le.mpr h.2) (hd.mp hh))⟩
      · intro h
        exact ⟨hc.mp h.1,lt_of_not_ge (fun hh => (not_le.mpr h.2) (hd.mpr hh))⟩
    simp only [he]
  rw [hdiff]
  exact proxyMass_alternating_interval number C D hCD hDn

private theorem proxyMass_imbalance_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hM : M.Covers D.shifts)
    (hx : 0<x) (hEven : Q.alternatingPeriods%2=0) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)/2 *
      abs (((proxyMass_orientation_rows M x Q number I false).length:ℚ)-
        ((proxyMass_orientation_rows M x Q number I true).length:ℚ)))).sum =
      abs (armModeRankSuffix M-x*(⌊armModeRankSuffix M/x+1/2⌋:ℚ)) := by
  dsimp only
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have he : (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)/2 *
      abs (((proxyMass_orientation_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I false).length:ℚ)-
        ((proxyMass_orientation_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I true).length:ℚ))) =
      (armHigherResidueCells D M u x).map (fun I =>
        ((I.hi-I.lo)*(((⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊-
          ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊)%2:ℕ):ℚ))*(1/2)) := by
    apply List.map_congr_left
    intro I hI
    obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
    have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
    rw [proxyMass_cell_imbalance M x Q I hx hy hs hEven]
    ring
  rw [he,proxyMass_sum_mul]
  have hw := proxyMass_odd_width D M u (armModeRankMove M 1+1)
    (armModeRankMove M 1+1+2*armModeRankSuffix M) x (by linarith) (by linarith) hx
    (Or.inr (by simp [armHigherResidueCuts])) (Or.inr (by simp [armHigherResidueCuts]))
  have hlen : (armModeRankMove M 1+1+2*armModeRankSuffix M-(armModeRankMove M 1+1))/2=armModeRankSuffix M := by ring
  rw [hlen] at hw
  simpa only [div_eq_mul_inv,one_mul] using hw

private theorem proxyMass_strip_no_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u k l : ℕ) (x g c d : ℚ) (hx : 0<x) (I : ArmHigherResidueCell)
    (hI : I∈armHigherResidueCells D M u x)
    (hg : armHigherResidue x g=0 ∨ armHigherResidue x g∈armHigherResidueCuts D M x)
    (hc : armHigherResidue x c=0 ∨ armHigherResidue x c∈armHigherResidueCuts D M x)
    (hd : armHigherResidue x d=0 ∨ armHigherResidue x d∈armHigherResidueCuts D M x) :
    (max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))≤I.lo ∨
      I.hi≤max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))) ∧
    (min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)≤I.lo ∨
      I.hi≤min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)) := by
  have hgn := proxyMass_shift_no_cut D M u hx hI g 0 hg
  have hcn := proxyMass_shift_no_cut D M u hx hI c (-(k:ℤ)) hc
  have hdn := proxyMass_shift_no_cut D M u hx hI d (-(l:ℤ)) hd
  have hcu := proxyMass_shift_no_cut D M u hx hI c (1-(k:ℤ)) hc
  have hdu := proxyMass_shift_no_cut D M u hx hI d (1-(l:ℤ)) hd
  simp only [Int.cast_zero,zero_mul,add_zero] at hgn
  simp only [Int.cast_neg,Int.cast_natCast,neg_mul,←sub_eq_add_neg] at hcn hdn
  have hce : c+((1-(k:ℤ):ℤ):ℚ)*x=c-((k:ℚ)-1)*x := by push_cast; ring
  have hde : d+((1-(l:ℤ):ℤ):ℚ)*x=d-((l:ℚ)-1)*x := by push_cast; ring
  rw [hce] at hcu
  rw [hde] at hdu
  exact ⟨proxyMass_max_no_cut I _ _ hgn (proxyMass_max_no_cut I _ _ hcn hdn),
    proxyMass_min_no_cut I _ _ hcu hdu⟩

private theorem proxyMass_sector_strips_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u k l : ℕ) (x g c d R : ℚ) (sector : Bool) (hx : 0<x) (hc0 : 0≤c) (hd0 : 0≤d)
    (hg : armHigherResidue x g=0 ∨ armHigherResidue x g∈armHigherResidueCuts D M x)
    (hc : armHigherResidue x c=0 ∨ armHigherResidue x c∈armHigherResidueCuts D M x)
    (hd : armHigherResidue x d=0 ∨ armHigherResidue x d∈armHigherResidueCuts D M x)
    (hR : ∀ I∈armHigherResidueCells D M u x, R≤I.lo ∨ I.hi≤R) :
    let lo := max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))
    let hi := min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
        ⌈(d-armHigherCellMid I)/x⌉₊=l ∧ decide (R≤armHigherCellMid I)=sector then (1:ℚ) else 0))).sum =
    max 0 (min x (if sector then hi else min hi R)-max 0 (if sector then max lo R else lo)) := by
  dsimp only
  rw [←armHigherResidueCells_clip_sum D M u x
    (if sector then max (max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))) R
      else max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x)))
    (if sector then min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
      else min (min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)) R) hx]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  obtain ⟨_,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hm : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
  obtain ⟨hl,hh⟩ := proxyMass_strip_no_cut D M u k l x g c d hx I hI hg hc hd
  have hlo : (if sector then max (max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))) R
      else max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x)))≤I.lo ∨
    I.hi≤(if sector then max (max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))) R
      else max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))) := by
    cases sector
    · simpa using hl
    · simpa using proxyMass_max_no_cut I _ _ hl (hR I hI)
  have hhiCut : (if sector then min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
      else min (min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)) R)≤I.lo ∨
    I.hi≤(if sector then min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
      else min (min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)) R) := by
    cases sector
    · simpa using proxyMass_min_no_cut I _ _ hh (hR I hI)
    · simpa using hh
  have he : (g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
      ⌈(d-armHigherCellMid I)/x⌉₊=l ∧ decide (R≤armHigherCellMid I)=sector) ↔
      (if sector then max (max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))) R
        else max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x)))≤armHigherCellMid I ∧
      armHigherCellMid I<(if sector then min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
        else min (min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)) R) := by
    rw [proxyMass_ceil_strip c x _ k hc0 hx hm,proxyMass_ceil_strip d x _ l hd0 hx hm]
    cases sector <;> simp only [Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq,
      decide_eq_false_iff_not,not_le,max_le_iff,lt_min_iff] <;> tauto
  simp only [he]
  exact proxyMass_interval_indicator I _ _ hlt hlo hhiCut

private theorem proxyMass_degree_solo_census (A C D : ℕ) (hCD : C≤D) :
    2*A+(2-C)+(C-2)+(D-2)+(2-D)=1 ↔
      A=0 ∧ ((C=1 ∧ D=2) ∨ (C=2 ∧ D=3)) := by
  omega

private theorem proxyMass_ceil_zero (t y x : ℚ) (hx : 0<x) :
    ⌈(t-y)/x⌉₊=0 ↔ t≤y := by
  have h := proxyMass_ceil_period t y x hx 0
  simpa only [Nat.le_zero,Nat.cast_zero,zero_mul,zero_add] using h

/-- Parity-count imbalance is the exact no-low gain on every present shape. -/
theorem armHigherProxy_imbalance_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let rows := (armHigherPivotTypes D M u x Q).1
    let n0 (I : ArmHigherResidueCell) := (rows.filter (fun T => T.cell==I && T.parity==false)).length
    let n1 (I : ArmHigherResidueCell) := (rows.filter (fun T => T.cell==I && T.parity==true)).length
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)/2 *
      abs ((n0 I:ℚ)-(n1 I:ℚ)))).sum =
      abs (armModeRankSuffix M-x*(⌊armModeRankSuffix M/x+1/2⌋:ℚ)) := by
  dsimp only
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
    (Q.principalPeriods+Q.alternatingPeriods)
  calc
    _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)/2 *
        abs (((proxyMass_orientation_rows M x Q number I false).length:ℚ)-
          ((proxyMass_orientation_rows M x Q number I true).length:ℚ)))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro I hI
      rw [proxyMass_global_orientation D M u x Q I false hI,
        proxyMass_global_orientation D M u x Q I true hI]
    _ = _ := proxyMass_imbalance_width D M u x Q hM hx (proxyMass_present_even D M u x Q hQ)

private theorem proxyMass_rows_split_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (f : ArmHigherResidualType → ℚ) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    ((armHigherPivotTypes D M u x Q).1.map f).sum =
      ((armHigherResidueCells D M u x).map (fun I =>
        ((proxyMass_cell_rows M x Q number I).map f).sum)).sum := by
  change (((armHigherResidueCells D M u x).flatMap (proxyMass_cell_rows M x Q
    (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)))).map f).sum = _
  simp only [List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]

private theorem proxyMass_true_seam_no_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hx : 0<x) (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) :
    let R := if D.shifts.contains (1/2) then
      armHigherResidue x (x/2+armModeRankMove M 1-armModeRankMove M (1/2)) else x
    R≤I.lo ∨ I.hi≤R := by
  cases h : D.shifts.contains (1/2)
  · simp only [h,Bool.false_eq_true,ite_false]
    exact Or.inr (armHigherResidueCells_bounds D M u hx hI).2.2
  · simp only [h,ite_true]
    apply armHigherResidueCells_no_cut D M u hx hI
    unfold armHigherResidueCuts
    apply List.mem_map.mpr
    refine ⟨_,List.mem_append.mpr (Or.inr ?_),rfl⟩
    simp only [h,ite_true,List.mem_singleton]

private theorem proxyMass_prefix_cell_count (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (hx : 0<x)
    (hy : 0≤armHigherCellMid I) (hs : 0≤armModeRankSuffix M)
    (hCK : ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊≤Q.principalPeriods)
    (hshape : Q.alternatingPeriods=0 ∨ Q.principalPeriods≤
      ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊) :
    let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
    let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
    let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
    let K := Q.principalPeriods
    let T := K+Q.alternatingPeriods
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) T
    (proxyMass_cell_rows M x Q number I).length=2*A+(K-C)+(D-T)+(T-D) := by
  dsimp only
  rw [proxyMass_cell_length]
  have hAC := proxyMass_ceil_mono (armModeRankMove M 1) (armModeRankMove M 1+1)
    (armHigherCellMid I) x hx (by linarith)
  have hCD := proxyMass_ceil_mono (armModeRankMove M 1+1)
    (armModeRankMove M 1+1+2*armModeRankSuffix M) (armHigherCellMid I) x hx (by linarith)
  rw [proxyMass_factor_census M x Q I hx hy hs (hAC.trans hCK) (Or.inr hCK),
    Nat.sub_eq_zero_of_le hCK,mul_zero,add_zero,proxyMass_prefix_count _ _ _ _ _ hCK hCD hshape]

/-- The exact solo strip split by P1's literal half-arm sector predicate. -/
theorem armHigherProxy_solo_sector_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u k l : ℕ) (x : ℚ) (sector : Bool) (hM : M.Covers D.shifts) (hx : 0<x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let R := if D.shifts.contains (1/2) then
      armHigherResidue x (x/2+g-armModeRankMove M (1/2)) else x
    let lo := max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))
    let hi := min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
        ⌈(d-armHigherCellMid I)/x⌉₊=l ∧ decide (R≤armHigherCellMid I)=sector then (1:ℚ) else 0))).sum =
    max 0 (min x (if sector then hi else min hi R)-max 0 (if sector then max lo R else lo)) := by
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  apply proxyMass_sector_strips_sum D M u k l x _ _ _ _ sector hx (by linarith) (by linarith)
    (Or.inr (by simp [armHigherResidueCuts])) (Or.inr (by simp [armHigherResidueCuts]))
    (Or.inr (by simp [armHigherResidueCuts]))
  intro I hI
  exact proxyMass_true_seam_no_cut D M u x hx I hI

private theorem proxyMass_target_parity_sum (ts : List ArmHigherResidualType)
    (j : ℕ) (base v0 v1 : ℚ) :
    (ts.map (fun T => if T.period=j then (if T.parity then v1 else v0) else base)).sum =
      base*(ts.length:ℚ) +
      ((ts.filter (fun T => !T.parity && (T.period==j))).length:ℚ)*(v0-base) +
      ((ts.filter (fun T => T.parity && (T.period==j))).length:ℚ)*(v1-base) := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    cases hb : T.parity <;> by_cases hj : T.period=j <;> simp [hb,hj,ih] <;> ring

private theorem proxyMass_zeroLow_arith (n0 n1 q0 q1 : ℕ) (penalty exception : Bool)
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

private theorem proxyMass_halfLow_arith (n0 n1 q0 q1 : ℕ) (exception : Bool)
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

private theorem proxyMass_sum_mul_left {α : Type} (ts : List α) (f : α → ℚ) (a : ℚ) :
    (ts.map (fun t => a*f t)).sum = a*(ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- The nonexceptional no-low coordinate description implies its actual mass
cost. The premise is pointwise on coordinates, never a weighted-sum premise. -/
private theorem proxyMass_cell_not_parity (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) :
    (proxyMass_cell_rows M x Q number I).filter (fun T => !T.parity) =
      proxyMass_orientation_rows M x Q number I false := by
  have hp : (fun T : ArmHigherResidualType => !T.parity)=(fun T => T.parity==false) := by
    funext T
    cases T.parity <;> rfl
  exact (congrArg (fun p => (proxyMass_cell_rows M x Q number I).filter p) hp).trans
    (proxyMass_cell_orientation M x Q number I false)

private theorem proxyMass_cell_true_parity (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) :
    (proxyMass_cell_rows M x Q number I).filter (fun T => T.parity) =
      proxyMass_orientation_rows M x Q number I true := by
  have hp : (fun T : ArmHigherResidualType => T.parity)=(fun T => T.parity==true) := by
    funext T
    cases T.parity <;> rfl
  exact (congrArg (fun p => (proxyMass_cell_rows M x Q number I).filter p) hp).trans
    (proxyMass_cell_orientation M x Q number I true)

private theorem proxyMass_noLow_profile_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (f : ArmHigherResidualType → ℚ)
    (hM : M.Covers D.shifts) (hx : 0<x) (hEven : Q.alternatingPeriods%2=0)
    (hProfile : ∀ I∈armHigherResidueCells D M u x,
      ∀ T∈proxyMass_cell_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I,
      let ts := proxyMass_cell_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I
      let n0 := (ts.filter (fun S => !S.parity)).length
      let n1 := (ts.filter (fun S => S.parity)).length
      f T = if T.parity then (if n1<n0 then 4 else 2) else (if n0≤n1 then 4 else 2)) :
    ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*f T)).sum =
      3*((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum-
        abs (armModeRankSuffix M-x*(⌊armModeRankSuffix M/x+1/2⌋:ℚ)) := by
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
    (Q.principalPeriods+Q.alternatingPeriods)
  let ts (I : ArmHigherResidueCell) := proxyMass_cell_rows M x Q number I
  have hcell (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) :
      ((ts I).map (fun T => armHigherTypeMass T*f T)).sum =
      3*((ts I).map armHigherTypeMass).sum-(I.hi-I.lo)/2 *
        abs ((((ts I).filter (fun T => !T.parity)).length:ℚ)-
          (((ts I).filter (fun T => T.parity)).length:ℚ)) := by
    have he : (ts I).map (fun T => armHigherTypeMass T*f T) =
        (ts I).map (fun T => armHigherTypeMass T*
          (if T.parity then
            (if ((ts I).filter (fun S => S.parity)).length<((ts I).filter (fun S => !S.parity)).length then 4 else 2)
          else (if ((ts I).filter (fun S => !S.parity)).length≤((ts I).filter (fun S => S.parity)).length then 4 else 2))) := by
      apply List.map_congr_left
      intro T hT
      rw [hProfile I hI T hT]
    rw [he]
    simpa only [Bool.false_eq_true,ite_false,mul_zero,sub_zero] using
      (proxyMass_noLow_cell_cost (ts I) I false
        (fun T hT => proxyMass_cell_rows_coords M x Q number I T hT))
  rw [proxyMass_rows_split_sum]
  have he : (armHigherResidueCells D M u x).map (fun I =>
      ((ts I).map (fun T => armHigherTypeMass T*f T)).sum) =
    (armHigherResidueCells D M u x).map (fun I =>
      3*((ts I).map armHigherTypeMass).sum-(I.hi-I.lo)/2 *
        abs ((((ts I).filter (fun T => !T.parity)).length:ℚ)-
          (((ts I).filter (fun T => T.parity)).length:ℚ))) := by
    apply List.map_congr_left
    exact hcell
  rw [he,proxyMass_sum_sub,proxyMass_sum_mul_left]
  have hm := proxyMass_rows_split_sum D M u x Q armHigherTypeMass
  rw [←hm]
  have hp0 : (fun T : ArmHigherResidualType => !T.parity)=(fun T => T.parity==false) := by
    funext T
    cases T.parity <;> rfl
  have hp1 : (fun T : ArmHigherResidualType => T.parity)=(fun T => T.parity==true) := by
    funext T
    cases T.parity <;> rfl
  have hd : ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)/2 *
        abs ((((ts I).filter (fun T => !T.parity)).length:ℚ)-
          (((ts I).filter (fun T => T.parity)).length:ℚ)))).sum =
      abs (armModeRankSuffix M-x*(⌊armModeRankSuffix M/x+1/2⌋:ℚ)) := by
    simpa only [ts,proxyMass_cell_not_parity,proxyMass_cell_true_parity] using
      (proxyMass_imbalance_width D M u x Q hM hx hEven)
  rw [hd]

private theorem proxyMass_target_parity_cost (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (j : ℕ) (base v0 v1 : ℚ) (hcell : ∀ T∈ts,T.cell=I) :
    (ts.map (fun T => armHigherTypeMass T*
      (if T.period=j then (if T.parity then v1 else v0) else base))).sum =
      base*(ts.map armHigherTypeMass).sum+(I.hi-I.lo)/2 *
        (((ts.filter (fun T => !T.parity && (T.period==j))).length:ℚ)*(v0-base) +
         ((ts.filter (fun T => T.parity && (T.period==j))).length:ℚ)*(v1-base)) := by
  rw [proxyMass_weighted_cell ts I _ hcell,proxyMass_target_parity_sum]
  have hm := proxyMass_weighted_cell ts I (fun _ => (1:ℚ)) hcell
  simp only [mul_one,proxyMass_sum_ones] at hm
  rw [hm]
  ring

private theorem proxyMass_cell_target_bounds (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (number : ℕ) (I : ArmHigherResidueCell) (j : ℕ) :
    let ts := proxyMass_cell_rows M x Q number I
    let n0 := (ts.filter (fun T => !T.parity)).length
    let n1 := (ts.filter (fun T => T.parity)).length
    let q0 := (ts.filter (fun T => !T.parity && (T.period==j))).length
    let q1 := (ts.filter (fun T => T.parity && (T.period==j))).length
    q0≤1 ∧ q1≤1 ∧ q0≤n0 ∧ q1≤n1 := by
  dsimp only
  have hp0 : (fun T : ArmHigherResidualType => !T.parity)=(fun T => T.parity==false) := by
    funext T
    cases T.parity <;> rfl
  have hp1 : (fun T : ArmHigherResidualType => T.parity)=(fun T => T.parity==true) := by
    funext T
    cases T.parity <;> rfl
  have hf0 : (proxyMass_cell_rows M x Q number I).filter (fun T => !T.parity && (T.period==j)) =
      ((proxyMass_cell_rows M x Q number I).filter (fun T => !T.parity)).filter (fun T => T.period==j) := by
    simp only [List.filter_filter,Bool.and_comm]
  have hf1 : (proxyMass_cell_rows M x Q number I).filter (fun T => T.parity && (T.period==j)) =
      ((proxyMass_cell_rows M x Q number I).filter (fun T => T.parity)).filter (fun T => T.period==j) := by
    simp only [List.filter_filter,Bool.and_comm]
  rw [hf0,hf1,proxyMass_cell_not_parity,proxyMass_cell_true_parity]
  exact ⟨proxyMass_orientation_period_length M x Q number I false j,
    proxyMass_orientation_period_length M x Q number I true j,
    List.length_filter_le _ _,List.length_filter_le _ _⟩

private theorem proxyMass_cell_balance (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (hx : 0<x) (hy : 0≤armHigherCellMid I) (hs : 0≤armModeRankSuffix M)
    (hEven : Q.alternatingPeriods%2=0) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    let ts := proxyMass_cell_rows M x Q number I
    let n0 := (ts.filter (fun T => !T.parity)).length
    let n1 := (ts.filter (fun T => T.parity)).length
    n0≤n1+1 ∧ n1≤n0+1 := by
  dsimp only
  have hp0 : (fun T : ArmHigherResidualType => !T.parity)=(fun T => T.parity==false) := by
    funext T
    cases T.parity <;> rfl
  have hp1 : (fun T : ArmHigherResidualType => T.parity)=(fun T => T.parity==true) := by
    funext T
    cases T.parity <;> rfl
  rw [proxyMass_cell_not_parity,proxyMass_cell_true_parity]
  have hi := proxyMass_cell_imbalance M x Q I hx hy hs hEven
  dsimp only at hi
  have ho : (((⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊-
      ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊)%2:ℕ):ℚ)≤1 := by
    exact_mod_cast (show (⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊-
      ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊)%2≤1 from by omega)
  have hb := abs_le.mp (hi.trans_le ho)
  constructor
  · exact_mod_cast (show
      ((proxyMass_orientation_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I false).length:ℚ)≤
      ((proxyMass_orientation_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I true).length:ℚ)+1 from by linarith [hb.2])
  · exact_mod_cast (show
      ((proxyMass_orientation_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I true).length:ℚ)≤
      ((proxyMass_orientation_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I false).length:ℚ)+1 from by linarith [hb.1])

private theorem proxyMass_max_signed (E a b : ℚ) :
    max (-max 0 (E-a)) (-max 0 (E-b)) = -max 0 (E-max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (neg_le_neg (max_le_max_left 0 (sub_le_sub_left h E)))]
  · rw [max_eq_left h,max_eq_left (neg_le_neg (max_le_max_left 0 (sub_le_sub_left h E)))]

private theorem proxyMass_fold_signed (gs : List ℚ) (E s : ℚ) :
    gs.foldl (fun a g => max a (-max 0 (E-g))) (-max 0 (E-s)) =
      -max 0 (E-gs.foldl max s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [proxyMass_max_signed]
    exact ih (max s g)

private theorem proxyMass_signed_min (E g : ℚ) : -max 0 (E-g)=min 0 (g-E) := by
  by_cases h : E≤g
  · rw [max_eq_left (sub_nonpos.mpr h),neg_zero,min_eq_left (sub_nonneg.mpr h)]
  · have hh : g≤E := le_of_not_ge h
    rw [max_eq_right (sub_nonneg.mpr hh),min_eq_right (sub_nonpos.mpr hh)]
    ring

private theorem proxyMass_fold_max_ge_seed (gs : List ℚ) (s : ℚ) : s≤gs.foldl max s := by
  induction gs generalizing s with
  | nil => exact le_rfl
  | cons g gs ih => exact (le_max_left _ _).trans (ih _)

private theorem proxyMass_fold_max_ge_mem (gs : List ℚ) (s g : ℚ) (hg : g∈gs) :
    g≤gs.foldl max s := by
  induction gs generalizing s with
  | nil => simp at hg
  | cons a gs ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (le_max_right _ _).trans (proxyMass_fold_max_ge_seed gs _)
    · exact ih _ hg

private theorem proxyMass_fold_max_le (gs : List ℚ) (s b : ℚ) (hs : s≤b)
    (hg : ∀ g∈gs,g≤b) : gs.foldl max s≤b := by
  induction gs generalizing s with
  | nil => exact hs
  | cons g gs ih =>
    exact ih (max s g) (max_le hs (hg g (by simp)))
      (fun a ha => hg a (List.mem_cons_of_mem g ha))

private theorem proxyMass_fold_max_congr (as bs : List ℚ) (s : ℚ)
    (hab : ∀ a∈as,a≤s ∨ ∃ b∈bs,a≤b)
    (hba : ∀ b∈bs,b≤s ∨ ∃ a∈as,b≤a) :
    as.foldl max s=bs.foldl max s := by
  apply le_antisymm
  · apply proxyMass_fold_max_le as s _ (proxyMass_fold_max_ge_seed bs s)
    intro a ha
    rcases hab a ha with h | ⟨b,hb,h⟩
    · exact h.trans (proxyMass_fold_max_ge_seed bs s)
    · exact h.trans (proxyMass_fold_max_ge_mem bs s b hb)
  · apply proxyMass_fold_max_le bs s _ (proxyMass_fold_max_ge_seed as s)
    intro b hb
    rcases hba b hb with h | ⟨a,ha,h⟩
    · exact h.trans (proxyMass_fold_max_ge_seed as s)
    · exact h.trans (proxyMass_fold_max_ge_mem as s a ha)

private theorem proxyMass_target_count_le (ts : List ArmHigherResidualType) (j : ℕ) :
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

private theorem proxyMass_cell_mass_parity (ts : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (hcell : ∀ T∈ts,T.cell=I) :
    (ts.map armHigherTypeMass).sum=(I.hi-I.lo)/2 *
      (((ts.filter (fun T => !T.parity)).length:ℚ)+((ts.filter (fun T => T.parity)).length:ℚ)) := by
  have hm := proxyMass_weighted_cell ts I (fun _ => (1:ℚ)) hcell
  simp only [mul_one,proxyMass_sum_ones] at hm
  have hn := proxyMass_parity_sum ts 1 1
  simp only [ite_self,proxyMass_sum_ones,mul_one] at hn
  rw [hm,hn]

private theorem proxyMass_zeroLow_cell_cost (ts : List ArmHigherResidualType)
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
  rw [proxyMass_target_parity_cost ts I j 4 _ _ hcell,proxyMass_cell_mass_parity ts I hcell]
  have hle := proxyMass_target_count_le ts j
  have ha := proxyMass_zeroLow_arith
    (ts.filter (fun T => !T.parity)).length (ts.filter (fun T => T.parity)).length
    (ts.filter (fun T => !T.parity && (T.period==j))).length
    (ts.filter (fun T => T.parity && (T.period==j))).length
    penalty exception hq0 hq1 hle.1 hle.2 hb0 hb1
  dsimp only at ha
  linear_combination ((I.hi-I.lo)/2)*ha

private theorem proxyMass_halfLow_cell_cost (ts : List ArmHigherResidualType)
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
  rw [proxyMass_target_parity_cost ts I j 3 _ _ hcell,proxyMass_cell_mass_parity ts I hcell]
  have hle := proxyMass_target_count_le ts j
  have ha := proxyMass_halfLow_arith
    (ts.filter (fun T => !T.parity)).length (ts.filter (fun T => T.parity)).length
    (ts.filter (fun T => !T.parity && (T.period==j))).length
    (ts.filter (fun T => T.parity && (T.period==j))).length
    exception hq0 hq1 hle.1 hle.2 hb0 hb1
  dsimp only at ha
  linear_combination ((I.hi-I.lo)/2)*ha

private theorem proxyMass_any_target (ts : List ArmHigherResidualType) (j : ℕ) :
    ts.any (fun T => T.period==j) = decide (0<(ts.filter (fun T => T.period==j)).length) := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    by_cases h : T.period=j <;> simp [h,ih]

private theorem proxyMass_any_non_target (ts : List ArmHigherResidualType) (j : ℕ) :
    ts.any (fun T => T.period != j) = decide ((ts.filter (fun T => T.period==j)).length<ts.length) := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    by_cases h : T.period=j
    · simp [h,ih]
    · have hle : (ts.filter (fun T => T.period==j)).length≤ts.length := List.length_filter_le _ _
      simp [h,ih,show (ts.filter (fun T => T.period==j)).length<ts.length+1 from by omega]

private theorem proxyMass_parity_length (ts : List ArmHigherResidualType) :
    ts.length=(ts.filter (fun T => !T.parity)).length+(ts.filter (fun T => T.parity)).length := by
  induction ts with
  | nil => simp
  | cons T ts ih => cases hb : T.parity <;> simp [hb,ih] <;> omega

private theorem proxyMass_target_total (ts : List ArmHigherResidualType) (j : ℕ) :
    (ts.filter (fun T => T.period==j)).length =
      (ts.filter (fun T => !T.parity && (T.period==j))).length+
      (ts.filter (fun T => T.parity && (T.period==j))).length := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    cases hb : T.parity <;> by_cases hj : T.period=j <;> simp [hb,hj,ih] <;> omega

private theorem proxyMass_all_target (ts : List ArmHigherResidualType) (j : ℕ) :
    ts.all (fun T => T.period==j)=decide ((ts.filter (fun T => T.period==j)).length=ts.length) := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    by_cases h : T.period=j
    · simp [h,ih]
    · have hl : (ts.filter (fun T => T.period==j)).length≤ts.length := List.length_filter_le _ _
      simp [h,show (ts.filter (fun T => T.period==j)).length≠ts.length+1 from by omega]

private theorem proxyMass_pure_min_arith (n0 n1 q0 q1 : ℕ)
    (hq0 : q0≤1) (hq1 : q1≤1) (h0 : q0≤n0) (h1 : q1≤n1) :
    (if q0+q1=n0+n1 then min n0 n1 else 0) =
      if 0<q0 ∧ 0<q1 ∧ n0+n1=2 then 1 else 0 := by
  split_ifs <;> omega

private theorem proxyMass_pure_min (ts : List ArmHigherResidualType) (j : ℕ)
    (hq0 : (ts.filter (fun T => !T.parity && (T.period==j))).length≤1)
    (hq1 : (ts.filter (fun T => T.parity && (T.period==j))).length≤1) :
    (if ts.all (fun T => T.period==j) then
      min (ts.filter (fun T => !T.parity)).length (ts.filter (fun T => T.parity)).length else 0) =
    (if 0<(ts.filter (fun T => !T.parity && (T.period==j))).length ∧
        0<(ts.filter (fun T => T.parity && (T.period==j))).length ∧ ts.length=2 then 1 else 0) := by
  rw [proxyMass_all_target ts j,proxyMass_target_total ts j,proxyMass_parity_length ts]
  simp only [decide_eq_true_eq]
  have hl := proxyMass_target_count_le ts j
  exact proxyMass_pure_min_arith _ _ _ _ hq0 hq1 hl.1 hl.2

private theorem proxyMass_degree_cell_count (M : TranslatedArmMode) (x : ℚ)
    (I : ArmHigherResidueCell) (hx : 0<x) (hy : 0≤armHigherCellMid I)
    (hs : 0≤armModeRankSuffix M) (hA : ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊≤2) :
    let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
    let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
    let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2
    (proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I).length =
      2*A+(2-C)+(C-2)+(D-2)+(2-D) := by
  dsimp only
  rw [proxyMass_cell_length]
  let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
  let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
  let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
  have hCD : C≤D := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hf := proxyMass_factor_census M x ⟨.degreeOne,2,0,1⟩ I hx hy hs hA (Or.inl rfl)
  dsimp only at hf
  change _ = 2*A+2*(C-2)+(min 2 D-C)+(D-max C 2)+2*(2-D)+(2-max 2 D) at hf
  rw [Nat.sub_eq_zero_of_le (le_max_left 2 D),add_zero,
    proxyMass_degreeOne_count A C D hCD] at hf
  exact hf

private theorem proxyMass_degree_pure_count (A C D n : ℕ) (hAC : A≤C) (hCD : C≤D)
    (hn : n=2*A+(2-C)+(C-2)+(D-2)+(2-D)) :
    (D≤1 ∧ n=2) ↔ A=0 ∧ C=1 ∧ D=1 := by omega

private theorem proxyMass_degree_half_count (A C D n : ℕ) (hAC : A≤C) (hCD : C≤D)
    (hn : n=2*A+(2-C)+(C-2)+(D-2)+(2-D)) :
    (D≤1 ∧ n≤3) ↔ A=0 ∧ D=1 := by omega

private theorem proxyMass_degree_period1_factor (M : TranslatedArmMode) (x : ℚ)
    (I : ArmHigherResidueCell) (hx : 0<x) (hy : 0≤armHigherCellMid I)
    (hs : 0≤armModeRankSuffix M) (hgx : armModeRankMove M 1<x) :
    foldChargeRowFactor M x ⟨.degreeOne,2,0,1⟩ I 1=2 ↔
      ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊≤1 := by
  rw [proxyMass_ceil_period _ _ _ hx 1]
  simp only [Nat.cast_one,one_mul,foldChargeRowFactor,
    show (1:ℕ)<2 from by decide,ite_true,decide_eq_true_eq]
  let g := armModeRankMove M 1
  let c := g+1
  let d := c+2*armModeRankSuffix M
  let node := x+armHigherCellMid I
  change ((if g≤node ∧ node<c then 0 else if c≤node ∧ node<d then 1 else 2):ℕ)=2 ↔ d≤node
  have hg : g≤node := by dsimp [g,node]; linarith
  have hcd : c≤d := by dsimp [d]; linarith
  by_cases hd : d≤node
  · have hc : ¬(g≤node ∧ node<c) := by
      intro h
      exact (not_lt.mpr (hcd.trans hd)) h.2
    have hsuf : ¬(c≤node ∧ node<d) := by intro h; linarith [h.2]
    simp [hc,hsuf,hd]
  · by_cases hc : node<c
    · simp [show g≤node ∧ node<c from ⟨hg,hc⟩,hd]
    · have hsuf : c≤node ∧ node<d := ⟨le_of_not_gt hc,lt_of_not_ge hd⟩
      simp [show ¬(g≤node ∧ node<c) from (by intro h; exact hc h.2),hsuf,hd]

private theorem proxyMass_degree_both1 (M : TranslatedArmMode) (x : ℚ)
    (I : ArmHigherResidueCell) (hx : 0<x) (hy : 0≤armHigherCellMid I)
    (hs : 0≤armModeRankSuffix M) (hgx : armModeRankMove M 1<x) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2
    let ts := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
    (0<(ts.filter (fun T => !T.parity && (T.period==1))).length ∧
      0<(ts.filter (fun T => T.parity && (T.period==1))).length) ↔
      ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊≤1 := by
  dsimp only
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2
  let ts := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
  let q0 := (ts.filter (fun T => !T.parity && (T.period==1))).length
  let q1 := (ts.filter (fun T => T.parity && (T.period==1))).length
  change (0<q0 ∧ 0<q1) ↔ _
  have hq := proxyMass_cell_target_bounds M x ⟨.degreeOne,2,0,1⟩ number I 1
  have hq0 : q0≤1 := hq.1
  have hq1 : q1≤1 := hq.2.1
  have h1n : 1<number := (show (1:ℕ)<2 from by decide).trans_le (le_max_right _ _)
  have hp := proxyMass_cell_period_length M x ⟨.degreeOne,2,0,1⟩ number I 1
  rw [if_pos h1n] at hp
  have hsum : q0+q1=foldChargeRowFactor M x ⟨.degreeOne,2,0,1⟩ I 1 :=
    (proxyMass_target_total ts 1).symm.trans hp
  calc
    (0<q0 ∧ 0<q1) ↔ q0+q1=2 := by omega
    _ ↔ foldChargeRowFactor M x ⟨.degreeOne,2,0,1⟩ I 1=2 := by rw [hsum]
    _ ↔ _ := proxyMass_degree_period1_factor M x I hx hy hs hgx

private theorem proxyMass_degree_exception_flags (M : TranslatedArmMode) (x : ℚ)
    (I : ArmHigherResidueCell) (hx : 0<x) (hy : 0≤armHigherCellMid I)
    (hs : 0≤armModeRankSuffix M) (hgx : armModeRankMove M 1<x) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2
    let ts := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
    let both := 0<(ts.filter (fun T => !T.parity && (T.period==1))).length ∧
      0<(ts.filter (fun T => T.parity && (T.period==1))).length
    (both ↔ ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊≤1) ∧
    ((both ∧ ts.length≤3) ↔ armModeRankMove M 1≤armHigherCellMid I ∧
      ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊=1) ∧
    ((both ∧ ts.length=2) ↔ armModeRankMove M 1≤armHigherCellMid I ∧
      ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊=1 ∧
      ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊=1) := by
  dsimp only
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2
  let ts := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
  let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
  let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
  let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
  have hAC : A≤C := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hCD : C≤D := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hA : A≤2 := by
    apply (proxyMass_ceil_period _ _ _ hx 2).mpr
    norm_num only [Nat.cast_ofNat]
    linarith
  have hn := proxyMass_degree_cell_count M x I hx hy hs hA
  dsimp only at hn
  have hb := proxyMass_degree_both1 M x I hx hy hs hgx
  dsimp only at hb
  refine ⟨hb,?_,?_⟩
  · rw [hb,proxyMass_degree_half_count A C D ts.length hAC hCD hn,
      proxyMass_ceil_zero _ _ _ hx]
  · rw [hb,proxyMass_degree_pure_count A C D ts.length hAC hCD hn,
      proxyMass_ceil_zero _ _ _ hx]

private theorem proxyMass_ceil_one_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x d : ℚ) (hx : 0<x)
    (hd : armHigherResidue x d=0 ∨ armHigherResidue x d∈armHigherResidueCuts D M x) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if ⌈(d-armHigherCellMid I)/x⌉₊≤1 then (1:ℚ) else 0))).sum =
      max 0 (x-max 0 (d-x)) := by
  have h0 : armHigherResidue x 0=0 := armHigherResidue_eq_self hx le_rfl hx
  have h2 : armHigherResidue x (2*x)=0 := by
    simpa only [Int.cast_ofNat,zero_add,h0] using (armHigherResidue_add_intMul hx 0 (2:ℤ))
  have hi := proxyMass_interval_sum D M u 1 x d (2*x) hx hd (Or.inl h2)
  simp only [Nat.cast_one,one_mul] at hi
  have he : (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if ⌈(d-armHigherCellMid I)/x⌉₊≤1 then (1:ℚ) else 0)) =
    (armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if d≤x+armHigherCellMid I ∧ x+armHigherCellMid I<2*x then (1:ℚ) else 0)) := by
    apply List.map_congr_left
    intro I hI
    obtain ⟨_,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
    have hm : x+armHigherCellMid I<2*x := by unfold armHigherCellMid; linarith
    have hp := proxyMass_ceil_period d (armHigherCellMid I) x hx 1
    simp only [Nat.cast_one,one_mul] at hp
    simp only [hp,hm,and_true]
  rw [he,hi,show 2*x-x=x from by ring,min_self]

private theorem proxyMass_half_exception_strip (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0<x) :
    let g := armModeRankMove M 1
    let d := g+1+2*armModeRankSuffix M
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if g≤armHigherCellMid I ∧ ⌈(d-armHigherCellMid I)/x⌉₊=1 then (1:ℚ) else 0))).sum =
      max 0 (min x d-max 0 (max g (d-x))) := by
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have h := proxyMass_two_strips_sum D M u 1 1 x (armModeRankMove M 1)
    (armModeRankMove M 1+1+2*armModeRankSuffix M) (armModeRankMove M 1+1+2*armModeRankSuffix M)
    hx (by linarith) (by linarith)
    (Or.inr (by simp [armHigherResidueCuts])) (Or.inr (by simp [armHigherResidueCuts]))
    (Or.inr (by simp [armHigherResidueCuts]))
  simpa only [Nat.cast_one,one_mul,sub_self,zero_mul,sub_zero,min_self,max_self,and_self] using h

private theorem proxyMass_pure_exception_strip (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0<x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=1 ∧
        ⌈(d-armHigherCellMid I)/x⌉₊=1 then (1:ℚ) else 0))).sum =
      max 0 (min x c-max 0 (max g (d-x))) := by
  have hs := (armModeRankSuffix_pos M hM).le
  have hg := armModeRankMove_nonneg M hM 1
  have h := proxyMass_two_strips_sum D M u 1 1 x (armModeRankMove M 1)
    (armModeRankMove M 1+1) (armModeRankMove M 1+1+2*armModeRankSuffix M) hx
    (by linarith) (by linarith) (Or.inr (by simp [armHigherResidueCuts]))
    (Or.inr (by simp [armHigherResidueCuts])) (Or.inr (by simp [armHigherResidueCuts]))
  dsimp only at h ⊢
  norm_num only [Nat.cast_one,one_mul,sub_self,zero_mul,sub_zero] at h
  rw [min_eq_left (by linarith : armModeRankMove M 1+1≤armModeRankMove M 1+1+2*armModeRankSuffix M),
    max_eq_right (by linarith : armModeRankMove M 1+1-x≤armModeRankMove M 1+1+2*armModeRankSuffix M-x)] at h
  exact h

private theorem proxyMass_pure_min_rat (ts : List ArmHigherResidualType) (j : ℕ)
    (hq0 : (ts.filter (fun T => !T.parity && (T.period==j))).length≤1)
    (hq1 : (ts.filter (fun T => T.parity && (T.period==j))).length≤1) :
    (if ts.all (fun T => T.period==j) then
      ((min (ts.filter (fun T => !T.parity)).length (ts.filter (fun T => T.parity)).length:ℕ):ℚ) else 0) =
    (if 0<(ts.filter (fun T => !T.parity && (T.period==j))).length ∧
        0<(ts.filter (fun T => T.parity && (T.period==j))).length ∧ ts.length=2 then (1:ℚ) else 0) := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (proxyMass_pure_min ts j hq0 hq1)
  cases ha : ts.all (fun T => T.period==j) <;>
    by_cases hp : 0<(ts.filter (fun T => !T.parity && (T.period==j))).length ∧
      0<(ts.filter (fun T => T.parity && (T.period==j))).length ∧ ts.length=2 <;>
    simpa [ha,hp] using h

private theorem proxyMass_prefix_solo_period (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (j : ℕ) (hx : 0<x)
    (hy : 0≤armHigherCellMid I) (hs : 0≤armModeRankSuffix M)
    (hCK : ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊≤Q.principalPeriods)
    (hshape : Q.alternatingPeriods=0 ∨ Q.principalPeriods≤
      ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊) :
    let c := armModeRankMove M 1+1
    let d := c+2*armModeRankSuffix M
    let C := ⌈(c-armHigherCellMid I)/x⌉₊
    let D := ⌈(d-armHigherCellMid I)/x⌉₊
    let K := Q.principalPeriods
    let T := K+Q.alternatingPeriods
    let number := max (⌊d/x⌋₊+1) T
    let ts := proxyMass_cell_rows M x Q number I
    (ts.length=1 ∧ 0<(ts.filter (fun S => S.period==j)).length) ↔
      armModeRankMove M 1≤armHigherCellMid I ∧
        ((C+1=K ∧ D=T ∧ j+1=K) ∨
         (C=K ∧ D+1=T ∧ j+1=T) ∨ (C=K ∧ D=T+1 ∧ j=T)) := by
  dsimp only
  let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
  let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
  let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
  let K := Q.principalPeriods
  let T := K+Q.alternatingPeriods
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) T
  let ts := proxyMass_cell_rows M x Q number I
  have hCD : C≤D := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hKT : K≤T := Nat.le_add_right _ _
  have hDn : D≤number := (proxyMass_ceil_bound _ _ _ hx hy).trans (le_max_left _ _)
  have hTn : T≤number := le_max_right _ _
  have hn := proxyMass_prefix_cell_count M x Q I hx hy hs hCK hshape
  change ts.length=2*A+(K-C)+(D-T)+(T-D) at hn
  have hp := proxyMass_cell_period_length M x Q number I j
  have hf := proxyMass_factor_ceil M x Q I hx j
  change foldChargeRowFactor M x Q I j =
    if j<K then (if A≤j ∧ j<C then 0 else if C≤j ∧ j<D then 1 else 2)
    else if j<T then (if A≤j ∧ j<C then 1 else if C≤j ∧ j<D then 0 else 1)
    else (if A≤j ∧ j<C then 2 else if C≤j ∧ j<D then 1 else 0) at hf
  change (ts.length=1 ∧ 0<(ts.filter (fun S => S.period==j)).length) ↔
    armModeRankMove M 1≤armHigherCellMid I ∧
      ((C+1=K ∧ D=T ∧ j+1=K) ∨
       (C=K ∧ D+1=T ∧ j+1=T) ∨ (C=K ∧ D=T+1 ∧ j=T))
  rw [←proxyMass_ceil_zero _ _ _ hx]
  change (ts.length=1 ∧ 0<(ts.filter (fun S => S.period==j)).length) ↔
    A=0 ∧ ((C+1=K ∧ D=T ∧ j+1=K) ∨
      (C=K ∧ D+1=T ∧ j+1=T) ∨ (C=K ∧ D=T+1 ∧ j=T))
  rw [hn,proxyMass_solo_census A C D K T hCK,hp,hf]
  split_ifs <;> omega

private theorem proxyMass_degree_solo_period (M : TranslatedArmMode) (x : ℚ)
    (I : ArmHigherResidueCell) (j : ℕ) (hx : 0<x)
    (hy : 0≤armHigherCellMid I) (hs : 0≤armModeRankSuffix M)
    (hgx : armModeRankMove M 1<x) :
    let c := armModeRankMove M 1+1
    let d := c+2*armModeRankSuffix M
    let C := ⌈(c-armHigherCellMid I)/x⌉₊
    let D := ⌈(d-armHigherCellMid I)/x⌉₊
    let number := max (⌊d/x⌋₊+1) 2
    let ts := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
    (ts.length=1 ∧ 0<(ts.filter (fun T => T.period==j)).length) ↔
      armModeRankMove M 1≤armHigherCellMid I ∧
        ((C=1 ∧ D=2 ∧ j=1) ∨ (C=2 ∧ D=3 ∧ j=2)) := by
  dsimp only
  let A := ⌈(armModeRankMove M 1-armHigherCellMid I)/x⌉₊
  let C := ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊
  let D := ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2
  let ts := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
  have hA : A≤2 := by
    apply (proxyMass_ceil_period _ _ _ hx 2).mpr
    norm_num only [Nat.cast_ofNat]
    linarith
  have hCD : C≤D := proxyMass_ceil_mono _ _ _ _ hx (by linarith)
  have hDn : D≤number := (proxyMass_ceil_bound _ _ _ hx hy).trans (le_max_left _ _)
  have h2n : 2≤number := le_max_right _ _
  have hn := proxyMass_degree_cell_count M x I hx hy hs hA
  change ts.length=2*A+(2-C)+(C-2)+(D-2)+(2-D) at hn
  have hp := proxyMass_cell_period_length M x ⟨.degreeOne,2,0,1⟩ number I j
  have hf := proxyMass_factor_ceil M x ⟨.degreeOne,2,0,1⟩ I hx j
  change foldChargeRowFactor M x ⟨.degreeOne,2,0,1⟩ I j =
    if j<2 then (if A≤j ∧ j<C then 0 else if C≤j ∧ j<D then 1 else 2)
    else if j<2+0 then (if A≤j ∧ j<C then 1 else if C≤j ∧ j<D then 0 else 1)
    else (if A≤j ∧ j<C then 2 else if C≤j ∧ j<D then 1 else 0) at hf
  change (ts.length=1 ∧ 0<(ts.filter (fun T => T.period==j)).length) ↔
    armModeRankMove M 1≤armHigherCellMid I ∧
      ((C=1 ∧ D=2 ∧ j=1) ∨ (C=2 ∧ D=3 ∧ j=2))
  rw [←proxyMass_ceil_zero _ _ _ hx]
  change (ts.length=1 ∧ 0<(ts.filter (fun T => T.period==j)).length) ↔
    A=0 ∧ ((C=1 ∧ D=2 ∧ j=1) ∨ (C=2 ∧ D=3 ∧ j=2))
  rw [hn,proxyMass_degree_solo_census A C D hCD,hp,hf]
  simp only [Nat.add_zero]
  split_ifs <;> omega

private theorem proxyMass_cell_presence_le (ts : List ArmHigherResidualType) (j : ℕ)
    (hSolo : ¬(ts.length=1 ∧ 0<(ts.filter (fun T => T.period==j)).length)) :
    (if 0<(ts.filter (fun T => T.period==j)).length then (1:ℚ) else 0) ≤
      (ts.length:ℚ)/2 := by
  have hq := List.length_filter_le (fun T : ArmHigherResidualType => T.period==j) ts
  by_cases hp : 0<(ts.filter (fun T => T.period==j)).length
  · rw [if_pos hp]
    have hn : 2≤ts.length := by omega
    have hnq : (2:ℚ)≤(ts.length:ℚ) := by exact_mod_cast hn
    linarith
  · rw [if_neg hp]
    positivity

private theorem proxyMass_if_sum {α : Type} (xs : List α) (p : Prop) [Decidable p]
    (f : α → ℚ) :
    (xs.map (fun a => if p then f a else 0)).sum = if p then (xs.map f).sum else 0 := by
  by_cases h : p <;> simp [h]

private theorem proxyMass_sum_three {α : Type} (xs : List α) (f g h : α → ℚ) :
    (xs.map (fun a => f a+g a+h a)).sum =
      (xs.map f).sum+(xs.map g).sum+(xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem proxyMass_solo_three_indicator (C D K T j : ℕ)
    (hCK : C≤K) (hCD : C≤D) (hKT : K≤T) (p : Prop) [Decidable p] :
    (if p ∧ ((C+1=K ∧ D=T ∧ j+1=K) ∨
      (C=K ∧ D+1=T ∧ j+1=T) ∨ (C=K ∧ D=T+1 ∧ j=T)) then (1:ℚ) else 0) =
    (if j+1=K then (if p ∧ C=K-1 ∧ D=T then 1 else 0) else 0) +
    (if j+1=T then (if p ∧ C=K ∧ D=T-1 then 1 else 0) else 0) +
    (if j=T then (if p ∧ C=K ∧ D=T+1 then 1 else 0) else 0) := by
  by_cases hp : p
  · simp only [hp,true_and]
    split_ifs <;> norm_num at * <;> omega
  · simp [hp]

private theorem proxyMass_prefix_parameters (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q∈armHigherPivots D M u x) (hkind : Q.kind≠.degreeOne) :
    Q.principalPeriods=⌊(armModeRankMove M 1+1)/x⌋₊+1 ∧
      (Q.alternatingPeriods=0 ∨ Q.principalPeriods≤⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊) := by
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have hcases := proxyMass_present_cases D M u x Q hQ
  dsimp only at hcases
  have hk : Q.principalPeriods=⌊(armModeRankMove M 1+1)/x⌋₊+1 ∧
      (Q.alternatingPeriods=0 ∨ Q.principalPeriods≤⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊) := by
    rcases hcases with h | ⟨h,hr⟩ | ⟨h,ha⟩ | ⟨h,hf⟩
    · subst Q; exact ⟨rfl,Or.inl rfl⟩
    · subst Q; exact False.elim (hkind rfl)
    · subst Q; exact ⟨rfl,Or.inr (by dsimp only; omega)⟩
    · subst Q
      refine ⟨rfl,Or.inr ?_⟩
      dsimp only
      apply Nat.le_floor
      apply (le_div_iff₀ hx).mpr
      have hc := (le_div_iff₀ hx).mp (Nat.floor_le
        (show 0≤(armModeRankMove M 1+1)/x from div_nonneg (by linarith) hx.le))
      push_cast
      nlinarith
  exact hk

private theorem proxyMass_prefix_midpoint_guards (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q∈armHigherPivots D M u x) (hkind : Q.kind≠.degreeOne) :
    ∀ I∈armHigherResidueCells D M u x,
      ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊≤Q.principalPeriods ∧
      (Q.alternatingPeriods=0 ∨ Q.principalPeriods≤
        ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊) := by
  have hk := proxyMass_prefix_parameters D M u x Q hQ hkind
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  intro I hI
  obtain ⟨hlo,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  have hm : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
  constructor
  · rw [hk.1]
    exact proxyMass_ceil_bound _ _ _ hx hy
  · rcases hk.2 with hz | hh
    · exact Or.inl hz
    · refine Or.inr (hh.trans (proxyMass_ceil_ge _ _ _ _ hx hm ?_))
      exact (le_div_iff₀ hx).mp (Nat.floor_le
        (div_nonneg (by linarith : 0≤armModeRankMove M 1+1+2*armModeRankSuffix M) hx.le))

private theorem proxyMass_prefix_solo_sector_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (j : ℕ)
    (S : ArmHigherResidueCell → Bool) (sector : Bool)
    (hM : M.Covers D.shifts) (hx : 0<x)
    (hCK : ∀ I∈armHigherResidueCells D M u x,
      ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊≤Q.principalPeriods)
    (hshape : ∀ I∈armHigherResidueCells D M u x, Q.alternatingPeriods=0 ∨ Q.principalPeriods≤
      ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let K := Q.principalPeriods
    let T := K+Q.alternatingPeriods
    let number := max (⌊d/x⌋₊+1) T
    let ts (I : ArmHigherResidueCell) := proxyMass_cell_rows M x Q number I
    let strip (k l : ℕ) := ((armHigherResidueCells D M u x).map (fun I =>
      (I.hi-I.lo)*(if g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
        ⌈(d-armHigherCellMid I)/x⌉₊=l ∧ S I=sector then (1:ℚ) else 0))).sum
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if (ts I).length=1 ∧ 0<((ts I).filter (fun T => T.period==j)).length ∧
        S I=sector then (1:ℚ) else 0))).sum =
      (if j+1=K then strip (K-1) T else 0) +
      (if j+1=T then strip K (T-1) else 0) + (if j=T then strip K (T+1) else 0) := by
  dsimp only
  rw [←proxyMass_if_sum,←proxyMass_if_sum,←proxyMass_if_sum,←proxyMass_sum_three]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
  have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  have hs := (armModeRankSuffix_pos M hM).le
  have hg := proxyMass_prefix_solo_period M x Q I j hx hy hs (hCK I hI) (hshape I hI)
  dsimp only at hg
  have he : ((proxyMass_cell_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I).length=1 ∧
      0<((proxyMass_cell_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I).filter (fun T => T.period==j)).length ∧ S I=sector) ↔
      (armModeRankMove M 1≤armHigherCellMid I ∧ S I=sector) ∧
      ((⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊+1=Q.principalPeriods ∧
        ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊=
          Q.principalPeriods+Q.alternatingPeriods ∧ j+1=Q.principalPeriods) ∨
       (⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊=Q.principalPeriods ∧
        ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊+1=
          Q.principalPeriods+Q.alternatingPeriods ∧ j+1=Q.principalPeriods+Q.alternatingPeriods) ∨
       (⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊=Q.principalPeriods ∧
        ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊=
          Q.principalPeriods+Q.alternatingPeriods+1 ∧ j=Q.principalPeriods+Q.alternatingPeriods)) := by
    rw [←and_assoc,hg]
    constructor
    · rintro ⟨⟨hg,hd⟩,hs⟩
      exact ⟨⟨hg,hs⟩,hd⟩
    · rintro ⟨⟨hg,hs⟩,hd⟩
      exact ⟨⟨hg,hd⟩,hs⟩
  simp only [he]
  have hcD := proxyMass_ceil_mono (armModeRankMove M 1+1)
    (armModeRankMove M 1+1+2*armModeRankSuffix M) (armHigherCellMid I) x hx (by linarith)
  have hi := proxyMass_solo_three_indicator _ _ Q.principalPeriods
    (Q.principalPeriods+Q.alternatingPeriods) j (hCK I hI) hcD (Nat.le_add_right _ _)
    (armModeRankMove M 1≤armHigherCellMid I ∧ S I=sector)
  have hw := congrArg (fun a : ℚ => (I.hi-I.lo)*a) hi
  simpa only [mul_add,mul_ite,mul_zero,and_assoc,and_comm,and_left_comm] using hw

private theorem proxyMass_sum_le {α : Type} (xs : List α) (f g : α → ℚ)
    (h : ∀ a∈xs,f a≤g a) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self))
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem proxyMass_absent_solo_presence_le (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (j : ℕ)
    (hx : 0<x)
    (hSolo : ∀ I∈armHigherResidueCells D M u x,
      let ts := (armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)
      ¬(ts.length=1 ∧ 0<(ts.filter (fun T => T.period==j)).length)) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if 0<(((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)).filter
        (fun T => T.period==j)).length then (1:ℚ) else 0))).sum ≤
      ((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum := by
  rw [proxyMass_rows_split_sum D M u x Q armHigherTypeMass]
  apply proxyMass_sum_le
  intro I hI
  let ts := proxyMass_cell_rows M x Q
    (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)) I
  rw [proxyMass_filter_cell D M u x Q I hI]
  change (I.hi-I.lo)*(if 0<(ts.filter (fun T => T.period==j)).length then (1:ℚ) else 0) ≤
    (ts.map armHigherTypeMass).sum
  have hs : ¬(ts.length=1 ∧ 0<(ts.filter (fun T => T.period==j)).length) := by
    simpa only [proxyMass_filter_cell D M u x Q I hI] using hSolo I hI
  have hc : ∀ T∈ts,T.cell=I := fun T hT => proxyMass_cell_rows_coords M x Q _ I T hT
  rw [proxyMass_cell_mass_parity ts I hc,←Nat.cast_add,←proxyMass_parity_length ts]
  obtain ⟨_,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
  have h := mul_le_mul_of_nonneg_left (proxyMass_cell_presence_le ts j hs) (le_of_lt (sub_pos.mpr hlt))
  nlinarith

private theorem proxyMass_actual_sector (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell) (hx : 0<x)
    (hI : I∈armHigherResidueCells D M u x) :
    (D.shifts.contains (1/2) && decide
      (armHigherResidue x (x/2+armModeRankMove M 1-armModeRankMove M (1/2))≤armHigherCellMid I)) =
    decide ((if D.shifts.contains (1/2) then
      armHigherResidue x (x/2+armModeRankMove M 1-armModeRankMove M (1/2)) else x)≤armHigherCellMid I) := by
  cases hh : D.shifts.contains (1/2)
  · obtain ⟨_,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
    have hm : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
    simp [hh,not_le.mpr hm]
  · simp [hh]

private theorem proxyMass_degree_solo_sector_sum (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (j : ℕ)
    (S : ArmHigherResidueCell → Bool) (sector : Bool)
    (hM : M.Covers D.shifts) (hx : 0<x) (hgx : armModeRankMove M 1<x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let number := max (⌊d/x⌋₊+1) 2
    let ts (I : ArmHigherResidueCell) := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
    let strip (k l : ℕ) := ((armHigherResidueCells D M u x).map (fun I =>
      (I.hi-I.lo)*(if g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
        ⌈(d-armHigherCellMid I)/x⌉₊=l ∧ S I=sector then (1:ℚ) else 0))).sum
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if (ts I).length=1 ∧ 0<((ts I).filter (fun T => T.period==j)).length ∧
        S I=sector then (1:ℚ) else 0))).sum =
      (if j=1 then strip 1 2 else 0) + (if j=2 then strip 2 3 else 0) := by
  dsimp only
  rw [←proxyMass_if_sum,←proxyMass_if_sum,←List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
  have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  have hs := (armModeRankSuffix_pos M hM).le
  have hg := proxyMass_degree_solo_period M x I j hx hy hs hgx
  dsimp only at hg
  simp only [←and_assoc,hg]
  by_cases hj1 : j=1
  · subst j
    simp [and_assoc]
  · by_cases hj2 : j=2
    · subst j
      simp [and_assoc]
    · simp [hj1,hj2]
private theorem proxyMass_empty_sector_width (x lo hi R : ℚ) (sector : Bool) (h : hi≤lo) :
    max 0 (min x (if sector then hi else min hi R)-
      max 0 (if sector then max lo R else lo))=0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  cases sector
  · exact (min_le_right x (min hi R)).trans ((min_le_left hi R).trans (h.trans (le_max_right 0 lo)))
  · exact (min_le_right x hi).trans (h.trans ((le_max_left lo R).trans (le_max_right 0 (max lo R))))

private theorem proxyMass_collision_strip_empty (g c d x R : ℚ) (K : ℕ)
    (sector : Bool) (hK : 1≤K) (hcd : c≤d) :
    let lo := max g (max (c-(K:ℚ)*x) (d-((K-1:ℕ):ℚ)*x))
    let hi := min (c-((K:ℚ)-1)*x) (d-(((K-1:ℕ):ℚ)-1)*x)
    max 0 (min x (if sector then hi else min hi R)-
      max 0 (if sector then max lo R else lo))=0 := by
  dsimp only
  apply proxyMass_empty_sector_width
  have hk : ((K-1:ℕ):ℚ)=(K:ℚ)-1 := by rw [Nat.cast_sub hK]; norm_num
  rw [hk]
  exact (min_le_left _ _).trans ((sub_le_sub_right hcd _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

private theorem proxyMass_actual_sector_strip (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u k l : ℕ) (x : ℚ) (sector : Bool) (hM : M.Covers D.shifts) (hx : 0<x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let R := if D.shifts.contains (1/2) then
      armHigherResidue x (x/2+g-armModeRankMove M (1/2)) else x
    let lo := max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))
    let hi := min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
        ⌈(d-armHigherCellMid I)/x⌉₊=l ∧ (D.shifts.contains (1/2) && decide (armHigherResidue x (x/2+g-armModeRankMove M (1/2))≤armHigherCellMid I))=sector then (1:ℚ) else 0))).sum =
    max 0 (min x (if sector then hi else min hi R)-max 0 (if sector then max lo R else lo)) := by
  dsimp only
  rw [←armHigherProxy_solo_sector_width D M u k l x sector hM hx]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  simp only [proxyMass_actual_sector D M u x I hx hI]

private theorem proxyMass_degree_F_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0<x) (hgx : armModeRankMove M 1<x) :
    let d := armModeRankMove M 1+1+2*armModeRankSuffix M
    let number := max (⌊d/x⌋₊+1) 2
    let ts (I : ArmHigherResidueCell) := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if 0<((ts I).filter (fun T => !T.parity && (T.period==1))).length ∧
        0<((ts I).filter (fun T => T.parity && (T.period==1))).length then (1:ℚ) else 0))).sum =
      max 0 (x-max 0 (d-x)) := by
  dsimp only
  have hs := (armModeRankSuffix_pos M hM).le
  calc
    _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
        (if ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊≤1 then (1:ℚ) else 0))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro I hI
      obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
      have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
      simp only [proxyMass_degree_both1 M x I hx hy hs hgx]
    _ = _ := proxyMass_ceil_one_width D M u x _ hx (Or.inr (by simp [armHigherResidueCuts]))

private theorem proxyMass_degree_Fp_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0<x) (hgx : armModeRankMove M 1<x) :
    let g := armModeRankMove M 1
    let d := g+1+2*armModeRankSuffix M
    let number := max (⌊d/x⌋₊+1) 2
    let ts (I : ArmHigherResidueCell) := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if 0<((ts I).filter (fun T => !T.parity && (T.period==1))).length ∧
        0<((ts I).filter (fun T => T.parity && (T.period==1))).length ∧ (ts I).length≤3 then (1:ℚ) else 0))).sum =
      max 0 (min x d-max 0 (max g (d-x))) := by
  dsimp only
  have hs := (armModeRankSuffix_pos M hM).le
  calc
    _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
        (if armModeRankMove M 1≤armHigherCellMid I ∧
          ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊=1 then (1:ℚ) else 0))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro I hI
      obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
      have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
      have hp := (proxyMass_degree_exception_flags M x I hx hy hs hgx).2.1
      have hp' := hp
      simp only [and_assoc] at hp'
      simp only [hp']
    _ = _ := proxyMass_half_exception_strip D M u x hM hx

private theorem proxyMass_degree_Pflag_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0<x) (hgx : armModeRankMove M 1<x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let number := max (⌊d/x⌋₊+1) 2
    let ts (I : ArmHigherResidueCell) := proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩ number I
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if 0<((ts I).filter (fun T => !T.parity && (T.period==1))).length ∧
        0<((ts I).filter (fun T => T.parity && (T.period==1))).length ∧ (ts I).length=2 then (1:ℚ) else 0))).sum =
      max 0 (min x c-max 0 (max g (d-x))) := by
  dsimp only
  have hs := (armModeRankSuffix_pos M hM).le
  calc
    _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
        (if armModeRankMove M 1≤armHigherCellMid I ∧
          ⌈(armModeRankMove M 1+1-armHigherCellMid I)/x⌉₊=1 ∧
          ⌈(armModeRankMove M 1+1+2*armModeRankSuffix M-armHigherCellMid I)/x⌉₊=1 then (1:ℚ) else 0))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro I hI
      obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
      have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
      have hp := (proxyMass_degree_exception_flags M x I hx hy hs hgx).2.2
      have hp' := hp
      simp only [and_assoc] at hp'
      simp only [hp']
    _ = _ := proxyMass_pure_exception_strip D M u x hM hx

private theorem proxyMass_degree_move_lt (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hQ : (⟨.degreeOne,2,0,1⟩:ArmHigherPivotShape)∈armHigherPivots D M u x) :
    armModeRankMove M 1<x := by
  obtain ⟨hD,_,_,_⟩ := proxyMass_present_setup D M u x ⟨.degreeOne,2,0,1⟩ hQ
  have hc := proxyMass_present_cases D M u x ⟨.degreeOne,2,0,1⟩ hQ
  dsimp only at hc
  rcases hc with h | ⟨_,hr⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · have hh := congrArg ArmHigherPivotShape.kind h
    cases hh
  · exact (proxyMass_unit_counted_low D M hD).trans_lt ((le_max_left _ _).trans_lt hr)
  · have hh := congrArg ArmHigherPivotShape.kind h
    cases hh
  · have hh := congrArg ArmHigherPivotShape.kind h
    cases hh

private theorem proxyMass_P1_pure_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    let ts (I : ArmHigherResidueCell) := proxyMass_cell_rows M x Q number I
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if proxyDegreeOne Q && (ts I).all (fun T => T.period==1) then
        ((min ((ts I).filter (fun T => !T.parity)).length
          ((ts I).filter (fun T => T.parity)).length:ℕ):ℚ) else 0))).sum =
    if proxyDegreeOne Q then max 0 (min x (armModeRankMove M 1+1)-
      max 0 (max (armModeRankMove M 1) (armModeRankMove M 1+1+2*armModeRankSuffix M-x))) else 0 := by
  dsimp only
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  by_cases hd : proxyDegreeOne Q=true
  · have hEq : Q=⟨.degreeOne,2,0,1⟩ := by
      have hc := proxyMass_present_cases D M u x Q hQ
      dsimp only at hc
      rcases hc with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · simp [proxyDegreeOne] at hd
      · rfl
      · simp [proxyDegreeOne] at hd
      · simp [proxyDegreeOne] at hd
    have hgx : armModeRankMove M 1<x := proxyMass_degree_move_lt D M u x (hEq ▸ hQ)
    subst Q
    simp only [hd,Bool.true_and,ite_true]
    calc
      _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
          (if 0<((proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩
              (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2) I).filter
                (fun T => !T.parity && (T.period==1))).length ∧
            0<((proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩
              (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2) I).filter
                (fun T => T.parity && (T.period==1))).length ∧
            (proxyMass_cell_rows M x ⟨.degreeOne,2,0,1⟩
              (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2) I).length=2
            then (1:ℚ) else 0))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro I _
        have hq := proxyMass_cell_target_bounds M x ⟨.degreeOne,2,0,1⟩
          (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) 2) I 1
        rw [proxyMass_pure_min_rat _ 1 hq.1 hq.2.1]
      _ = _ := proxyMass_degree_Pflag_width D M u x hM hx hgx
  · have hf : proxyDegreeOne Q=false := Bool.eq_false_iff.mpr hd
    simp [hf]

private theorem proxyMass_filtered_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (f : List ArmHigherResidualType → ℚ) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      f ((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)))).sum =
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      f (proxyMass_cell_rows M x Q
        (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
          (Q.principalPeriods+Q.alternatingPeriods)) I))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  rw [proxyMass_filter_cell D M u x Q I hI]

private theorem proxyMass_global_degree_exception_widths
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (hM : M.Covers D.shifts) (hx : 0<x) (hgx : armModeRankMove M 1<x) :
    let ts (I : ArmHigherResidueCell) := (armHigherPivotTypes D M u x ⟨.degreeOne,2,0,1⟩).1.filter
      (fun T => T.cell==I)
    let q (I : ArmHigherResidueCell) (b : Bool) :=
      ((ts I).filter (fun T => T.parity==b && T.period==1)).length
    let g := armModeRankMove M 1
    let d := g+1+2*armModeRankSuffix M
    (((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if 0<q I false ∧ 0<q I true then (1:ℚ) else 0))).sum =
      max 0 (x-max 0 (d-x))) ∧
    (((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if 0<q I false ∧ 0<q I true ∧ (ts I).length≤3 then (1:ℚ) else 0))).sum =
      max 0 (min x d-max 0 (max g (d-x)))) := by
  dsimp only
  have hp0 (T : ArmHigherResidualType) : (T.parity==false)=(!T.parity) := by cases T.parity <;> rfl
  have hp1 (T : ArmHigherResidualType) : (T.parity==true)=T.parity := by cases T.parity <;> rfl
  simp only [hp0,hp1]
  constructor
  · exact (proxyMass_filtered_width D M u x ⟨.degreeOne,2,0,1⟩
      (fun ts => if 0<(ts.filter (fun T => !T.parity && (T.period==1))).length ∧
        0<(ts.filter (fun T => T.parity && (T.period==1))).length then (1:ℚ) else 0)).trans
        (proxyMass_degree_F_width D M u x hM hx hgx)
  · exact (proxyMass_filtered_width D M u x ⟨.degreeOne,2,0,1⟩
      (fun ts => if 0<(ts.filter (fun T => !T.parity && (T.period==1))).length ∧
        0<(ts.filter (fun T => T.parity && (T.period==1))).length ∧ ts.length≤3 then (1:ℚ) else 0)).trans
        (proxyMass_degree_Fp_width D M u x hM hx hgx)


theorem armHigherProxy_cell_counts (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    ∀ I∈armHigherResidueCells D M u x,
    let ts := (armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)
    let n (b : Bool) := (ts.filter (fun T => T.parity==b)).length
    (n false≤n true+1 ∧ n true≤n false+1) ∧
      ∀ b j,(ts.filter (fun T => T.parity==b && T.period==j)).length≤1 := by
  intro I hI
  dsimp only
  rw [proxyMass_filter_cell D M u x Q I hI]
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
  have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  have hp0 (T : ArmHigherResidualType) : (T.parity==false)=(!T.parity) := by cases T.parity <;> rfl
  have hp1 (T : ArmHigherResidualType) : (T.parity==true)=T.parity := by cases T.parity <;> rfl
  constructor
  · simpa only [hp0,hp1] using
      proxyMass_cell_balance M x Q I hx hy (armModeRankSuffix_pos M hM).le
        (proxyMass_present_even D M u x Q hQ)
  · intro b j
    have h := proxyMass_cell_target_bounds M x Q
      (max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
        (Q.principalPeriods+Q.alternatingPeriods)) I j
    cases b
    · simpa only [hp0] using h.1
    · simpa only [hp1] using h.2.1

theorem armHigherProxy_pure_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let ts (I : ArmHigherResidueCell) :=
      (armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)
    let degree := Q.kind==.degreeOne && Q.probeDegree==1
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if degree && (ts I).all (fun T => T.period==1) then
        ((min ((ts I).filter (fun T => T.parity==false)).length
          ((ts I).filter (fun T => T.parity==true)).length:ℕ):ℚ) else 0))).sum =
      if degree then max 0 (min x c-max 0 (max g (d-x))) else 0 := by
  have h := proxyMass_P1_pure_width D M u x Q hQ
  dsimp only
  dsimp only [proxyDegreeOne] at h
  refine Eq.trans ?_ h
  apply congrArg List.sum
  apply List.map_congr_left
  intro I hI
  simp only [proxyMass_filter_cell D M u x Q I hI]
  have hp0 (T : ArmHigherResidualType) : (T.parity==false)=(!T.parity) := by cases T.parity <;> rfl
  have hp1 (T : ArmHigherResidualType) : (T.parity==true)=T.parity := by cases T.parity <;> rfl
  simp only [hp0,hp1]
  rfl

theorem armHigherProxy_exception_widths (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u j : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let ts (I : ArmHigherResidueCell) :=
      (armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)
    let degree := Q.kind==.degreeOne && Q.probeDegree==1
    let q (I : ArmHigherResidueCell) (b : Bool) :=
      ((ts I).filter (fun T => T.parity==b && T.period==j)).length
    let flag (I : ArmHigherResidueCell) := degree=true ∧ j=1 ∧ 0<q I false ∧ 0<q I true
    let g := armModeRankMove M 1
    let d := g+1+2*armModeRankSuffix M
    (((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if flag I then (1:ℚ) else 0))).sum =
      if degree && (j==1) then max 0 (x-max 0 (d-x)) else 0) ∧
    (((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if flag I ∧ (ts I).length≤3 then (1:ℚ) else 0))).sum =
      if degree && (j==1) then max 0 (min x d-max 0 (max g (d-x))) else 0) := by
  dsimp only
  by_cases hd : (Q.kind==.degreeOne && Q.probeDegree==1)=true
  · have hEq : Q=⟨.degreeOne,2,0,1⟩ := by
      have hc := proxyMass_present_cases D M u x Q hQ
      dsimp only at hc
      rcases hc with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · simp at hd
      · rfl
      · simp at hd
      · simp at hd
    subst Q
    by_cases hj : j=1
    · subst j
      obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x ⟨.degreeOne,2,0,1⟩ hQ
      have h := proxyMass_global_degree_exception_widths D M u x hM hx
        (proxyMass_degree_move_lt D M u x hQ)
      simpa [and_assoc] using h
    · simp [hj]
  · have hf : (Q.kind==.degreeOne && Q.probeDegree==1)=false := Bool.eq_false_iff.mpr hd
    simp [hf]

theorem armHigherProxy_solo_period_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u j : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (sector : Bool)
    (hQ : Q∈armHigherPivots D M u x) :
    let ts (I : ArmHigherResidueCell) :=
      (armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)
    let hasHalf := D.shifts.contains (1/2)
    let S (I : ArmHigherResidueCell) := hasHalf && decide
      (armHigherResidue x (x/2+armModeRankMove M 1-armModeRankMove M (1/2))≤armHigherCellMid I)
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let K := Q.principalPeriods
    let T := K+Q.alternatingPeriods
    let R := if hasHalf then
      armHigherResidue x (x/2+armModeRankMove M 1-armModeRankMove M (1/2)) else x
    let W (k l : ℕ) :=
      let lo := max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))
      let hi := min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
      max 0 (min x (if sector then hi else min hi R)-
        max 0 (if sector then max lo R else lo))
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if (ts I).length=1 ∧ 0<((ts I).filter (fun T => T.period==j)).length ∧ S I=sector
        then (1:ℚ) else 0))).sum =
      if Q.kind==.degreeOne && Q.probeDegree==1 then
        (if j=1 then W 1 2 else 0)+(if j=2 then W 2 3 else 0)
      else (if j+1=K then W (K-1) T else 0)+
        (if j+1=T then W K (T-1) else 0)+(if j=T then W K (T+1) else 0) := by
  dsimp only
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  let S (I : ArmHigherResidueCell) := D.shifts.contains (1/2) && decide
    (armHigherResidue x (x/2+armModeRankMove M 1-armModeRankMove M (1/2))≤armHigherCellMid I)
  have hstrip (k l : ℕ) := proxyMass_actual_sector_strip D M u k l x sector hM hx
  dsimp only at hstrip
  by_cases hd : (Q.kind==.degreeOne && Q.probeDegree==1)=true
  · have hEq : Q=⟨.degreeOne,2,0,1⟩ := by
      have hc := proxyMass_present_cases D M u x Q hQ
      dsimp only at hc
      rcases hc with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · simp at hd
      · rfl
      · simp at hd
      · simp at hd
    subst Q
    simp only [hd,ite_true]
    have h := proxyMass_degree_solo_sector_sum D M u x j S sector hM hx
      (proxyMass_degree_move_lt D M u x hQ)
    dsimp only [S] at h
    simp_rw [hstrip] at h
    refine Eq.trans ?_ h
    apply congrArg List.sum
    apply List.map_congr_left
    intro I hI
    simp only [proxyMass_filter_cell D M u x ⟨.degreeOne,2,0,1⟩ I hI]
  · have hf : (Q.kind==.degreeOne && Q.probeDegree==1)=false := Bool.eq_false_iff.mpr hd
    simp only [hf,ite_false]
    have hkind : Q.kind≠.degreeOne := by
      intro hk
      have hc := proxyMass_present_cases D M u x Q hQ
      dsimp only at hc
      rcases hc with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · cases hk
      · simp at hf
      · cases hk
      · cases hk
    have hg := proxyMass_prefix_midpoint_guards D M u x Q hQ hkind
    have h := proxyMass_prefix_solo_sector_sum D M u x Q j S sector hM hx
      (fun I hI => (hg I hI).1) (fun I hI => (hg I hI).2)
    dsimp only [S] at h
    simp_rw [hstrip] at h
    refine Eq.trans ?_ h
    apply congrArg List.sum
    apply List.map_congr_left
    intro I hI
    simp only [proxyMass_filter_cell D M u x Q I hI]

private theorem proxyMass_cost_target_total (ts : List ArmHigherResidualType) (j : ℕ) :
    costQ ts false j+costQ ts true j=(ts.filter (fun T => T.period==j)).length := by
  unfold costQ
  have hp0 (T : ArmHigherResidualType) : (T.parity==false)=(!T.parity) := by cases T.parity <;> rfl
  have hp1 (T : ArmHigherResidualType) : (T.parity==true)=T.parity := by cases T.parity <;> rfl
  simpa only [hp0,hp1] using (proxyMass_target_total ts j).symm

private theorem proxyMass_closed_widths (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let K := Q.principalPeriods
    let T := K+Q.alternatingPeriods
    let degree := costDegree Q
    let mass := if degree then g+(abs (2*x-c)+abs (d-2*x))/2
      else g+((K:ℚ)*x-c+abs (d-(T:ℚ)*x))/2
    let delta := abs (armModeRankSuffix M-x*(⌊armModeRankSuffix M/x+1/2⌋:ℚ))
    let pure := if degree then max 0 (min x c-max 0 (max g (d-x))) else 0
    let R := if D.shifts.contains (1/2) then
      armHigherResidue x (x/2+g-armModeRankMove M (1/2)) else x
    let W (sector : Bool) (k l : ℕ) :=
      let lo := max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))
      let hi := min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
      max 0 (min x (if sector then hi else min hi R)-
        max 0 (if sector then max lo R else lo))
    let solo (j : ℕ) (sector : Bool) := if degree then
      (if j=1 then W sector 1 2 else 0)+(if j=2 then W sector 2 3 else 0)
      else (if j+1=K then W sector (K-1) T else 0)+
        (if j+1=T then W sector K (T-1) else 0)+(if j=T then W sector K (T+1) else 0)
    let overlap (j : ℕ) (a b : ℚ) := max 0 (min x (b-(j:ℚ)*x)-max 0 (a-(j:ℚ)*x))
    let presence (j : ℕ) := if j<K then x-overlap j g c
      else if j<T then x-overlap j g d else overlap j g d
    let exceptional (j : ℕ) := if degree && (j==1) then max 0 (x-max 0 (d-x)) else 0
    let exceptionalSmall (j : ℕ) := if degree && (j==1) then
      max 0 (min x d-max 0 (max g (d-x))) else 0
    ArmHigherProxyCostWidths D M u x Q mass delta pure solo presence exceptional exceptionalSmall := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_cases hk : Q.kind=.degreeOne
    · have hEq : Q=⟨.degreeOne,2,0,1⟩ := by
        have hc := proxyMass_present_cases D M u x Q hQ
        dsimp only at hc
        rcases hc with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
        · cases hk
        · rfl
        · cases hk
        · cases hk
      subst Q
      simpa [costDegree] using armHigherProxy_degreeOne_mass D M u x ⟨.degreeOne,2,0,1⟩ hQ rfl
    · simpa [costDegree,hk] using armHigherProxy_prefix_mass D M u x Q hQ hk
  · have h := armHigherProxy_imbalance_width D M u x Q hQ
    dsimp only at h
    unfold costWidth costN costRows
    rw [←h]
    apply congrArg List.sum
    apply List.map_congr_left
    intro I _
    simp only [List.filter_filter,Bool.and_comm]
    ring
  · convert armHigherProxy_pure_width D M u x Q hQ using 1 <;> rfl
  · intro j sector
    convert armHigherProxy_solo_period_width D M u j x Q sector hQ using 1 <;> try rfl
    unfold costWidth
    apply congrArg List.sum
    apply List.map_congr_left
    intro I _
    simp only [proxyMass_cost_target_total,costRows,costSector]
    all_goals rfl
  · intro j
    simpa only [costWidth,costRows,proxyMass_cost_target_total,List.filter_filter,Bool.and_comm] using
      armHigherProxy_presence_width D M u j x Q hQ
  · intro j
    convert (armHigherProxy_exception_widths D M u j x Q hQ).1 using 1 <;> rfl
  · intro j
    have h := (armHigherProxy_exception_widths D M u j x Q hQ).2
    dsimp only at h
    simp only [and_assoc] at h
    convert h using 1 <;> rfl

private theorem proxyMass_mode_charge_of_widths (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q∈armHigherPivots D M u x)
    (mass imbalance pure : ℚ) (solo : ℕ → Bool → ℚ)
    (presence exceptional exceptionalSmall : ℕ → ℚ)
    (hWidths : ArmHigherProxyCostWidths D M u x Q mass imbalance pure
      solo presence exceptional exceptionalSmall) (mode : ArmHigherPivotProxyMode) :
    armHigherPivotCharge D M u x Q (armHigherPivotProxyVector D M u x Q mode).1
      (armHigherPivotProxyVector D M u x Q mode).2 =
    max 0 (((armHigherOrder D:ℚ)+1)*(1+armModeRankSuffix M)-
      armHigherProxyModeGain (D.shifts.contains (1/2)) mass imbalance pure
        solo presence exceptional exceptionalSmall mode) := by
  obtain ⟨hD,_,_,_⟩ := proxyMass_present_setup D M u x Q hQ
  apply armHigherProxy_mode_charge D M u x Q mass imbalance pure solo
    presence exceptional exceptionalSmall hWidths
  · intro I hI
    simpa only [costN,costRows] using (armHigherProxy_cell_counts D M u x Q hQ I hI).1
  · intro I hI b j
    simpa only [costQ,costRows] using (armHigherProxy_cell_counts D M u x Q hQ I hI).2 b j
  · exact hD.1

private theorem proxyMass_family_gain_formula (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (E : ℚ) (G : ArmHigherPivotProxyMode → ℚ) (hE : 0≤E)
    (hCharge : ∀ mode,armHigherPivotCharge D M u x Q
      (armHigherPivotProxyVector D M u x Q mode).1
      (armHigherPivotProxyVector D M u x Q mode).2=max 0 (E-G mode)) :
    (armHigherPivotProxy D M u x Q).foldl
      (fun a v => max a (-armHigherPivotCharge D M u x Q v.1 v.2)) (-E) =
      min 0 (((armHigherPivotProxyModes D M u x Q).map G).foldl max 0-E) := by
  simp only [armHigherPivotProxy,List.foldl_map]
  simp_rw [hCharge]
  have h := proxyMass_fold_signed ((armHigherPivotProxyModes D M u x Q).map G) E 0
  simp only [List.foldl_map,sub_zero,max_eq_right hE] at h
  exact h.trans (proxyMass_signed_min E _)

private theorem proxyMass_closed_family_identity (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let K := Q.principalPeriods
    let T := K+Q.alternatingPeriods
    let degree := costDegree Q
    let mass := if degree then g+(abs (2*x-c)+abs (d-2*x))/2
      else g+((K:ℚ)*x-c+abs (d-(T:ℚ)*x))/2
    let delta := abs (armModeRankSuffix M-x*(⌊armModeRankSuffix M/x+1/2⌋:ℚ))
    let pure := if degree then max 0 (min x c-max 0 (max g (d-x))) else 0
    let R := if D.shifts.contains (1/2) then
      armHigherResidue x (x/2+g-armModeRankMove M (1/2)) else x
    let W (sector : Bool) (k l : ℕ) :=
      let lo := max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))
      let hi := min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
      max 0 (min x (if sector then hi else min hi R)-
        max 0 (if sector then max lo R else lo))
    let solo (j : ℕ) (sector : Bool) := if degree then
      (if j=1 then W sector 1 2 else 0)+(if j=2 then W sector 2 3 else 0)
      else (if j+1=K then W sector (K-1) T else 0)+
        (if j+1=T then W sector K (T-1) else 0)+(if j=T then W sector K (T+1) else 0)
    let overlap (j : ℕ) (a b : ℚ) := max 0 (min x (b-(j:ℚ)*x)-max 0 (a-(j:ℚ)*x))
    let presence (j : ℕ) := if j<K then x-overlap j g c
      else if j<T then x-overlap j g d else overlap j g d
    let exceptional (j : ℕ) := if degree && (j==1) then max 0 (x-max 0 (d-x)) else 0
    let exceptionalSmall (j : ℕ) := if degree && (j==1) then
      max 0 (min x d-max 0 (max g (d-x))) else 0
    let E := ((armHigherOrder D:ℚ)+1)*(1+armModeRankSuffix M)
    let G := armHigherProxyModeGain (D.shifts.contains (1/2)) mass delta pure
      solo presence exceptional exceptionalSmall
    (armHigherPivotProxy D M u x Q).foldl
      (fun a v => max a (-armHigherPivotCharge D M u x Q v.1 v.2)) (-E) =
      min 0 (((armHigherPivotProxyModes D M u x Q).map G).foldl max 0-E) := by
  have hW := proxyMass_closed_widths D M u x Q hQ
  dsimp only at hW ⊢
  obtain ⟨_,hM,_,_⟩ := proxyMass_present_setup D M u x Q hQ
  have hs := (armModeRankSuffix_pos M hM).le
  have hE : 0≤((armHigherOrder D:ℚ)+1)*(1+armModeRankSuffix M) := by positivity
  have hCharge (mode : ArmHigherPivotProxyMode) :=
    proxyMass_mode_charge_of_widths D M u x Q hQ _ _ _ _ _ _ _ hW mode
  exact proxyMass_family_gain_formula D M u x Q _ _ hE hCharge

private theorem proxyMass_key_gain_fold (as bs : List ℕ) (f : ℕ → List ℚ) (s : ℚ)
    (hAB : ∀ j∈as,j∈bs)
    (hBA : ∀ j∈bs,j∈as ∨ ∀ g∈f j,g≤s) :
    (as.flatMap f).foldl max s=(bs.flatMap f).foldl max s := by
  apply proxyMass_fold_max_congr
  · intro a ha
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    exact Or.inr ⟨a,List.mem_flatMap.mpr ⟨j,hAB j hj,ha⟩,le_rfl⟩
  · intro b hb
    obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
    rcases hBA j hj with hj | hsmall
    · exact Or.inr ⟨b,List.mem_flatMap.mpr ⟨j,hj,hb⟩,le_rfl⟩
    · exact Or.inl (hsmall b hb)

private theorem proxyMass_row_cell_mem (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (T : ArmHigherResidualType)
    (hT : T∈(armHigherPivotTypes D M u x Q).1) :
    T.cell∈armHigherResidueCells D M u x := by
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
    (Q.principalPeriods+Q.alternatingPeriods)
  change T∈(armHigherResidueCells D M u x).flatMap (proxyMass_cell_rows M x Q number) at hT
  obtain ⟨I,hI,hT⟩ := List.mem_flatMap.mp hT
  rw [proxyMass_cell_rows_coords M x Q number I T hT]
  exact hI

private theorem proxyMass_solo_key_iff (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (j : ℕ) :
    let rows := (armHigherPivotTypes D M u x Q).1
    j∈((rows.filter (fun T => (rows.filter (fun S => S.cell==T.cell)).length==1)).map
      ArmHigherResidualType.period) ↔
    ∃ I∈armHigherResidueCells D M u x,
      (rows.filter (fun T => T.cell==I)).length=1 ∧
      0<((rows.filter (fun T => T.cell==I)).filter (fun T => T.period==j)).length := by
  dsimp only
  constructor
  · intro hj
    obtain ⟨T,hT,hj⟩ := List.mem_map.mp hj
    obtain ⟨hT,hSolo⟩ := List.mem_filter.mp hT
    refine ⟨T.cell,proxyMass_row_cell_mem D M u x Q T hT,?_,?_⟩
    · exact beq_iff_eq.mp hSolo
    · have hm : T∈((armHigherPivotTypes D M u x Q).1.filter (fun S => S.cell==T.cell)) :=
        List.mem_filter.mpr ⟨hT,beq_iff_eq.mpr rfl⟩
      have ha : ((armHigherPivotTypes D M u x Q).1.filter (fun S => S.cell==T.cell)).any
          (fun S => S.period==j)=true := List.any_eq_true.mpr ⟨T,hm,beq_iff_eq.mpr hj⟩
      rw [proxyMass_any_target] at ha
      exact of_decide_eq_true ha
  · rintro ⟨I,hI,hSolo,hpos⟩
    have ha : ((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)).any
        (fun T => T.period==j)=true := by
      rw [proxyMass_any_target]
      exact decide_eq_true hpos
    obtain ⟨T,hT,hj⟩ := List.any_eq_true.mp ha
    obtain ⟨hT,hcell⟩ := List.mem_filter.mp hT
    have hc : T.cell=I := beq_iff_eq.mp hcell
    apply List.mem_map.mpr
    refine ⟨T,List.mem_filter.mpr ⟨hT,?_⟩,beq_iff_eq.mp hj⟩
    rw [hc]
    exact beq_iff_eq.mpr hSolo

private theorem proxyMass_solo_key_tags (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (j : ℕ)
    (hQ : Q∈armHigherPivots D M u x)
    (hKey : j∈(((armHigherPivotTypes D M u x Q).1.filter (fun T =>
      ((armHigherPivotTypes D M u x Q).1.filter (fun S => S.cell==T.cell)).length==1)).map
        ArmHigherResidualType.period)) :
    (Q.kind=.degreeOne ∧ (j=1 ∨ j=2)) ∨
    (Q.kind≠.degreeOne ∧ (j=Q.principalPeriods-1 ∨
      j=Q.principalPeriods+Q.alternatingPeriods-1 ∨ j=Q.principalPeriods+Q.alternatingPeriods)) := by
  obtain ⟨I,hI,hSolo⟩ := (proxyMass_solo_key_iff D M u x Q j).mp hKey
  obtain ⟨_,hM,hx,_⟩ := proxyMass_present_setup D M u x Q hQ
  obtain ⟨hlo,hlt,_⟩ := armHigherResidueCells_bounds D M u hx hI
  have hy : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  have hs := (armModeRankSuffix_pos M hM).le
  by_cases hk : Q.kind=.degreeOne
  · have hEq : Q=⟨.degreeOne,2,0,1⟩ := by
      have hc := proxyMass_present_cases D M u x Q hQ
      dsimp only at hc
      rcases hc with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · cases hk
      · rfl
      · cases hk
      · cases hk
    subst Q
    refine Or.inl ⟨rfl,?_⟩
    simp only [proxyMass_filter_cell D M u x ⟨.degreeOne,2,0,1⟩ I hI] at hSolo
    have h := (proxyMass_degree_solo_period M x I j hx hy hs
      (proxyMass_degree_move_lt D M u x hQ)).mp hSolo
    rcases h.2 with h | h <;> omega
  · refine Or.inr ⟨hk,?_⟩
    simp only [proxyMass_filter_cell D M u x Q I hI] at hSolo
    have hg := proxyMass_prefix_midpoint_guards D M u x Q hQ hk I hI
    have h := (proxyMass_prefix_solo_period M x Q I j hx hy hs hg.1 hg.2).mp hSolo
    rcases h.2 with h | h | h <;> omega

private theorem proxyMass_clip_translate (g b x : ℚ) (j : ℕ) :
    max 0 (min x (b-(j:ℚ)*x)-max 0 (g-(j:ℚ)*x)) =
    max 0 (min b (((j+1:ℕ):ℚ)*x)-max g ((j:ℚ)*x)) := by
  norm_num only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  by_cases hb : b≤(j:ℚ)*x+x
  · have hb' : b-(j:ℚ)*x≤x := by linarith
    rw [min_eq_right hb',min_eq_left hb]
    by_cases hg : g≤(j:ℚ)*x
    · rw [max_eq_left (sub_nonpos.mpr hg),max_eq_right hg,sub_zero]
    · have hg' : (j:ℚ)*x≤g := le_of_not_ge hg
      rw [max_eq_right (sub_nonneg.mpr hg'),max_eq_left hg']
      congr 1
      ring
  · have hb' : x≤b-(j:ℚ)*x := by linarith
    have hb'' : (j:ℚ)*x+x≤b := le_of_not_ge hb
    rw [min_eq_left hb',min_eq_right hb'']
    by_cases hg : g≤(j:ℚ)*x
    · rw [max_eq_left (sub_nonpos.mpr hg),max_eq_right hg,sub_zero]
      congr 1
      ring
    · have hg' : (j:ℚ)*x≤g := le_of_not_ge hg
      rw [max_eq_right (sub_nonneg.mpr hg'),max_eq_left hg']
      congr 1
      ring

private theorem proxyMass_sector_clip_left (x lo hi R : ℚ) :
    max 0 (min x (min hi R)-max 0 lo)=
      max 0 (min (min x hi) R-max 0 lo) := by rw [min_assoc]

private theorem proxyMass_sector_clip_right (x lo hi R : ℚ) :
    max 0 (min x hi-max 0 (max lo R))=
      max 0 (min x hi-max (max 0 lo) R) := by rw [max_assoc]

private theorem proxyMass_noHalf_sector_zero (x lo hi : ℚ) :
    max 0 (min x hi-max 0 (max lo x))=0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  exact (min_le_left x hi).trans ((le_max_right lo x).trans (le_max_right 0 (max lo x)))

private theorem proxyMass_noHalf_sector_full (x lo hi : ℚ) :
    max 0 (min x (min hi x)-max 0 lo)=max 0 (min x hi-max 0 lo) := by
  rw [min_comm hi x,←min_assoc,min_self]

private theorem proxyMass_seam_body (x g gh : ℚ) (hx : 0<x) :
    armHigherResidue x (x/2+g-gh)=
      x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋:ℚ)) := by
  have ha : (x/2+g-gh)/x=1/2+(g-gh)/x := by
    field_simp [ne_of_gt hx] <;> ring
  unfold armHigherResidue
  rw [ha]
  field_simp [ne_of_gt hx] <;> ring

private theorem proxyMass_vector_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (mode : ArmHigherPivotProxyMode) :
    armHigherPivotCharge D M u x Q (armHigherPivotProxyVector D M u x Q mode).1
      (armHigherPivotProxyVector D M u x Q mode).2 =
    max 0 (((armHigherOrder D:ℚ)+1)*
      (1+armModeRankSuffix M-((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum)+
      ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
        (armHigherPivotProxySym D M u x Q mode T:ℚ))).sum) := by
  simpa only [armHigherPivotProxyVector,proxyReflect] using
    (armHigherProxy_rounding_cost D M u x Q (armHigherPivotProxySym D M u x Q mode))

private theorem proxyMass_sym_shift (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (mode : ArmHigherPivotProxyMode) :
    ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
      (armHigherPivotProxySym D M u x Q mode T:ℚ))).sum =
    ((armHigherPivotTypes D M u x Q).1.map (fun T => armHigherTypeMass T*
      (proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
        (proxySector D M x T) mode T:ℚ))).sum +
      if armHigherOrder D=3 then ((armHigherPivotTypes D M u x Q).1.map armHigherTypeMass).sum else 0 := by
  by_cases h : armHigherOrder D=3
  · simp only [armHigherPivotProxySym,if_pos h,Nat.cast_add,Nat.cast_one,mul_add,mul_one,List.sum_map_add]
  · simp only [armHigherPivotProxySym,if_neg h,add_zero]

/-- Exact ceiling-strip width used by every compressed solo tag. -/
theorem armHigherProxy_solo_strip_width (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u k l : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0<x) :
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if g≤armHigherCellMid I ∧ ⌈(c-armHigherCellMid I)/x⌉₊=k ∧
        ⌈(d-armHigherCellMid I)/x⌉₊=l then (1:ℚ) else 0))).sum =
    max 0 (min x (min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x))-
      max 0 (max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x)))) := by
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  exact proxyMass_two_strips_sum D M u k l x _ _ _ hx (by linarith) (by linarith)
    (Or.inr (by simp [armHigherResidueCuts])) (Or.inr (by simp [armHigherResidueCuts]))
    (Or.inr (by simp [armHigherResidueCuts]))

#print axioms armHigherProxy_solo_period_width
#print axioms armHigherProxy_cell_counts
#print axioms armHigherProxy_pure_width
#print axioms armHigherProxy_exception_widths
#print axioms armHigherProxy_solo_sector_width
#print axioms armHigherProxy_imbalance_width
#print axioms armHigherProxy_presence_width
#print axioms armHigherProxy_solo_strip_width
#print axioms armHigherProxy_degreeOne_mass
#print axioms armHigherProxy_prefix_mass
#print axioms armHigherProxy_rounding_cost
#print axioms armHigherProxy_reflected_cost
end CatalanCore.Uniform.Content.Generic.UR




