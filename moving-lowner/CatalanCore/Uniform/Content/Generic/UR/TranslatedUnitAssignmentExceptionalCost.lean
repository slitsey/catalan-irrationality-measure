module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCover
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCover
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Count
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR

private theorem unitIndicator (P : Prop) [Decidable P] :
    ((decide P).toNat:ℤ)=if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

private theorem unitCount_presence (xs : List ℕ) (t : ℕ) (h : xs.Nodup) :
    xs.count t=(xs.contains t).toNat := by
  by_cases ht : t∈xs
  · simp [List.count_eq_one_of_mem h ht,ht]
  · simp [List.count_eq_zero_of_not_mem ht,ht]

private theorem unitAny_other (xs : List ℕ) (t : ℕ) (h : xs.Nodup) :
    xs.any (fun j => j != t)=decide ((xs.contains t).toNat<xs.length) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.decide_iff,←unitCount_presence xs t h,List.count_lt_length_iff]
  simp only [List.any_eq_true,bne_iff_ne]

private theorem unitSpike_sum (A B t : ℕ) (xs : List ℕ) :
    ((xs.map (fun j => if j=t then A else B)).sum : ℤ)=
      (B:ℤ)*xs.length+((A:ℤ)-B)*xs.count t := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : a=t
    · subst a
      simp only [List.map_cons,List.sum_cons,if_pos rfl,List.length_cons,
        List.count_cons,beq_self_eq_true,cond_true]
      simp only [ite_true,ite_false,Nat.cast_add,Nat.cast_one,ih]
      ring
    · simp only [List.map_cons,List.sum_cons,if_neg ha,List.length_cons,
        List.count_cons,beq_iff_eq,ha,cond_false]
      simp only [ite_true,ite_false,Nat.cast_add,Nat.cast_one,ih]
      ring

private theorem unitExceptional_side_sum (H δ t : ℕ) (c : LownerArmClosedUnitCell)
    (side : Bool) (xs : List ℕ) (hxs : xs.Nodup) :
    ((xs.map (unitExceptionalQ H δ c t side)).sum : ℤ)=
      ((H+δ:ℕ):ℤ)*xs.length+
        (((H-δ + if unitCentral c t then (if side then 2*δ else 2)
          else if (if side then c.left else c.right).any (fun k => k != t)
            then 2 else 0 : ℕ):ℤ)-(H+δ:ℕ))*(xs.contains t).toNat := by
  unfold unitExceptionalQ
  rw [unitSpike_sum,unitCount_presence xs t hxs]

/-- Exact exceptional-period cell cost from L3C-R-UNIT-COVER:69–73.
The no-duplicate hypotheses hold for the actual physical period lists. -/
private theorem unitExceptionalQ_cost (H δ t : ℕ) (c : LownerArmClosedUnitCell)
    (hδH : δ≤H) (hl : c.left.Nodup) (hr : c.right.Nodup) :
    (((c.left.map (unitExceptionalQ H δ c t false)).sum+
      (c.right.map (unitExceptionalQ H δ c t true)).sum : ℕ):ℤ)=
      (H:ℤ)*c.size+2*(c.periodStats 0 t).unitExtra+
        (δ:ℤ)*((c.size:ℤ)-2*(c.periodStats 0 t).present+
          2*(c.periodStats 0 t).central.toNat) := by
  have hs : ((H-δ:ℕ):ℤ)=(H:ℤ)-δ := by omega
  rw [Nat.cast_add,unitExceptional_side_sum H δ t c false c.left hl,
    unitExceptional_side_sum H δ t c true c.right hr]
  simp only [eq_self_iff_true,Bool.false_eq_true,ite_true,ite_false]
  rw [unitAny_other c.left t hl,unitAny_other c.right t hr]
  by_cases hL : t∈c.left <;> by_cases hR : t∈c.right <;>
    cases ht : (t != 0) <;>
    simp [LownerArmClosedUnitCell.size,LownerArmClosedUnitCell.periodStats,
      LownerArmClosedPeriodStats.unitExtra,unitCentral,hL,hR,ht] <;>
    push_cast <;> (try rw [hs]) <;> (try simp only [unitIndicator]) <;> ring_nf <;> split_ifs <;> simp_all <;> ring

#print axioms unitCount_presence
#print axioms unitAny_other
#print axioms unitExceptionalQ_cost
end CatalanCore.Uniform.Content.Generic.UR
