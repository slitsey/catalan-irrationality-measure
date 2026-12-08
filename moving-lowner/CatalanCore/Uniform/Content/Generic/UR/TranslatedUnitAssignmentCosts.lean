module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCover
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCover
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR

private theorem unitBoolCount_sum (xs : List ℕ) (f : ℕ → Bool) :
    (xs.map (fun j => (if f j then 1 else 0 : ℕ))).sum=xs.countP f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    omega

private theorem unitBaselineCount (c : LownerArmClosedUnitCell) :
    (c.left.map (fun j => (if unitBaselineCover c false j then 1 else 0 : ℕ))).sum+
      (c.right.map (fun j => (if unitBaselineCover c true j then 1 else 0 : ℕ))).sum=
      c.cover 0 := by
  let positive := c.left.countP (· != 0)+c.right.countP (· != 0)
  change _=min (min c.left.length c.right.length) positive
  by_cases hL : c.left.length≤c.right.length ∧ c.left.length≤positive
  · have hc : unitBaselineCover c = fun side _ => !side := by
      funext side j
      change (if c.left.length≤c.right.length ∧ c.left.length≤positive then !side
        else if c.right.length≤positive then side else j != 0)=!side
      rw [if_pos hL]
    rw [hc]
    simp [List.map_const',List.sum_replicate_nat,
      min_eq_left hL.1,min_eq_left hL.2]
  · by_cases hR : c.right.length≤positive
    · have hRL : c.right.length≤c.left.length := by omega
      have hc : unitBaselineCover c = fun side _ => side := by
        funext side j
        change (if c.left.length≤c.right.length ∧ c.left.length≤positive then !side
          else if c.right.length≤positive then side else j != 0)=side
        rw [if_neg hL,if_pos hR]
      rw [hc]
      simp [List.map_const',List.sum_replicate_nat,
        min_eq_right hRL,min_eq_left hR]
    · have hpL : positive≤c.left.length := by omega
      have hpR : positive≤c.right.length := by omega
      have hp : positive≤min c.left.length c.right.length := le_min hpL hpR
      have hc : unitBaselineCover c = fun _ j => j != 0 := by
        funext side j
        change (if c.left.length≤c.right.length ∧ c.left.length≤positive then !side
          else if c.right.length≤positive then side else j != 0)=(j != 0)
        rw [if_neg hL,if_neg hR]
      rw [hc,unitBoolCount_sum,unitBoolCount_sum]
      exact (min_eq_right hp).symm

private theorem unitBaseline_sum (H : ℕ) (xs : List ℕ) (f : ℕ → Bool) :
    (xs.map (fun j => H+if f j then 2 else 0)).sum=
      H*xs.length+2*(xs.map (fun j => (if f j then 1 else 0 : ℕ))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_add,Nat.mul_one]
    cases hf : f a <;> simp [hf] <;> omega

/-- The constructed baseline potential has precisely the written cell cost,
not merely a feasible bound. This is the H*S+2*K candidate's arithmetic. -/
private theorem unitBaselineQ_cost (H : ℕ) (c : LownerArmClosedUnitCell) :
    (c.left.map (unitBaselineQ H c false)).sum+
      (c.right.map (unitBaselineQ H c true)).sum=H*c.size+2*c.cover 0 := by
  have hc := unitBaselineCount c
  unfold unitBaselineQ
  rw [unitBaseline_sum,unitBaseline_sum]
  simp only [LownerArmClosedUnitCell.size,Nat.mul_add]
  omega

#print axioms unitBaselineCount
#print axioms unitBaselineQ_cost
end CatalanCore.Uniform.Content.Generic.UR
