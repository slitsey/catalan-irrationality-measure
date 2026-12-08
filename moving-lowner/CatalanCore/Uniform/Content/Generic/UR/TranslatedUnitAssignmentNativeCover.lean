module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCover
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCover
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR

private def unitSidePeriods (c : LownerArmClosedUnitCell) (side : Bool) : List ℕ :=
  if side then c.right else c.left

private theorem unitBaselineQ_high_sides (H : ℕ) (c : LownerArmClosedUnitCell)
    (side : Bool) (j k : ℕ) (hzero : j≠0 ∨ k≠0) :
    2*(H+1)≤unitBaselineQ H c side j+unitBaselineQ H c (!side) k := by
  cases side
  · exact unitBaselineQ_high H c j k hzero
  · simpa only [Bool.not_true,Nat.add_comm] using
      unitBaselineQ_high H c k j hzero.symm

private theorem unitExceptionalQ_high_sides (H δ t : ℕ)
    (c : LownerArmClosedUnitCell) (side : Bool) (j k : ℕ)
    (hj : j∈unitSidePeriods c side) (hk : k∈unitSidePeriods c (!side))
    (hzero : j≠0 ∨ k≠0) (hδ : 1≤δ) (hδH : δ≤H) :
    2*(H+1)≤unitExceptionalQ H δ c t side j+unitExceptionalQ H δ c t (!side) k := by
  cases side
  · exact unitExceptionalQ_high H δ c t j k hj hk hzero hδ hδH
  · simpa only [Bool.not_true,Nat.add_comm] using
      unitExceptionalQ_high H δ c t k j hk hj hzero.symm hδ hδH

/-- The written doubled baseline vector, rounded by floor/ceil, covers
an actual edge once its native period/residue classification is read. -/
private theorem unitBaseline_rounded_cover (H w j k : ℕ)
    (c d : LownerArmClosedUnitCell) (left right congruent : Bool)
    (hCost : w ≤ (if j=0 ∧ k=0 then 0 else if congruent then H+1
      else if j=k then 0 else H))
    (hSame : congruent=true → d=c ∧ right=(!left)) :
    w≤unitBaselineQ H c left j/2+(unitBaselineQ H d right k+1)/2 := by
  apply unitRounded_cover
  by_cases hz : j=0 ∧ k=0
  · simp only [if_pos hz] at hCost
    omega
  · by_cases hc : congruent=true
    · obtain ⟨hd,hr⟩ := hSame hc
      subst d
      subst right
      have hp : j≠0 ∨ k≠0 := by omega
      have hq := unitBaselineQ_high_sides H c left j k hp
      simp only [if_neg hz,hc,ite_true] at hCost
      omega
    · have hl := (unitBaselineQ_bounds H c left j).1
      have hr := (unitBaselineQ_bounds H d right k).1
      simp only [if_neg hz,hc,Bool.false_eq_true,ite_false] at hCost
      split_ifs at hCost <;> omega

/-- The exceptional-period vector has the same cover property. The
column parity is flipped, as in L3C-R-UNIT-COVER:39–41. -/
private theorem unitExceptional_rounded_cover (H δ t w j k : ℕ)
    (c d : LownerArmClosedUnitCell) (left right congruent : Bool)
    (hj : j∈unitSidePeriods c left) (hk : k∈unitSidePeriods d right)
    (hδ : 1≤δ) (hδH : δ≤H)
    (hCost : w ≤ (if j=0 ∧ k=0 then 0 else if congruent then H+1
      else if j=k then 0 else H))
    (hSame : congruent=true → d=c ∧ right=(!left)) :
    w≤unitExceptionalQ H δ c t left j/2+(unitExceptionalQ H δ d t right k+1)/2 := by
  apply unitRounded_cover
  by_cases hz : j=0 ∧ k=0
  · simp only [if_pos hz] at hCost
    omega
  · by_cases hc : congruent=true
    · obtain ⟨hd,hr⟩ := hSame hc
      subst d
      subst right
      have hp : j≠0 ∨ k≠0 := by omega
      have hq := unitExceptionalQ_high_sides H δ t c left j k hj hk hp hδ hδH
      simp only [if_neg hz,hc,ite_true] at hCost
      omega
    · simp only [if_neg hz,hc,Bool.false_eq_true,ite_false] at hCost
      by_cases he : j=k
      · simp only [if_pos he] at hCost
        omega
      · have hq := unitExceptionalQ_cross H δ c d t left right j k hδ hδH he
        simp only [if_neg he] at hCost
        omega

private theorem unitRounded_cost (q : ℕ) : q/2+(q+1)/2=q := by omega

#print axioms unitBaseline_rounded_cover
#print axioms unitExceptional_rounded_cover
#print axioms unitRounded_cost
end CatalanCore.Uniform.Content.Generic.UR
