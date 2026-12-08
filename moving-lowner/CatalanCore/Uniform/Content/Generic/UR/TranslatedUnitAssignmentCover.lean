module
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmHigherClosedUnit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR

/- L3C-R-UNIT-COVER:67. Choose one of the three explicitly written
covers of the local high-edge graph; no potential search occurs. -/
private def unitBaselineCover (c : LownerArmClosedUnitCell) (side : Bool) (j : ℕ) : Bool :=
  let positive := c.left.countP (· != 0)+c.right.countP (· != 0)
  if c.left.length≤c.right.length ∧ c.left.length≤positive then !side
  else if c.right.length≤positive then side else j != 0

private def unitBaselineQ (H : ℕ) (c : LownerArmClosedUnitCell) (side : Bool) (j : ℕ) : ℕ :=
  H + if unitBaselineCover c side j then 2 else 0

private theorem unitBaselineCover_high (c : LownerArmClosedUnitCell) (j k : ℕ)
    (h : j≠0 ∨ k≠0) :
    unitBaselineCover c false j=true ∨ unitBaselineCover c true k=true := by
  dsimp only [unitBaselineCover]
  split_ifs <;> simp_all

private theorem unitBaselineQ_bounds (H : ℕ) (c : LownerArmClosedUnitCell)
    (side : Bool) (j : ℕ) :
    H≤unitBaselineQ H c side j ∧ unitBaselineQ H c side j≤2*(H+1) := by
  unfold unitBaselineQ
  split_ifs <;> omega

private theorem unitBaselineQ_high (H : ℕ) (c : LownerArmClosedUnitCell) (j k : ℕ)
    (h : j≠0 ∨ k≠0) :
    2*(H+1)≤unitBaselineQ H c false j+unitBaselineQ H c true k := by
  have hj := (unitBaselineQ_bounds H c false j).1
  have hk := (unitBaselineQ_bounds H c true k).1
  rcases unitBaselineCover_high c j k h with hc | hc
  · simp only [unitBaselineQ,hc,ite_true] at *
    omega
  · simp only [unitBaselineQ,hc,ite_true] at *
    omega

private def unitCentral (c : LownerArmClosedUnitCell) (t : ℕ) : Bool :=
  c.left.contains t && c.right.contains t && (t != 0)

/- L3C-R-UNIT-COVER:69-73. The two endpoints δ=1,H are used by the
runtime line formula; feasibility below holds for every 1≤δ≤H. -/
private def unitExceptionalQ (H δ : ℕ) (c : LownerArmClosedUnitCell)
    (t : ℕ) (side : Bool) (j : ℕ) : ℕ :=
  if j=t then
    H-δ + if unitCentral c t then (if side then 2*δ else 2)
      else if (if side then c.left else c.right).any (fun k => k != t) then 2 else 0
  else H+δ

private theorem unitExceptionalQ_bounds (H δ : ℕ) (c : LownerArmClosedUnitCell)
    (t : ℕ) (side : Bool) (j : ℕ) (hδ : 1≤δ) (hδH : δ≤H) :
    H-δ≤unitExceptionalQ H δ c t side j ∧
      unitExceptionalQ H δ c t side j≤2*(H+1) := by
  cases side <;> unfold unitExceptionalQ <;> split_ifs <;> omega

private theorem unitExceptionalQ_outside (H δ : ℕ) (c : LownerArmClosedUnitCell)
    (t : ℕ) (side : Bool) (j : ℕ) (hj : j≠t) :
    unitExceptionalQ H δ c t side j=H+δ := by
  simp only [unitExceptionalQ,hj,ite_false]

private theorem unitExceptionalQ_cross (H δ : ℕ)
    (c d : LownerArmClosedUnitCell) (t : ℕ) (left right : Bool) (j k : ℕ)
    (hδ : 1≤δ) (hδH : δ≤H) (hjk : j≠k) :
    2*H≤unitExceptionalQ H δ c t left j+unitExceptionalQ H δ d t right k := by
  have hj := (unitExceptionalQ_bounds H δ c t left j hδ hδH).1
  have hk := (unitExceptionalQ_bounds H δ d t right k hδ hδH).1
  by_cases ha : j=t
  · have hb : k≠t := by omega
    rw [unitExceptionalQ_outside H δ d t right k hb]
    omega
  · rw [unitExceptionalQ_outside H δ c t left j ha]
    omega

private theorem unitExceptionalQ_high (H δ : ℕ) (c : LownerArmClosedUnitCell)
    (t j k : ℕ) (hj : j∈c.left) (hk : k∈c.right)
    (hzero : j≠0 ∨ k≠0) (hδ : 1≤δ) (hδH : δ≤H) :
    2*(H+1)≤unitExceptionalQ H δ c t false j+unitExceptionalQ H δ c t true k := by
  by_cases ha : j=t
  · subst j
    by_cases hb : k=t
    · subst k
      have ht : t≠0 := by tauto
      have hl : c.left.contains t=true := List.contains_iff_mem.mpr hj
      have hr : c.right.contains t=true := List.contains_iff_mem.mpr hk
      have hc : unitCentral c t=true := by simp [unitCentral,hj,hk,ht]
      simp [unitExceptionalQ,hc] <;> omega
    · have hs : c.right.any (fun k => k != t)=true :=
        List.any_eq_true.mpr ⟨k,hk,by simpa using hb⟩
      rw [unitExceptionalQ_outside H δ c t true k hb]
      by_cases hc : unitCentral c t=true
      · simp [unitExceptionalQ,hc] <;> omega
      · simp [unitExceptionalQ,hc,hs] <;> omega
  · by_cases hb : k=t
    · subst k
      have hs : c.left.any (fun j => j != t)=true :=
        List.any_eq_true.mpr ⟨j,hj,by simpa using ha⟩
      rw [unitExceptionalQ_outside H δ c t false j ha]
      by_cases hc : unitCentral c t=true
      · simp [unitExceptionalQ,hc] <;> omega
      · simp [unitExceptionalQ,hc,hs] <;> omega
    · rw [unitExceptionalQ_outside H δ c t false j ha,
        unitExceptionalQ_outside H δ c t true k hb]
      omega

private theorem unitRounded_cover (a b w : ℕ) (h : 2*w≤a+b) :
    w≤a/2+(b+1)/2 := by omega

#print axioms unitBaselineQ_high
#print axioms unitExceptionalQ_bounds
#print axioms unitExceptionalQ_cross
#print axioms unitExceptionalQ_high
#print axioms unitRounded_cover
end CatalanCore.Uniform.Content.Generic.UR
