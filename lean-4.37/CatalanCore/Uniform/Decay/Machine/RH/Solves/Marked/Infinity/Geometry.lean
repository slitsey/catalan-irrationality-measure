module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Matrix Metric Bornology CatalanMeasure.Parametric

def exterior (R : ℝ) : Set ℂ := {z | R < ‖z‖}

theorem exterior_open (R : ℝ) : IsOpen (exterior R) := isOpen_lt continuous_const continuous_norm

theorem exterior_cobounded (R : ℝ) : exterior R ∈ cobounded ℂ := by
  change ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖
  exact tendsto_norm_cobounded_atTop.eventually_gt_atTop R

theorem exterior_nonzero {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z ∈ exterior R) : z ≠ 0 := by
  intro he
  subst z
  change R < ‖(0 : ℂ)‖ at hz
  norm_num at hz
  linarith

theorem real_exterior_sides {P : Parameters} (C : Curve P) {R : ℝ}
    (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R) {x : ℝ} (hx : (x : ℂ) ∈ exterior R) :
    x < C.uL ∨ C.m₂ < x := by
  have hx' : R < |x| := by simpa only [exterior, mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs] using hx
  by_cases hn : x < 0
  · left
    rw [abs_of_neg hn] at hx'
    linarith
  · right
    rw [abs_of_nonneg (not_lt.mp hn)] at hx'
    linarith

theorem endOrder_inside {P : Parameters} (C : Curve P) {p : ℝ × (Fin 4 → ℝ)}
    (hp : p ∈ C.toEnds.endOrder) : p.1 ∈ Icc C.uL C.m₂ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  simp only [Ends.endOrder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor <;> linarith

theorem real_interval_not_exterior {P : Parameters} (C : Curve P) {R : ℝ}
    (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R) {x : ℝ} (hx : x ∈ Icc C.uL C.m₂) :
    (x : ℂ) ∉ exterior R := by
  intro hz
  rcases real_exterior_sides C hL hM hz with h | h
  · linarith [hx.1]
  · linarith [hx.2]

theorem exists_exterior_radius {P : Parameters} (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) :
    ∃ R : ℝ, 1 < R ∧ -C.uL < R ∧ C.m₂ < R ∧
      ∀ z : ℂ, z ∈ exterior R → ∀ j t k o, lensMatrix P D j t k o z = 1 := by
  let S : Set ℂ := D.left ∪ D.right ∪ D.rowLeft ∪ D.rowRight ∪ D.column
  have hS : IsBounded S := (((hD.bounded_left.union hD.bounded_right).union hD.bounded_rowLeft).union
    hD.bounded_rowRight).union hD.bounded_column
  obtain ⟨A, hA⟩ := hS.exists_norm_le
  let R : ℝ := max A (max 1 (max (-C.uL) C.m₂)) + 1
  have hAR : A < R := by dsimp [R]; linarith [le_max_left A (max 1 (max (-C.uL) C.m₂))]
  have h1R : 1 < R := by dsimp [R]; linarith [le_max_right A (max 1 (max (-C.uL) C.m₂)), le_max_left 1 (max (-C.uL) C.m₂)]
  have hLR : -C.uL < R := by dsimp [R]; linarith [le_max_right A (max 1 (max (-C.uL) C.m₂)), le_max_right 1 (max (-C.uL) C.m₂), le_max_left (-C.uL) C.m₂]
  have hMR : C.m₂ < R := by dsimp [R]; linarith [le_max_right A (max 1 (max (-C.uL) C.m₂)), le_max_right 1 (max (-C.uL) C.m₂), le_max_right (-C.uL) C.m₂]
  refine ⟨R, h1R, hLR, hMR, ?_⟩
  intro z hz j t k o
  have hn : z ∉ S := by
    intro hs
    have hb := hA z hs
    change R < ‖z‖ at hz
    linarith
  have hns : star z ∉ S := by
    intro hs
    have hb := hA (star z) hs
    rw [norm_star] at hb
    change R < ‖z‖ at hz
    linarith
  simp only [S, mem_union, not_or] at hn hns
  obtain ⟨⟨⟨⟨hl, hr⟩, hrl⟩, hrr⟩, hc⟩ := hn
  obtain ⟨⟨⟨⟨hsl, hsr⟩, hsrl⟩, hsrr⟩, hsc⟩ := hns
  change (starRingEnd ℂ) z ∉ D.rowLeft at hsrl
  change (starRingEnd ℂ) z ∉ D.rowRight at hsrr
  change (starRingEnd ℂ) z ∉ D.column at hsc
  simp [lensMatrix, signedOpening, hl, hr, hrl, hrr, hc, hsrl, hsrr, hsc]

#print axioms exists_exterior_radius

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
