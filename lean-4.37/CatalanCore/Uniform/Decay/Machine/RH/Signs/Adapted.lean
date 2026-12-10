module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.CurveCollars
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.FirstLenses

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Metric Complex Bornology
open CatalanMeasure.Parametric
namespace Curve
variable {P : Parameters} (C : Curve P)

/-- One positive radius regularizes all three band primitives without
changing their values on the bands. -/
theorem exists_band_radius : ∃ η : ℝ, 0 < η ∧
    (∀ x ∈ Icc C.uL (-1), η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ) - 1‖) ∧
    (∀ x ∈ Icc C.m₁ C.m₂, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ) - 1‖) ∧
    (∀ x ∈ Icc C.s₁ C.s₂, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ) - 1‖) := by
  have hm : 0 < C.m₁ - 1 := sub_pos.mpr C.order.2.2.2.2.2.2.1
  have hs : 0 < C.s₁ := C.order.2.2.2.1
  have ht : 0 < 1 - C.s₂ := sub_pos.mpr C.order.2.2.2.2.2.1
  let d : ℝ := min 1 (min (C.m₁ - 1) (min C.s₁ (1 - C.s₂)))
  have hd : 0 < d := lt_min zero_lt_one (lt_min hm (lt_min hs ht))
  have hη : 0 < d / 2 := by positivity
  have hhalf : d / 2 < d := half_lt_self hd
  have h1 : d / 2 < 1 := hhalf.trans_le (min_le_left _ _)
  have hm1 : d / 2 < C.m₁ - 1 := hhalf.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs1 : d / 2 < C.s₁ := hhalf.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs2 : d / 2 < 1 - C.s₂ := hhalf.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hnorm (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨d / 2, hη, ?_, ?_, ?_⟩
  · intro x hx
    rw [Complex.norm_real, Real.norm_eq_abs, hnorm,
      abs_of_neg (by linarith [hx.2] : x < 0), abs_of_neg (by linarith [hx.2] : x - 1 < 0)]
    constructor <;> linarith [hx.2]
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < x - 1 := by linarith [hx.1]
    rw [Complex.norm_real, Real.norm_eq_abs, hnorm, abs_of_pos hx0, abs_of_pos hx1]
    exact ⟨h1.trans_le (by linarith [hx.1]), hm1.trans_le (by linarith [hx.1])⟩
  · intro x hx
    have hx0 : 0 < x := hs.trans_le hx.1
    have hx1 : x - 1 < 0 := by linarith [hx.2]
    rw [Complex.norm_real, Real.norm_eq_abs, hnorm, abs_of_pos hx0, abs_of_neg hx1]
    exact ⟨hs1.trans_le hx.1, hs2.trans_le (by linarith [hx.2])⟩

/-- The first regions and the three positive band collars form adapted lenses. -/
theorem exists_adapted_lenses (hP : Admissible P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : Solves.Lenses, D.Adapted C δ := by
  obtain ⟨F⟩ := C.exists_firstLenses hP hδ
  obtain ⟨η, hη, hηL, hηR, hηC⟩ := C.exists_band_radius
  obtain ⟨UL, hULo, hULb, hULup, hULcl, hULtrace, hULcollar, hULpos⟩ :=
    C.exists_row_band_collar hP hη C.order.1 (J := 1) (Or.inl rfl)
      (by intro x hx; simpa [Ends.interval] using hx) C.end_uL.1
      (C.g_row C.uL (Or.inl rfl)) hηL F.open_left F.rowLeft_interval
  obtain ⟨UR, hURo, hURb, hURup, hURcl, hURtrace, hURcollar, hURpos⟩ :=
    C.exists_row_band_collar hP hη C.order.2.2.2.2.2.2.2 (J := 7) (Or.inr rfl)
      (by intro x hx; simpa [Ends.interval] using hx) C.end_m₁.1
      (C.rowPhase_eq_zero_right_closed hP C.m₁ ⟨le_rfl, C.order.2.2.2.2.2.2.2.le⟩)
      hηR F.open_right F.rowRight_interval
  let V : Set ℂ := (closure F.left ∪ closure F.right)ᶜ
  have hVo : IsOpen V := (isClosed_closure.union isClosed_closure).isOpen_compl
  have hCV : Complex.ofReal '' Icc C.s₁ C.s₂ ⊆ V :=
    fun z hz => disjoint_left.mp F.column_avoid_first hz
  obtain ⟨UC, hUCo, hUCb, hUCup, hUCcl, hUCtrace, hUCcollar, hUCpos⟩ :=
    C.exists_column_band_collar hη hηC hVo hCV
  have hLR : Disjoint (closure UL) (closure UR) :=
    F.first_disjoint.mono (hULcl.trans subset_closure) (hURcl.trans subset_closure)
  have hLC : Disjoint (closure UL) (closure UC) := by
    apply disjoint_left.mpr
    intro z hzL hzC
    exact (hUCcl hzC) (Or.inl (subset_closure (hULcl hzL)))
  have hRC : Disjoint (closure UR) (closure UC) := by
    apply disjoint_left.mpr
    intro z hzR hzC
    exact (hUCcl hzC) (Or.inr (subset_closure (hURcl hzR)))
  have hpair : Pairwise (fun a b : Fin 3 => Disjoint
      ((![closure UL, closure UR, closure UC] : Fin 3 → Set ℂ) a)
      ((![closure UL, closure UR, closure UC] : Fin 3 → Set ℂ) b)) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | exact False.elim (hab rfl) | exact hLR | exact hLR.symm | exact hLC | exact hLC.symm | exact hRC | exact hRC.symm
  let D : Solves.Lenses := { left := F.left, right := F.right, rowLeft := UL, rowRight := UR, column := UC }
  refine ⟨D, {
    open_left := F.open_left
    open_right := F.open_right
    open_rowLeft := hULo
    open_rowRight := hURo
    open_column := hUCo
    bounded_left := F.bounded_left
    bounded_right := F.bounded_right
    bounded_rowLeft := hULb
    bounded_rowRight := hURb
    bounded_column := hUCb
    symmetric_left := F.symmetric_left
    symmetric_right := F.symmetric_right
    rowLeft_upper := hULup
    rowRight_upper := hURup
    column_upper := hUCup
    first_disjoint := F.first_disjoint
    right_free := F.right_free
    left_free := F.left_free
    left_trace := F.left_trace
    left_sign := F.left_sign
    right_sign := F.right_sign
    positive_exterior := F.positive_exterior
    rowLeft_in_first := hULcl
    rowRight_in_first := hURcl
    column_outside_first := ?_
    rowLeft_trace := hULtrace
    rowRight_trace := hURtrace
    column_trace := hUCtrace
    rowLeft_collar := hULcollar
    rowRight_collar := hURcollar
    column_collar := hUCcollar
    rowLeft_positive := hULpos
    rowRight_positive := hURpos
    column_positive := hUCpos
    bands_disjoint := hpair }⟩
  exact disjoint_left.mpr (fun z hz => hUCcl hz)

#print axioms exists_adapted_lenses
end Curve
end CatalanCore.Uniform.Decay.Machine.RH

