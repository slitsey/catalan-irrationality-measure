module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LeftRegion
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RightRegion

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Bornology
open CatalanMeasure.Parametric

structure FirstLenses {P : Parameters} (C : Curve P) (δ : ℝ) where
  left : Set ℂ
  right : Set ℂ
  open_left : IsOpen left
  open_right : IsOpen right
  bounded_left : IsBounded left
  bounded_right : IsBounded right
  symmetric_left : ∀ z : ℂ, z ∈ left ↔ star z ∈ left
  symmetric_right : ∀ z : ℂ, z ∈ right ↔ star z ∈ right
  first_disjoint : Disjoint (closure left) (closure right)
  right_free : Disjoint (closure right) (Complex.ofReal '' Icc C.cb 1)
  left_free : Disjoint (closure left) (Complex.ofReal '' Ioo C.cb 1)
  left_trace : ∃ xL : ℝ, xL < C.uL ∧
    (∀ x : ℝ, (x : ℂ) ∈ left ↔ xL < x ∧ x < C.cb) ∧
    (∀ x ≤ xL, C.lensPhase x < -1) ∧
    (∀ x : ℝ, (x : ℂ) ∈ closure left ↔ xL ≤ x ∧ x ≤ C.cb)
  left_sign : ∀ z ∈ frontier left, 0 < z.im → C.lensPhase z < 0
  right_sign : ∀ z ∈ frontier right, 0 ≤ z.im → C.lensPhase z < δ / (2 * P.n0)
  positive_exterior : ∀ x : ℝ, 1 < x → (x : ℂ) ∉ right → C.lensPhase x < δ / (2 * P.n0)
  rowLeft_interval : Complex.ofReal '' Icc C.uL (-1) ⊆ left
  rowRight_interval : Complex.ofReal '' Icc C.m₁ C.m₂ ⊆ right
  column_avoid_first : Disjoint (Complex.ofReal '' Icc C.s₁ C.s₂) (closure left ∪ closure right)

theorem star_mem_ofReal_image_iff (T : Set ℝ) (z : ℂ) :
    z ∈ Complex.ofReal '' T ↔ star z ∈ Complex.ofReal '' T := by
  have hm (w : ℂ) : w ∈ Complex.ofReal '' T → star w ∈ Complex.ofReal '' T := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  exact ⟨hm z, fun h => by simpa using hm (star z) h⟩

namespace Curve
variable {P : Parameters} (C : Curve P)

theorem exists_firstLenses (hP : Admissible P) {δ : ℝ} (hδ : 0 < δ) : Nonempty (FirstLenses C δ) := by
  obtain ⟨xL, γ, r, hxL, hr, htail, hγ, h1, hstart, hup, hneg⟩ := C.lens hP
  have h0 : γ 0 = C.cb := by simpa using hstart 0 ⟨le_rfl, hr.le⟩
  have hcbneg : C.cb < 0 := C.order.2.2.1
  have huL : C.uL < -1 := C.order.1
  have hnegcb : -1 < C.cb := C.order.2.1
  have hm1 : (1 : ℝ) < C.m₁ := C.order.2.2.2.2.2.2.1
  have hcb1 : C.cb ≤ 1 := by linarith
  have hxlcb : xL < C.cb := by linarith
  obtain ⟨L, hLo, hLb, hLs, hLtrace, hLcltrace, hLsign⟩ :=
    exists_reflected_path_region hγ hxlcb h0 h1 hup hneg
  have hLclosed (x : ℝ) : (x : ℂ) ∈ closure L ↔ xL ≤ x ∧ x ≤ C.cb := by
    have hclosed : IsClosed {u : ℝ | (u : ℂ) ∈ closure L} :=
      isClosed_closure.preimage Complex.continuous_ofReal
    have hsub : Ioo xL C.cb ⊆ {u : ℝ | (u : ℂ) ∈ closure L} :=
      fun u hu => subset_closure ((hLtrace u).mpr hu)
    have hcl := closure_minimal hsub hclosed
    rw [closure_Ioo hxlcb.ne] at hcl
    exact ⟨hLcltrace x, fun hx => hcl hx⟩
  have hLstar (z : ℂ) : star z ∈ frontier L ↔ z ∈ frontier L := by
    change (star z ∈ closure L ∧ star z ∉ interior L) ↔ (z ∈ closure L ∧ z ∉ interior L)
    rw [hLo.interior_eq, star_mem_closure_iff hLs z, ← hLs z]
  have hLfr : ∀ z ∈ frontier L, C.reflectedLensPhase z ≤ 0 := by
    intro z hz
    by_cases hzi : 0 < z.im
    · rw [C.reflectedLensPhase_eq hzi.le]
      exact (hLsign z hz hzi).le
    by_cases hzl : z.im < 0
    · have hstarim : 0 < (star z).im := by simpa only [← starRingEnd_apply, Complex.conj_im] using neg_pos.mpr hzl
      rw [← C.reflectedLensPhase_star z, C.reflectedLensPhase_eq hstarim.le]
      exact (hLsign (star z) ((hLstar z).mpr hz) hstarim).le
    have hz0 : z.im = 0 := le_antisymm (le_of_not_gt hzi) (le_of_not_gt hzl)
    have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz0]
    have hxcl : xL ≤ z.re ∧ z.re ≤ C.cb := hLcltrace z.re (by simpa only [← hzeq] using hz.1)
    have hxn : ¬ (xL < z.re ∧ z.re < C.cb) := by
      intro hh
      apply hz.2
      rw [hLo.interior_eq]
      rw [hzeq]
      exact (hLtrace z.re).mpr hh
    have he : z.re = xL ∨ z.re = C.cb := by
      by_cases hh : z.re = xL
      · exact Or.inl hh
      · right
        have hgt : xL < z.re := lt_of_le_of_ne hxcl.1 (Ne.symm hh)
        exact le_antisymm hxcl.2 (le_of_not_gt (fun ht => hxn ⟨hgt, ht⟩))
    rw [C.reflectedLensPhase_eq (by rw [hz0])]
    rcases he with he | he
    · rw [hzeq, he]
      exact (lt_trans (htail xL le_rfl) (by norm_num : (-1 : ℝ) < 0)).le
    · rw [hzeq, he, C.lensPhase_eq_zero_on_free C.cb ⟨le_rfl, hcb1⟩]
  let S : Set ℂ := Complex.ofReal '' Icc C.cb 1
  let J : Set ℂ := Complex.ofReal '' Icc C.m₁ C.m₂
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hJ : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
  have hSF : ∀ z ∈ S, C.reflectedLensPhase z ≤ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [C.reflectedLensPhase_eq (by simp), C.lensPhase_eq_zero_on_free x hx]
  have hJB : Disjoint J (closure L) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hh
    have hl := (hLcltrace x hh).2
    linarith [hx.1]
  have hJS : Disjoint J S := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy : y = x := by exact_mod_cast he
    linarith [hx.1, hy.2]
  have hn : 0 < (P.n0 : ℝ) := by exact_mod_cast hP.1
  let c : ℝ := δ / (2 * P.n0)
  have hc : 0 < c := div_pos hδ (by positivity)
  obtain ⟨R, hRo, hRb, hRs, hRB, hRS, hJR, hRfr, hRcover⟩ :=
    exists_right_phase_region (F := C.reflectedLensPhase) (c := c) (B := closure L) (S := S) (J := J)
      C.continuous_reflectedLensPhase C.reflectedLensPhase_star hc
      (C.reflectedLensPhase_lt_outside hP (c / 2)) isClosed_closure
      (fun z => (star_mem_closure_iff hLs z).symm)
      (fun z hz => hLfr z (frontier_closure_subset hz)) hS.isClosed
      (star_mem_ofReal_image_iff _) hSF hJ (star_mem_ofReal_image_iff _) hJB hJS
  refine ⟨{
    left := L
    right := R
    open_left := hLo
    open_right := hRo
    bounded_left := hLb
    bounded_right := hRb
    symmetric_left := hLs
    symmetric_right := hRs
    first_disjoint := hRB.symm
    right_free := hRS
    left_free := ?_
    left_trace := ⟨xL, hxL, hLtrace, htail, hLclosed⟩
    left_sign := hLsign
    right_sign := ?_
    positive_exterior := ?_
    rowLeft_interval := ?_
    rowRight_interval := hJR
    column_avoid_first := ?_ }⟩
  · apply disjoint_left.mpr
    rintro z hz ⟨x, hx, rfl⟩
    have hh := (hLcltrace x hz).2
    linarith [hx.1]
  · intro z hz hzu
    rw [← C.reflectedLensPhase_eq hzu]
    exact hRfr z hz
  · intro x hx hxR
    by_contra hnF
    have hxB : (x : ℂ) ∉ closure L := by
      intro hh
      have hl := (hLcltrace x hh).2
      linarith
    apply hxR
    apply hRcover (x : ℂ) hxB
    rw [C.reflectedLensPhase_eq (by simp)]
    exact le_of_not_gt hnF
  · rintro _ ⟨x, hx, rfl⟩
    exact (hLtrace x).mpr ⟨hxL.trans_le hx.1, hx.2.trans_lt hnegcb⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ (hxl | hxr)
    · have hh := (hLcltrace x hxl).2
      linarith [C.order.2.2.2.1, hx.1]
    · apply disjoint_left.mp hRS hxr
      refine ⟨x, ?_, rfl⟩
      exact ⟨by linarith [C.order.2.2.2.1, hx.1], hx.2.trans C.order.2.2.2.2.2.1.le⟩

end Curve
end CatalanCore.Uniform.Decay.Machine.RH




