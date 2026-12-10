module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityClip

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

private theorem mem_integerRange (a b k : ℤ) :
    k ∈ (List.range (b - a).toNat).map (fun j : ℕ => a + (j : ℤ)) ↔
      a ≤ k ∧ k < b := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn' := List.mem_range.mp hn
    omega
  · rintro ⟨ha, hb⟩
    exact ⟨(k - a).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem exists_floor_between {a b : ℚ} (hab : a < b) (k : ℤ) :
    (∃ y : ℚ, a < y ∧ y < b ∧ ⌊y⌋ = k) ↔ ⌊a⌋ ≤ k ∧ k < ⌈b⌉ := by
  constructor
  · rintro ⟨y, hay, hyb, h⟩
    refine ⟨h ▸ Int.floor_mono hay.le, Int.lt_ceil.mpr ?_⟩
    exact ((Int.floor_eq_iff.mp h).1).trans_lt hyb
  · rintro ⟨ha, hb⟩
    have hA : a < (k : ℚ) + 1 := by
      exact (Int.floor_lt.mp (show ⌊a⌋ < k + 1 by omega)).trans_eq (by push_cast; rfl)
    have hB : (k : ℚ) < b := Int.lt_ceil.mp hb
    have hband : max a (k : ℚ) < min b ((k : ℚ) + 1) := by
      exact max_lt (lt_min hab hA) (lt_min hB (by linarith))
    obtain ⟨y, h1, h2⟩ := exists_between hband
    exact ⟨y, (le_max_left _ _).trans_lt h1, h2.trans_le (min_le_left _ _),
      Int.floor_eq_iff.mpr
        ⟨((le_max_right _ _).trans_lt h1).le, h2.trans_le (min_le_right _ _)⟩⟩

private theorem reciprocal_affine_between (s c lo hi : ℚ)
    (hl : 0 < lo) (hb : lo < hi) (hc : c ≠ 0) (y : ℚ) :
    min (s + c / lo) (s + c / hi) < y ∧
        y < max (s + c / lo) (s + c / hi) ↔
      ∃ x : ℚ, lo < x ∧ x < hi ∧ y = s + c / x := by
  have hh : 0 < hi := hl.trans hb
  have hinv : hi⁻¹ < lo⁻¹ := (inv_lt_inv₀ hh hl).mpr hb
  let lift (t : ℚ) := s + c * t
  have hAffine : ∀ t : ℚ,
      min (lift lo⁻¹) (lift hi⁻¹) < lift t ∧ lift t < max (lift lo⁻¹) (lift hi⁻¹) ↔
        hi⁻¹ < t ∧ t < lo⁻¹ := by
    intro t
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have hz : lift lo⁻¹ < lift hi⁻¹ := by
        exact add_lt_add_right (mul_lt_mul_of_neg_left hinv hneg) s
      simp only [min_eq_left hz.le, max_eq_right hz.le]
      dsimp [lift]
      rw [add_lt_add_iff_left, add_lt_add_iff_left,
        mul_lt_mul_left_of_neg hneg, mul_lt_mul_left_of_neg hneg, and_comm]
    · have hz : lift hi⁻¹ < lift lo⁻¹ := by
        exact add_lt_add_right (mul_lt_mul_of_pos_left hinv hpos) s
      simp only [min_eq_right hz.le, max_eq_left hz.le]
      dsimp [lift]
      rw [add_lt_add_iff_left, add_lt_add_iff_left,
        mul_lt_mul_iff_of_pos_left hpos, mul_lt_mul_iff_of_pos_left hpos]
  constructor
  · intro hy
    let t := (y - s) / c
    have ht : lift t = y := by
      change s + c * ((y - s) / c) = y
      rw [mul_comm c, div_mul_cancel₀ _ hc]
      ring
    have hti : hi⁻¹ < t ∧ t < lo⁻¹ := (hAffine t).mp (by
      rw [ht]
      simpa [lift, div_eq_mul_inv] using hy)
    have hp : 0 < t := (inv_pos.mpr hh).trans hti.1
    refine ⟨t⁻¹, ?_, ?_, ?_⟩
    · simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hl) hp).mpr hti.2
    · simpa only [inv_inv] using (inv_lt_inv₀ hp (inv_pos.mpr hh)).mpr hti.1
    · simpa [lift, div_eq_mul_inv] using ht.symm
  · rintro ⟨x, hxl, hxh, rfl⟩
    have hx := hl.trans hxl
    simpa [lift, div_eq_mul_inv] using
      (hAffine x⁻¹).mpr ⟨(inv_lt_inv₀ hh hx).mpr hxh, (inv_lt_inv₀ hx hl).mpr hxl⟩

/-- The public floor range is exactly the range of the source on its open band. -/
theorem LownerCutSource.mem_liveFloors (s : LownerCutSource) {lo hi : ℚ}
    (hl : 0 < lo) (hb : lo < hi) (k : ℤ) :
    k ∈ s.liveFloors lo hi ↔
      ∃ x : ℚ, lo < x ∧ x < hi ∧ ⌊s.slope + s.intercept / x⌋ = k := by
  by_cases hc : s.intercept = 0
  · simp only [LownerCutSource.liveFloors, hc, ite_true, List.mem_singleton,
      zero_div, add_zero]
    constructor
    · intro h
      obtain ⟨x, hlx, hxh⟩ := exists_between hb
      exact ⟨x, hlx, hxh, h.symm⟩
    · rintro ⟨_, _, _, h⟩
      exact h.symm
  · let a := s.slope + s.intercept / lo
    let b := s.slope + s.intercept / hi
    have hab : min a b < max a b := by
      have hMid : lo < (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by constructor <;> linarith
      have hr := (reciprocal_affine_between s.slope s.intercept lo hi hl hb hc
        (s.slope + s.intercept / ((lo + hi) / 2))).mpr
        ⟨(lo + hi) / 2, hMid.1, hMid.2, rfl⟩
      exact hr.1.trans hr.2
    simp only [LownerCutSource.liveFloors, hc, ite_false]
    change _ ↔ _
    rw [mem_integerRange, ← exists_floor_between hab k]
    constructor
    · rintro ⟨y, ha, hB, hfloor⟩
      obtain ⟨x, hx, hx', rfl⟩ :=
        (reciprocal_affine_between s.slope s.intercept lo hi hl hb hc y).mp ⟨ha, hB⟩
      exact ⟨x, hx, hx', hfloor⟩
    · rintro ⟨x, hx, hx', hfloor⟩
      have hz := (reciprocal_affine_between s.slope s.intercept lo hi hl hb hc
        (s.slope + s.intercept / x)).mpr ⟨x, hx, hx', rfl⟩
      exact ⟨_, hz.1, hz.2, hfloor⟩


private theorem exists_inside_floor {a b : ℚ} (hab : a < b) {k : ℤ}
    (hA : ⌊a⌋ ≤ k) (hB : k < ⌈b⌉) :
    ∃ y : ℚ, a < y ∧ y < b ∧ (k : ℚ) < y ∧ y < (k : ℚ) + 1 := by
  have ha : a < (k : ℚ) + 1 := by
    exact (Int.floor_lt.mp (show ⌊a⌋ < k + 1 by omega)).trans_eq (by push_cast; rfl)
  have hb : (k : ℚ) < b := Int.lt_ceil.mp hB
  have hBand : max a (k : ℚ) < min b ((k : ℚ) + 1) :=
    max_lt (lt_min hab ha) (lt_min hb (by linarith))
  obtain ⟨q, hq, hq'⟩ := exists_between hBand
  exact ⟨q, (le_max_left _ _).trans_lt hq, hq'.trans_le (min_le_left _ _),
    (le_max_right _ _).trans_lt hq, hq'.trans_le (min_le_right _ _)⟩

private theorem cut_eval_phase (s : LownerCutSource) (k : ℤ) (x : ℚ) (hx : x ≠ 0) :
    (s.cut k).eval x = (s.slope + s.intercept / x - (k : ℚ)) * x := by
  simp only [LownerCutSource.cut, Form.eval, add_sub_assoc, add_mul]
  field_simp
  <;> ring

private theorem atom_interior_of_evalQ_pos (g : RootAtom) (x : ℚ) (h : 0 < g.evalQ x) :
    g.toScaledInt.interior (x : ℝ) := by
  apply (GuardedDensity.scaledAtom_interior g (x : ℝ)).mpr
  left
  unfold RootAtom.evalQ at h
  exact_mod_cast h

private theorem floor_interval_witness (s : LownerCutSource) {lo hi : ℚ}
    (hl : 0 < lo) (hBand : lo < hi) {k : ℤ} (hk : k ∈ s.liveFloors lo hi) :
    ∃ x : ℚ, lo < x ∧ x < hi ∧
      (k : ℚ) ≤ s.slope + s.intercept / x ∧
      s.slope + s.intercept / x < (k : ℚ) + 1 ∧
      ((k : ℚ) < s.slope + s.intercept / x ∨ s.intercept = 0) := by
  obtain ⟨x, hx, hx', hk'⟩ := (s.mem_liveFloors hl hBand k).mp hk
  by_cases hc : s.intercept = 0
  · have hf := Int.floor_eq_iff.mp hk'
    exact ⟨x, hx, hx', hf.1, hf.2, Or.inr hc⟩
  · let a := s.slope + s.intercept / lo
    let b := s.slope + s.intercept / hi
    have hBetween := (reciprocal_affine_between s.slope s.intercept lo hi hl hBand hc
      (s.slope + s.intercept / x)).mpr ⟨x, hx, hx', rfl⟩
    have hab : min a b < max a b := hBetween.1.trans hBetween.2
    have hRange : ⌊min a b⌋ ≤ k ∧ k < ⌈max a b⌉ := by
      simp only [LownerCutSource.liveFloors, hc, ite_false, mem_integerRange] at hk
      exact hk
    obtain ⟨y, hy, hy', hyK, hyK'⟩ := exists_inside_floor hab hRange.1 hRange.2
    obtain ⟨z, hz, hz', hvalue⟩ :=
      (reciprocal_affine_between s.slope s.intercept lo hi hl hBand hc y).mp ⟨hy, hy'⟩
    rw [hvalue] at hyK hyK'
    exact ⟨z, hz, hz', hyK.le, hyK', Or.inl hyK⟩

/-- Each enumerated floor has a point in its open clipped band. The identically
    zero lower test retains its weak tie, as in the scalar clipping primitive. -/
theorem LownerCutSource.liveFloors_interior (s : LownerCutSource) {lo hi : ℚ}
    (hl : 0 < lo) (hBand : lo < hi) {k : ℤ} (hk : k ∈ s.liveFloors lo hi) :
    ∃ x : ℚ, lo < x ∧ x < hi ∧ ∀ g ∈ s.floorGuards k, g.toScaledInt.interior (x : ℝ) := by
  obtain ⟨x, hx, hx', hLower, hUpper, hStrict⟩ := floor_interval_witness s hl hBand hk
  have hp := hl.trans hx
  let cut := s.cut k
  have hv : cut.eval x = (s.slope + s.intercept / x - (k : ℚ)) * x :=
    cut_eval_phase s k x hp.ne'
  have h0 : 0 ≤ cut.eval x := by
    rw [hv]
    exact mul_nonneg (sub_nonneg.mpr hLower) hp.le
  have ht : cut.eval x < x := by
    rw [hv]
    exact (mul_lt_mul_of_pos_right (show s.slope + s.intercept / x - (k : ℚ) < 1 by linarith) hp).trans_eq (one_mul x)
  refine ⟨x, hx, hx', ?_⟩
  intro g hg
  simp only [LownerCutSource.floorGuards, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · by_cases hh : 0 < cut.eval x
    · apply atom_interior_of_evalQ_pos
      simpa [cut, RootAtom.evalQ, lownerLessForm, lownerBottomForm, Form.eval, add_comm] using hh
    · have hc : s.intercept = 0 := by
        rcases hStrict with hs | hc
        · exact False.elim (hh (hv.symm ▸ mul_pos (sub_pos.mpr hs) hp))
        · exact hc
      have he : cut.eval x = 0 := le_antisymm (le_of_not_gt hh) h0
      have hs : s.slope - (k : ℚ) = 0 := by
        change s.intercept + (s.slope - (k : ℚ)) * x = 0 at he
        rw [hc, zero_add, mul_eq_zero] at he
        exact he.resolve_right hp.ne'
      apply (GuardedDensity.scaledAtom_interior _ (x : ℝ)).mpr
      right
      simp [GuardedDensity.atomInterior, LownerCutSource.cut, lownerLessForm,
        lownerBottomForm, hc, hs]
  · apply atom_interior_of_evalQ_pos
    change 0 < (1 - cut.v) * x + (0 - cut.u)
    unfold Form.eval at ht
    nlinarith only [ht]

#print axioms LownerCutSource.mem_liveFloors
#print axioms LownerCutSource.liveFloors_interior

end CatalanCore.Uniform.Content.Generic.UR
