module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedTerms

@[expose] public section

/-! Cell regularity and a global bound for the physical density of affine guard terms. -/

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Set

private theorem side_constant {a l r x y : ℝ} (ha : a ∉ Ioo l r)
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    (a < x ↔ a < y) ∧ (x < a ↔ y < a) := by
  have hs : a ≤ l ∨ r ≤ a := by
    by_cases hl : a ≤ l
    · exact Or.inl hl
    · exact Or.inr (le_of_not_gt fun hr => ha ⟨lt_of_not_ge hl, hr⟩)
  rcases hs with hl | hr
  · exact ⟨iff_of_true (hl.trans_lt hx.1) (hl.trans_lt hy.1),
      iff_of_false (not_lt_of_gt (hl.trans_lt hx.1)) (not_lt_of_gt (hl.trans_lt hy.1))⟩
  · exact ⟨iff_of_false (not_lt_of_gt (hx.2.trans_le hr)) (not_lt_of_gt (hy.2.trans_le hr)),
      iff_of_true (hx.2.trans_le hr) (hy.2.trans_le hr)⟩

private theorem interval_affine (coord : GuardedCoordinate) (t : GuardedAffineInterval)
    (l r : ℝ) (hlr : l < r)
    (ha : ((coord.physicalWindow t.lower t.upper).1 : ℝ) ∉ Ioo l r)
    (hb : ((coord.physicalWindow t.lower t.upper).2 : ℝ) ∉ Ioo l r) :
    ∃ A B : ℚ, ∀ x ∈ Ioo l r, t.density coord x = (A : ℝ) + (B : ℝ) * x := by
  let window := coord.physicalWindow t.lower t.upper
  let y : ℝ := (l + r) / 2
  have hy : y ∈ Ioo l r := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hSame (x : ℝ) (hx : x ∈ Ioo l r) :
      x ∈ Ioo (window.1 : ℝ) (window.2 : ℝ) ↔ y ∈ Ioo (window.1 : ℝ) (window.2 : ℝ) := by
    exact and_congr (side_constant ha hx hy).1 (side_constant hb hx hy).2
  classical
  by_cases hlive : t.lower < t.upper
  · by_cases h : y ∈ Ioo (window.1 : ℝ) (window.2 : ℝ)
    · refine ⟨t.intercept, t.slope, fun x hx => ?_⟩
      rw [GuardedAffineInterval.density, ite_eq_left hlive, indicator_of_mem ((hSame x hx).mpr h)]
    · refine ⟨0, 0, fun x hx => ?_⟩
      have hx' : x ∉ Ioo (window.1 : ℝ) (window.2 : ℝ) := fun hx' => h ((hSame x hx).mp hx')
      rw [GuardedAffineInterval.density, ite_eq_left hlive, indicator_of_notMem hx']
      simp only [Rat.cast_zero, zero_mul, add_zero]
  · exact ⟨0, 0, by simp [GuardedAffineInterval.density, hlive]⟩

private theorem density_affine (coord : GuardedCoordinate) (ts : List GuardedAffineInterval)
    (l r : ℝ) (hlr : l < r)
    (h : ∀ t ∈ ts, ((coord.physicalWindow t.lower t.upper).1 : ℝ) ∉ Ioo l r ∧
      ((coord.physicalWindow t.lower t.upper).2 : ℝ) ∉ Ioo l r) :
    ∃ A B : ℚ, ∀ x ∈ Ioo l r, guardedAffineDensity coord ts x = (A : ℝ) + (B : ℝ) * x := by
  induction ts with
  | nil => exact ⟨0, 0, by simp [guardedAffineDensity]⟩
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    obtain ⟨A, B, hOne⟩ := interval_affine coord t l r hlr ht.1 ht.2
    obtain ⟨C, D, hRest⟩ := ih (fun s hs => h s (List.mem_cons_of_mem t hs))
    refine ⟨A + C, B + D, fun x hx => ?_⟩
    change t.density coord x + guardedAffineDensity coord ts x = _
    rw [hOne x hx, hRest x hx]
    push_cast
    ring

/-- The physical images of the interval endpoints give rational breakpoints for the density. -/
noncomputable def guardedAffineDensity_cellData (coord : GuardedCoordinate)
    (ts : List GuardedAffineInterval) : CellData (guardedAffineDensity coord ts) := by
  let walls : List ℚ := ts.flatMap fun t =>
    let window := coord.physicalWindow t.lower t.upper
    [window.1, window.2]
  let brk : Set ℝ := (fun q : ℚ => (q : ℝ)) '' (walls.toFinset : Set ℚ)
  refine ⟨brk, ?_, ?_, ?_⟩
  · rintro b ⟨q, _, rfl⟩
    exact ⟨q, rfl⟩
  · intro l r _
    exact (walls.toFinset.finite_toSet.image _).subset Set.inter_subset_left
  · intro l r _ hlr h
    apply density_affine coord ts l r hlr
    intro t ht
    let w := coord.physicalWindow t.lower t.upper
    have wall (q : ℚ) (hq : q ∈ [w.1, w.2]) : (q : ℝ) ∈ brk := by
      refine ⟨q, List.mem_toFinset.mpr ?_, rfl⟩
      exact List.mem_flatMap.mpr ⟨t, ht, hq⟩
    exact ⟨h _ (wall w.1 (by simp)), h _ (wall w.2 (by simp))⟩

private def intervalBound (coord : GuardedCoordinate) (t : GuardedAffineInterval) : ℚ :=
  let w := coord.physicalWindow t.lower t.upper
  |t.intercept| + |t.slope| * max |w.1| |w.2|

/-- The sum of the coefficient bounds on the physical support of every guarded term. -/
def guardedAffineDensityBound (coord : GuardedCoordinate) (ts : List GuardedAffineInterval) : ℚ :=
  (ts.map (intervalBound coord)).sum

private theorem intervalBound_nonneg (coord : GuardedCoordinate) (t : GuardedAffineInterval) :
    0 ≤ intervalBound coord t := by
  unfold intervalBound
  exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _)))

theorem guardedAffineDensityBound_nonneg (coord : GuardedCoordinate)
    (ts : List GuardedAffineInterval) : 0 ≤ guardedAffineDensityBound coord ts := by
  unfold guardedAffineDensityBound
  exact List.sum_nonneg (by
    rintro _ hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    exact intervalBound_nonneg coord t)

private theorem interval_le_bound (coord : GuardedCoordinate) (t : GuardedAffineInterval) (x : ℝ) :
    |t.density coord x| ≤ (intervalBound coord t : ℝ) := by
  classical
  let w := coord.physicalWindow t.lower t.upper
  by_cases hlive : t.lower < t.upper
  · by_cases hx : x ∈ Ioo (w.1 : ℝ) (w.2 : ℝ)
    · let m := max |(w.1 : ℝ)| |(w.2 : ℝ)|
      have hL : -m ≤ (w.1 : ℝ) := (abs_le.mp (le_max_left _ _)).1
      have hR : (w.2 : ℝ) ≤ m := (abs_le.mp (le_max_right _ _)).2
      have hM : |x| ≤ m := abs_le.mpr ⟨hL.trans hx.1.le, hx.2.le.trans hR⟩
      rw [GuardedAffineInterval.density, ite_eq_left hlive, indicator_of_mem hx]
      simp only [intervalBound, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_max]
      have hSlope : |(t.slope : ℝ) * x| ≤ |(t.slope : ℝ)| * m := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hM (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add_right hSlope _)
    · rw [GuardedAffineInterval.density, ite_eq_left hlive, indicator_of_notMem hx, abs_zero]
      exact Rat.cast_nonneg.mpr (intervalBound_nonneg coord t)
  · simp only [GuardedAffineInterval.density, ite_eq_right hlive, abs_zero]
    exact Rat.cast_nonneg.mpr (intervalBound_nonneg coord t)

/-- A uniform pointwise bound for any finite guarded affine density, in either coordinate. -/
theorem guardedAffineDensity_le_bound (coord : GuardedCoordinate)
    (ts : List GuardedAffineInterval) (x : ℝ) :
    |guardedAffineDensity coord ts x| ≤ (guardedAffineDensityBound coord ts : ℝ) := by
  induction ts with
  | nil => simp [guardedAffineDensity, guardedAffineDensityBound]
  | cons t ts ih =>
    change |t.density coord x + guardedAffineDensity coord ts x| ≤
      ((intervalBound coord t + guardedAffineDensityBound coord ts : ℚ) : ℝ)
    rw [Rat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (interval_le_bound coord t x) ih)

end CatalanCore.Uniform.Content.Generic.UR
