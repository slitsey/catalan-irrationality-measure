module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityClip

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

open MeasureTheory Set Filter

noncomputable def termEmitDensity (t : GuardedAffineTerm) (lo hi : ℚ)
    (coord : GuardedCoordinate) (x : ℝ) : ℝ :=
  match t.emit lo hi with
  | none => 0
  | some i => i.density coord x

theorem reciprocal_window_iff (l r : ℚ) (x : ℝ)
    (hl : 0 < l) (hr : 0 < r) (hx : 0 < x) :
    x ∈ Ioo ((r⁻¹ : ℚ) : ℝ) ((l⁻¹ : ℚ) : ℝ) ↔
      x⁻¹ ∈ Ioo (l : ℝ) (r : ℝ) := by
  have hlR : (0 : ℝ) < l := Rat.cast_pos.mpr hl
  have hrR : (0 : ℝ) < r := Rat.cast_pos.mpr hr
  simp only [mem_Ioo, Rat.cast_inv]
  rw [inv_lt_comm₀ hrR hx, lt_inv_comm₀ hx hlR]
  exact and_comm

/-- A single emitted interval represents its exact conjunction off its finite guard seams. -/
theorem termEmitDensity_reciprocal_ae (t : GuardedAffineTerm) (lo hi : ℚ) (hlo : 0 < lo) :
    ∀ᵐ x : ℝ, 0 < x → termEmitDensity t lo hi .reciprocal x =
      (by classical exact if x⁻¹ ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x⁻¹
        then formValue t.form x else 0) := by
  classical
  filter_upwards [guardedClip_mem_inv_ae lo hi t.guards] with x hm hx
  let i := guardedClip lo hi t.guards
  have hb := guardedClip_bounds lo hi t.guards
  by_cases hlive : i.live = true
  · have hwidth : i.lower.toRat < i.upper.toRat :=
      (RootFraction.toRat_lt _ _ hb.1 hb.2.1).mp hlive
    have hlow : 0 < i.lower.toRat := hlo.trans_le (hb.2.2 hlive).1
    have hupp : 0 < i.upper.toRat := hlow.trans hwidth
    have hemit : t.emit lo hi =
        some ⟨i.lower.toRat, i.upper.toRat, t.form.u, t.form.v⟩ := by
      change (if i.live then some (⟨i.lower.toRat, i.upper.toRat, t.form.u, t.form.v⟩ : GuardedAffineInterval) else none) = _
      simp only [if_pos hlive]
    have hw := reciprocal_window_iff i.lower.toRat i.upper.toRat x hlow hupp hx
    by_cases hc : x⁻¹ ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x⁻¹
    · have hmem : x ∈ Ioo ((i.upper.toRat⁻¹ : ℚ) : ℝ) ((i.lower.toRat⁻¹ : ℚ) : ℝ) :=
        hw.mpr (hm.mpr hc)
      have hmemR : x ∈ Ioo (i.upper.toRat : ℝ)⁻¹ (i.lower.toRat : ℝ)⁻¹ := by
        simpa only [Rat.cast_inv] using hmem
      simp only [termEmitDensity, hemit, GuardedAffineInterval.density, if_pos hwidth,
        GuardedCoordinate.physicalWindow, Rat.cast_inv]
      rw [Set.indicator_of_mem hmemR, if_pos hc]
      rfl
    · have hmem : x ∉ Ioo ((i.upper.toRat⁻¹ : ℚ) : ℝ) ((i.lower.toRat⁻¹ : ℚ) : ℝ) := by
        intro h
        exact hc (hm.mp (hw.mp h))
      have hmemR : x ∉ Ioo (i.upper.toRat : ℝ)⁻¹ (i.lower.toRat : ℝ)⁻¹ := by
        simpa only [Rat.cast_inv] using hmem
      simp only [termEmitDensity, hemit, GuardedAffineInterval.density, if_pos hwidth,
        GuardedCoordinate.physicalWindow, Rat.cast_inv]
      rw [Set.indicator_of_notMem hmemR, if_neg hc]
  · have hnotwidth : ¬ i.lower.toRat < i.upper.toRat := by
      intro h
      exact hlive ((RootFraction.toRat_lt _ _ hb.1 hb.2.1).mpr h)
    have hnotmem : x⁻¹ ∉ Ioo (i.lower.toRat : ℝ) (i.upper.toRat : ℝ) := by
      intro h
      exact hnotwidth (Rat.cast_lt.mp (h.1.trans h.2))
    have hc : ¬(x⁻¹ ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x⁻¹) :=
      fun h => hnotmem (hm.mpr h)
    have hemit : t.emit lo hi = none := by
      change (if i.live then some (⟨i.lower.toRat, i.upper.toRat, t.form.u, t.form.v⟩ : GuardedAffineInterval) else none) = _
      simp only [if_neg hlive]
    simp only [termEmitDensity, hemit, if_neg hc]

/-- Emission distributes over the finite guarded-term list. -/
theorem emittedDensity_eq_sum (ts : List GuardedAffineTerm) (lo hi : ℚ)
    (coord : GuardedCoordinate) (x : ℝ) :
    guardedAffineDensity coord (guardedAffineEmit lo hi ts) x =
      (ts.map fun t => termEmitDensity t lo hi coord x).sum := by
  unfold guardedAffineDensity guardedAffineEmit
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      cases he : t.emit lo hi with
      | none =>
          have ht : termEmitDensity t lo hi coord x = 0 := by simp [termEmitDensity, he]
          simpa only [List.filterMap_cons, he, List.map_cons, List.sum_cons, ht, zero_add] using ih
      | some i =>
          have ht : termEmitDensity t lo hi coord x = i.density coord x := by simp [termEmitDensity, he]
          simpa only [List.filterMap_cons, he, List.map_cons, List.sum_cons, ht] using
            congrArg (fun v => i.density coord x + v) ih

noncomputable def guardedTermValue (t : GuardedAffineTerm) (u x : ℝ) : ℝ := by
  classical
  exact if rootGuard t.guards u then formValue t.form x else 0

theorem emittedDensity_reciprocal_ae (ts : List GuardedAffineTerm) (lo hi : ℚ) (hlo : 0 < lo) :
    ∀ᵐ x : ℝ, 0 < x → guardedAffineDensity .reciprocal (guardedAffineEmit lo hi ts) x =
      (by classical exact if x⁻¹ ∈ Ioo (lo : ℝ) (hi : ℝ)
        then (ts.map fun t => guardedTermValue t x⁻¹ x).sum else 0) := by
  classical
  induction ts with
  | nil => exact Eventually.of_forall (by intro x hx; simp [guardedAffineEmit, guardedAffineDensity])
  | cons t ts ih =>
      filter_upwards [termEmitDensity_reciprocal_ae t lo hi hlo, ih] with x ht hts hx
      rw [emittedDensity_eq_sum]
      simp only [List.map_cons, List.sum_cons]
      rw [ht hx]
      have htail := hts hx
      rw [emittedDensity_eq_sum] at htail
      rw [htail]
      by_cases hw : x⁻¹ ∈ Ioo (lo : ℝ) (hi : ℝ) <;>
        by_cases hg : rootGuard t.guards x⁻¹ <;>
        simp [guardedTermValue, hw, hg]

#print axioms emittedDensity_reciprocal_ae

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
