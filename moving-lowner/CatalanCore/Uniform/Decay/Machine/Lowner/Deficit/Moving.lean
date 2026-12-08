module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Probe

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory
open scoped BigOperators
open CatalanCore.Uniform.Decay.Class

/-- A nonnegative integrand vanishing between two crossings has the same arm integral. -/
theorem moving_arm_integral (f : ℝ → ℝ) (J x h : ℝ)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (hn : ∀ t, 0 ≤ f t)
    (hz : ∀ t ∈ uIcc J x, f t = 0) :
    (∫ t in min x h..max x h, f t) = ∫ t in min J h..max J h, f t := by
  have hz' : (∫ t in J..x, f t) = 0 := by
    calc
      _ = ∫ t in J..x, (0 : ℝ) := intervalIntegral.integral_congr hz
      _ = 0 := by simp
  have he : (∫ t in x..h, f t) = ∫ t in J..h, f t := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (hi J x) (hi x h)
    simpa only [hz',zero_add] using hh
  have hab (a b : ℝ) : (∫ t in min a b..max a b, f t) = ‖∫ t in a..b, f t‖ := by
    rw [← intervalIntegral.norm_integral_min_max]
    exact (Real.norm_of_nonneg (intervalIntegral.integral_nonneg_of_forall min_le_max hn)).symm
  rw [hab,hab,he]

noncomputable def shiftedCapacity (D : ClassDRationalDesign) (G : ℝ → ℝ) (ρ δ x : ℝ) : ℝ :=
  ((capacity D).map fun p => (p.dens : ℝ) *
    ∫ t in p.lo.val (resolve D x)..p.hi.val (resolve D x),
      max (-δ-G t-ρ*probeIndicator D t) 0).sum

noncomputable def helperDeficit (D : ClassDRationalDesign) (G : ℝ → ℝ) (J : ℝ) : ℝ :=
  ∑ h : Fin (Fintype.card (Helper D)),
    let j := ((Fintype.equivFin (Helper D)).symm h).1
    ∫ t in min J (-((D.pole j).headRate : ℝ))..max J (-((D.pole j).headRate : ℝ)), max (-G t) 0

private theorem shifted_integrable (D : ClassDRationalDesign) (G : ℝ → ℝ) (hG : Continuous G)
    (ρ δ : ℝ) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (a b : ℝ) :
    IntervalIntegrable (fun t => max (-δ-G t-ρ*probeIndicator D t) 0) volume a b := by
  have hc : Continuous (fun t => max (-G t) 0) := hG.neg.max continuous_const
  apply (hc.intervalIntegrable a b).mono_fun'
    ((measurable_const.sub hG.measurable |>.sub (measurable_const.mul (probeIndicator_measurable D))).max measurable_const |>.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun t => by
    change ‖max (-δ-G t-ρ*probeIndicator D t) 0‖ ≤ max (-G t) 0
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    apply max_le_max _ le_rfl
    have hh := mul_nonneg hρ (probeIndicator_range D t).1
    linarith

private theorem shifted_common_zero (D : ClassDRationalDesign) (G : ℝ → ℝ) (ρ δ : ℝ)
    (hδ : 0 ≤ δ) (hb : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
      ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -ρ ≤ G t)
    (j : Fin D.blocks.common.n) (t : ℝ)
    (ht : t ∈ Icc ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ)) :
    max (-δ-G t-ρ*probeIndicator D t) 0 = 0 := by
  have hind : probeIndicator D t = 1 := by
    unfold probeIndicator
    rw [if_pos]
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,ht⟩
  rw [hind,mul_one,max_eq_right]
  linarith [hb j t ht]

/-- The common blocks contribute zero once their field is at least -rho. -/
theorem shiftedCapacity_eq_helpers (D : ClassDRationalDesign) (G : ℝ → ℝ) (ρ δ x : ℝ)
    (hδ : 0 ≤ δ) (hb : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
      ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -ρ ≤ G t) :
    shiftedCapacity D G ρ δ x =
      ∑ h : Fin (Fintype.card (Helper D)),
        let j := ((Fintype.equivFin (Helper D)).symm h).1
        ∫ t in min x (-((D.pole j).headRate : ℝ))..max x (-((D.pole j).headRate : ℝ)),
          max (-δ-G t-ρ*probeIndicator D t) 0 := by
  have hz (j : Fin D.blocks.common.n) :
      (∫ t in ((D.blocks.common.block j).u : ℝ)..((D.blocks.common.block j).v : ℝ),
        max (-δ-G t-ρ*probeIndicator D t) 0) = 0 := by
    calc
      _ = ∫ t in ((D.blocks.common.block j).u : ℝ)..((D.blocks.common.block j).v : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (Rat.cast_le.mpr (D.blocks.common.block j).huv.le)]
        exact shifted_common_zero D G ρ δ hδ hb j
      _ = 0 := by simp
  simp only [shiftedCapacity,capacity,frozenBlocks,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  simp [Endpoint.val,resolve_lo,resolve_hi,hz]

/-- Lowering the level and moving through a region above that lowered level can
only decrease the capacity deficit. -/
theorem shiftedCapacity_le_unshifted (D : ClassDRationalDesign) (G : ℝ → ℝ) (hG : Continuous G)
    (ρ δ J x : ℝ) (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hb : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
      ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -ρ ≤ G t)
    (hx : ∀ t ∈ uIcc J x, -δ < G t) :
    shiftedCapacity D G ρ δ x ≤ shiftedCapacity D G ρ 0 J := by
  rw [shiftedCapacity_eq_helpers D G ρ δ x hδ.le hb,
    shiftedCapacity_eq_helpers D G ρ 0 J le_rfl hb]
  apply Finset.sum_le_sum
  intro h hh
  dsimp only
  rw [moving_arm_integral _ J x _ (shifted_integrable D G hG ρ δ hρ hδ.le)
    (fun _ => le_max_right _ _) (fun t ht => by
      apply max_eq_right
      have hp := mul_nonneg hρ (probeIndicator_range D t).1
      linarith [hx t ht])]
  apply intervalIntegral.integral_mono min_le_max
    (shifted_integrable D G hG ρ δ hρ hδ.le _ _)
    (shifted_integrable D G hG ρ 0 hρ le_rfl _ _)
  intro t
  apply max_le_max _ le_rfl
  linarith

/-- The unshifted full deficit is bounded by the helper-only deficit. -/
theorem unshiftedCapacity_le_helper (D : ClassDRationalDesign) (G : ℝ → ℝ) (hG : Continuous G)
    (ρ J : ℝ) (hρ : 0 ≤ ρ)
    (hb : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
      ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -ρ ≤ G t) :
    shiftedCapacity D G ρ 0 J ≤ helperDeficit D G J := by
  rw [shiftedCapacity_eq_helpers D G ρ 0 J le_rfl hb]
  unfold helperDeficit
  apply Finset.sum_le_sum
  intro h hh
  dsimp only
  apply intervalIntegral.integral_mono min_le_max
    (shifted_integrable D G hG ρ 0 hρ le_rfl _ _)
    ((hG.neg.max continuous_const).intervalIntegrable _ _)
  intro t
  apply max_le_max _ le_rfl
  have hp := mul_nonneg hρ (probeIndicator_range D t).1
  change -0-G t-ρ*probeIndicator D t ≤ -G t
  linarith

#print axioms moving_arm_integral
#print axioms shiftedCapacity_le_unshifted
#print axioms unshiftedCapacity_le_helper
end CatalanCore.Uniform.Decay.Machine.Lowner


