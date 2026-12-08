module

public import CatalanCore.Uniform.Decay.Class.CurveSignRealIntervals
public import CatalanCore.Uniform.Decay.Class.CurveSignRealRoots

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Filter Polynomial Set
open scoped Topology

/-- Exact levels of a complementary bank. Strict monotonicity locates the sign
on either side of every crossing. -/
inductive RealTraceReading (u : ℝ → ℝ) (a b left right : EReal) : Prop
  | constant (value : ℝ) (trace : EqOn u (fun _ ↦ value) (realOpenInterval a b))
  | increasing (trace : StrictMonoOn u (realOpenInterval a b))
      (range : u '' realOpenInterval a b = {v : ℝ | left < (v : EReal) ∧ (v : EReal) < right})
  | decreasing (trace : StrictAntiOn u (realOpenInterval a b))
      (range : u '' realOpenInterval a b = {v : ℝ | right < (v : EReal) ∧ (v : EReal) < left})

/-- Filtering the finite polynomial candidate set excludes every actual zero. -/
theorem realTrace_nonzero_of_candidate_filter {p : ℝ[X]} (hp : p ≠ 0)
    {s : Set ℝ} {g : ℝ → ℝ} (candidate : ∀ x ∈ s, g x = 0 → p.eval x = 0)
    (rejected : ∀ x ∈ realRootsIn p s, g x ≠ 0) :
    ∀ x ∈ s, g x ≠ 0 :=
  fun x hx hz ↦ rejected x ((mem_realRootsIn hp).2 ⟨hx, candidate x hx hz⟩) hz

private theorem bank_reading_of_nonzero {u g : ℝ → ℝ} {a b left right : EReal}
    (hab : a < b)
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt u (g x) x)
    (hg : ContinuousOn g (realOpenInterval a b))
    (leftLimit : realTraceLimit u a b a left) (rightLimit : realTraceLimit u a b b right)
    (hnz : ∀ x ∈ realOpenInterval a b, g x ≠ 0)
    {c : ℝ} (hc : c ∈ realOpenInterval a b) :
    RealTraceReading u a b left right := by
  have hcont : ContinuousOn u (realOpenInterval a b) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hnz c hc) with hneg | hpos
  · have hanti := realTrace_strictAnti_of_deriv hd (realTrace_negative_of_nonzero hg hnz hc hneg)
    exact .decreasing hanti (realTrace_decreasing_level_range hab hcont hanti leftLimit rightLimit)
  · have hmono := realTrace_strictMono_of_deriv hd (realTrace_positive_of_nonzero hg hnz hc hpos)
    exact .increasing hmono (realTrace_increasing_level_range hab hcont hmono leftLimit rightLimit)

/-- The real-trace theorem for a polynomial candidate equation. It also applies
when the trace is a phase component and its derivative is the critical-point test. -/
theorem realTrace_of_isolated_candidates {u g : ℝ → ℝ} {a b left right : EReal}
    (hab : a < b) (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt u (g x) x)
    (hg : ContinuousOn g (realOpenInterval a b))
    (leftLimit : realTraceLimit u a b a left) (rightLimit : realTraceLimit u a b b right)
    {p : ℝ[X]} (hp : p ≠ 0)
    (candidate : ∀ x ∈ realOpenInterval a b, g x = 0 → p.eval x = 0)
    (rejected : ∀ x ∈ realRootsIn p (realOpenInterval a b), g x ≠ 0)
    {c : ℝ} (hc : c ∈ realOpenInterval a b) :
    RealTraceReading u a b left right :=
  bank_reading_of_nonzero hab hd hg leftLimit rightLimit
    (realTrace_nonzero_of_candidate_filter hp candidate rejected) hc

/-- An identity bank takes its named primitive level everywhere. -/
theorem realTrace_from_identity {u g : ℝ → ℝ} {a b left right : EReal}
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt u (g x) x)
    (identity : EqOn g 0 (realOpenInterval a b)) {c : ℝ} (hc : c ∈ realOpenInterval a b) :
    RealTraceReading u a b left right := by
  apply RealTraceReading.constant (u c) (realTrace_eq_on_identity ?_ hc)
  exact fun x hx ↦ by simpa [identity hx] using hd x hx

/-- Increasing traces cross a level exactly once precisely when the marked
limits straddle it. The strict signs are ordered by the crossing. -/
theorem realTrace_level_crossing_increasing {u : ℝ → ℝ} {a b left right : EReal} {level : ℝ}
    (trace : StrictMonoOn u (realOpenInterval a b))
    (range : u '' realOpenInterval a b = {v : ℝ | left < (v : EReal) ∧ (v : EReal) < right}) :
    ((∃! c, c ∈ realOpenInterval a b ∧ u c = level ∧
        ∀ x ∈ realOpenInterval a b, (u x < level ↔ x < c) ∧ (level < u x ↔ c < x)) ↔
      left < (level : EReal) ∧ (level : EReal) < right) ∧
    ((level : EReal) ≤ left → ∀ x ∈ realOpenInterval a b, level < u x) ∧
    (right ≤ (level : EReal) → ∀ x ∈ realOpenInterval a b, u x < level) := by
  have level_of_point : ∀ x ∈ realOpenInterval a b,
      left < (u x : EReal) ∧ (u x : EReal) < right := by
    intro x hx
    have h : u x ∈ u '' realOpenInterval a b := ⟨x, hx, rfl⟩
    rwa [range] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, ⟨hx, rfl, _⟩, _⟩
    exact level_of_point x hx
  · intro hl
    have h : level ∈ u '' realOpenInterval a b := by rwa [range]
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨c, ⟨hc, rfl, realTrace_crossing_signs trace hc⟩,
      fun y hy ↦ trace.injOn hy.1 hc hy.2.1⟩
  · intro h x hx
    exact EReal.coe_lt_coe_iff.1 (h.trans_lt (level_of_point x hx).1)
  · intro h x hx
    exact EReal.coe_lt_coe_iff.1 ((level_of_point x hx).2.trans_le h)

/-- Decreasing traces have the same exact crossing criterion with reversed signs. -/
theorem realTrace_level_crossing_decreasing {u : ℝ → ℝ} {a b left right : EReal} {level : ℝ}
    (trace : StrictAntiOn u (realOpenInterval a b))
    (range : u '' realOpenInterval a b = {v : ℝ | right < (v : EReal) ∧ (v : EReal) < left}) :
    ((∃! c, c ∈ realOpenInterval a b ∧ u c = level ∧
        ∀ x ∈ realOpenInterval a b, (level < u x ↔ x < c) ∧ (u x < level ↔ c < x)) ↔
      right < (level : EReal) ∧ (level : EReal) < left) ∧
    ((level : EReal) ≤ right → ∀ x ∈ realOpenInterval a b, level < u x) ∧
    (left ≤ (level : EReal) → ∀ x ∈ realOpenInterval a b, u x < level) := by
  have level_of_point : ∀ x ∈ realOpenInterval a b,
      right < (u x : EReal) ∧ (u x : EReal) < left := by
    intro x hx
    have h : u x ∈ u '' realOpenInterval a b := ⟨x, hx, rfl⟩
    rwa [range] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, ⟨hx, rfl, _⟩, _⟩
    exact level_of_point x hx
  · intro hl
    have h : level ∈ u '' realOpenInterval a b := by rwa [range]
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨c, ⟨hc, rfl, fun x hx ↦
        ⟨trace.lt_iff_gt hc hx, trace.lt_iff_gt hx hc⟩⟩,
      fun y hy ↦ trace.injOn hy.1 hc hy.2.1⟩
  · intro h x hx
    exact EReal.coe_lt_coe_iff.1 (h.trans_lt (level_of_point x hx).1)
  · intro h x hx
    exact EReal.coe_lt_coe_iff.1 ((level_of_point x hx).2.trans_le h)

end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_of_isolated_candidates
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_from_identity
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_level_crossing_increasing
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_level_crossing_decreasing
