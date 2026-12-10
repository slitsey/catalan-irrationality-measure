module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

abbrev Locus (W : ℂ → ℂ) := {z // z ∈ PositiveLocus W}

/-- A local inverse branch chosen at the cubic tip, away from its endpoint. -/
structure Seed (W : ℂ → ℂ) where
  radius : ℝ
  radius_pos : 0 < radius
  map : ℝ → Locus W
  continuous : ContinuousOn map (Ioo 0 radius)
  level : ∀ t ∈ Ioo 0 radius, W (map t).val = (t : ℂ) * Complex.I

/-- A continuation of one fixed seed to a larger or smaller positive interval. -/
structure Prefix {W : ℂ → ℂ} (s : Seed W) (T : ℝ) where
  positive : 0 < T
  map : ℝ → Locus W
  continuous : ContinuousOn map (Ioo 0 T)
  level : ∀ t ∈ Ioo 0 T, W (map t).val = (t : ℂ) * Complex.I
  agrees : ∀ t ∈ Ioo 0 (min s.radius T), map t = s.map t

variable {W : ℂ → ℂ}
variable (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
variable (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)

/-- Uniqueness makes all continuations of the same seed compatible. -/
theorem Prefix.eqOn (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {s : Seed W} {T U : ℝ} (p : Prefix s T) (q : Prefix s U) :
    (Ioo 0 (min T U)).EqOn p.map q.map := by
  let a : ℝ := min s.radius (min T U) / 2
  have hm : 0 < min s.radius (min T U) := lt_min s.radius_pos (lt_min p.positive q.positive)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have har : a < s.radius := by
    dsimp [a]
    linarith [min_le_left s.radius (min T U)]
  have haT : a < T := by
    dsimp [a]
    linarith [min_le_right s.radius (min T U), min_le_left T U]
  have haU : a < U := by
    dsimp [a]
    linarith [min_le_right s.radius (min T U), min_le_right T U]
  apply lifts_eqOn hW hreg isPreconnected_Ioo p.map q.map
    (p.continuous.mono (Ioo_subset_Ioo le_rfl (min_le_left _ _)))
    (q.continuous.mono (Ioo_subset_Ioo le_rfl (min_le_right _ _)))
  · intro t ht
    change W (p.map t).val = W (q.map t).val
    rw [p.level t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
      q.level t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩]
  · exact ⟨ha0, lt_min haT haU⟩
  · exact (p.agrees a ⟨ha0, lt_min har haT⟩).trans
      (q.agrees a ⟨ha0, lt_min har haU⟩).symm

/-- All parameters reached by a continuation of the seed. -/
def reach (s : Seed W) : Set ℝ := {t | ∃ T, ∃ p : Prefix s T, t ∈ Ioo 0 T}

noncomputable def prefixAt {s : Seed W} {t : ℝ} (ht : t ∈ reach s) :
    Σ T : ℝ, Prefix s T :=
  ⟨Classical.choose ht, Classical.choose (Classical.choose_spec ht)⟩

theorem mem_prefixAt {s : Seed W} {t : ℝ} (ht : t ∈ reach s) :
    t ∈ Ioo 0 (prefixAt ht).1 :=
  Classical.choose_spec (Classical.choose_spec ht)

/-- The union of all compatible local inverses. -/
noncomputable def maximalLift (s : Seed W) (t : ℝ) : Locus W := by
  classical
  exact if ht : t ∈ reach s then (prefixAt ht).2.map t else s.map t

/-- The union agrees with every continued prefix on its entire interval. -/
theorem maximalLift_eq (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {s : Seed W} {T : ℝ} (p : Prefix s T) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : maximalLift s t = p.map t := by
  have hr : t ∈ reach s := ⟨T, p, ht⟩
  rw [maximalLift, dif_pos hr]
  exact Prefix.eqOn hW hreg (prefixAt hr).2 p
    ⟨ht.1, lt_min (mem_prefixAt hr).2 ht.2⟩

theorem isOpen_reach (s : Seed W) : IsOpen (reach s) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨T, p, ht⟩
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun u hu => ⟨T, p, hu⟩

theorem maximalLift_continuous (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (s : Seed W) : ContinuousOn (maximalLift s) (reach s) := by
  rintro t ⟨T, p, ht⟩
  have he : maximalLift s =ᶠ[𝓝 t] p.map :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu => maximalLift_eq hW hreg p hu
  exact ((continuousAt_congr he).mpr (p.continuous.continuousAt (isOpen_Ioo.mem_nhds ht))).continuousWithinAt

theorem maximalLift_level (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {s : Seed W} {t : ℝ} (ht : t ∈ reach s) :
    W (maximalLift s t).val = (t : ℂ) * Complex.I := by
  obtain ⟨T, p, h⟩ := ht
  rw [maximalLift_eq hW hreg p h]
  exact p.level t h

/-- The reached parameters form an initial interval in the positive axis. -/
theorem reach_downward {s : Seed W} {t u : ℝ} (ht : t ∈ reach s)
    (hu : 0 < u) (hut : u ≤ t) : u ∈ reach s := by
  obtain ⟨T, p, h⟩ := ht
  exact ⟨T, p, hu, hut.trans_lt h.2⟩

/-- The seed itself is a prefix, so the maximal continuation is nonempty. -/
def initialPrefix (s : Seed W) : Prefix s s.radius where
  positive := s.radius_pos
  map := s.map
  continuous := s.continuous
  level := s.level
  agrees := fun _ _ => rfl

theorem seed_subset_reach (s : Seed W) : Ioo 0 s.radius ⊆ reach s :=
  fun _ ht => ⟨s.radius, initialPrefix s, ht⟩

#print axioms Prefix.eqOn
#print axioms maximalLift_continuous
#print axioms maximalLift_level

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


