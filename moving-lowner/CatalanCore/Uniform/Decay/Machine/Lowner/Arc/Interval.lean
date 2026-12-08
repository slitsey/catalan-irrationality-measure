module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Prefix
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

variable {W : ℂ → ℂ}

theorem reach_nonempty (s : Seed W) : (reach s).Nonempty := by
  refine ⟨s.radius / 2, seed_subset_reach s ?_⟩
  constructor <;> linarith [s.radius_pos]

/-- A bounded maximal parameter interval is exactly the interval below its supremum. -/
theorem reach_eq_Ioo (s : Seed W) (hb : BddAbove (reach s)) :
    reach s = Ioo 0 (sSup (reach s)) := by
  ext t
  constructor
  · rintro ht
    obtain ⟨T, p, htp⟩ := ht
    refine ⟨htp.1, ?_⟩
    apply lt_csSup_of_lt hb (a := (t + T) / 2)
    · exact ⟨T, p, by constructor <;> linarith [htp.1, htp.2]⟩
    · linarith [htp.2]
  · intro ht
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup (reach_nonempty s) ht.2
    exact reach_downward hu ht.1 htu.le

theorem reach_sup_pos (s : Seed W) (hb : BddAbove (reach s)) :
    0 < sSup (reach s) := by
  obtain ⟨t, ht⟩ := reach_nonempty s
  exact ((Set.ext_iff.mp (reach_eq_Ioo s hb) t).mp ht).1.trans
    ((Set.ext_iff.mp (reach_eq_Ioo s hb) t).mp ht).2

/-- If no finite upper bound exists, every positive parameter is reached. -/
theorem reach_eq_Ioi (s : Seed W) (hb : ¬ BddAbove (reach s)) :
    reach s = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨T, p, htp⟩
    exact htp.1
  · intro ht
    have hu : ∃ u ∈ reach s, t < u := by
      by_contra h
      apply hb
      exact ⟨t, fun u hu => le_of_not_gt (fun htu => h ⟨u, hu, htu⟩)⟩
    obtain ⟨u, hu, htu⟩ := hu
    exact reach_downward hu ht htu.le

#print axioms reach_eq_Ioo
#print axioms reach_eq_Ioi

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
