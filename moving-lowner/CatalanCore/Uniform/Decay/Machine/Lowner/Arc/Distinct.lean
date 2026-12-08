module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Three

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- Distinct cubic germs have disjoint maximal lifts at equal height. -/
theorem ThreeSeeds.maximalLift_ne {W : ℂ → ℂ} {c : ℂ}
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : ThreeSeeds W c) {j k : Fin 3} (hjk : j ≠ k)
    {t : ℝ} (htj : t ∈ reach (s.seed j)) (htk : t ∈ reach (s.seed k)) :
    maximalLift (s.seed j) t ≠ maximalLift (s.seed k) t := by
  intro heq
  obtain ⟨T, p, htT⟩ := htj
  obtain ⟨U, q, htU⟩ := htk
  have hpq : p.map t = q.map t := by
    rw [← maximalLift_eq hW hreg p htT, ← maximalLift_eq hW hreg q htU]
    exact heq
  have hEq : (Ioo 0 (min T U)).EqOn p.map q.map := by
    apply lifts_eqOn hW hreg isPreconnected_Ioo p.map q.map
      (p.continuous.mono (Ioo_subset_Ioo le_rfl (min_le_left _ _)))
      (q.continuous.mono (Ioo_subset_Ioo le_rfl (min_le_right _ _)))
    · intro v hv
      change W (p.map v).val = W (q.map v).val
      rw [p.level v ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩,
        q.level v ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩]
    · exact ⟨htT.1, lt_min htT.2 htU.2⟩
    · exact hpq
  let m := min (min (s.seed j).radius (s.seed k).radius) (min T U)
  have hm : 0 < m := lt_min (lt_min (s.seed j).radius_pos (s.seed k).radius_pos)
    (lt_min p.positive q.positive)
  let v := m / 2
  have hv0 : 0 < v := by dsimp [v]; positivity
  have hvm : v < m := by dsimp [v]; linarith
  have hvj : v < (s.seed j).radius :=
    hvm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hvk : v < (s.seed k).radius :=
    hvm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hvT : v < T := hvm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvU : v < U := hvm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  apply s.distinct j k hjk v ⟨hv0, lt_min hvj hvk⟩
  rw [← p.agrees v ⟨hv0, lt_min hvj hvT⟩,
    ← q.agrees v ⟨hv0, lt_min hvk hvU⟩]
  exact hEq ⟨hv0, lt_min hvT hvU⟩

#print axioms ThreeSeeds.maximalLift_ne

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
