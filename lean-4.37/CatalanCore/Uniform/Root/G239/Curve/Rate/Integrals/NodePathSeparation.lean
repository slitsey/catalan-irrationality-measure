module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodePath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Complex

theorem compact_path_pole_separation {γ : ℝ → ℂ}
    (hc : ContinuousOn γ (Icc 0 1))
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, γ s ≠ 0 ∧ γ s ≠ 1) :
    ∃ η : ℝ,0<η ∧ ∀ s ∈ Icc (0 : ℝ) 1,η<‖γ s‖ ∧ η<‖γ s-1‖ := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
    (by norm_num : (Icc (0 : ℝ) 1).Nonempty) hc.norm
  obtain ⟨u,hu,hmin1⟩ := isCompact_Icc.exists_isMinOn
    (by norm_num : (Icc (0 : ℝ) 1).Nonempty) (hc.sub continuousOn_const).norm
  have hp : 0 < min ‖γ t‖ ‖γ u-1‖ :=
    lt_min (norm_pos_iff.mpr (hn t ht).1) (norm_pos_iff.mpr (sub_ne_zero.mpr (hn u hu).2))
  refine ⟨min ‖γ t‖ ‖γ u-1‖/2,half_pos hp,?_⟩
  intro s hs
  constructor
  · exact lt_of_lt_of_le (half_lt_self hp) ((min_le_left _ _).trans (hmin hs))
  · exact lt_of_lt_of_le (half_lt_self hp) ((min_le_right _ _).trans (hmin1 hs))

theorem nodePath_pole_separation (a b : ℝ) {w : ℂ} (hw : 0<w.im)
    (ha0 : a≠0) (ha1 : a≠1) (hb0 : b≠0) (hb1 : b≠1) :
    ∃ η : ℝ,0<η ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      η<‖nodePath a b w s‖ ∧ η<‖nodePath a b w s-1‖ :=
  compact_path_pole_separation (continuous_nodePath a b w).continuousOn
    (fun _ hs => nodePath_nonzero_poles a b hw ha0 ha1 hb0 hb1 hs)

#print axioms nodePath_pole_separation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
