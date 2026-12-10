module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ReflectedMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.CurveIntegrability
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory
open scoped ENNReal

theorem path_norm_ball_lt_top {γ : ℝ → ℂ}
    (hγ : LocallyLipschitzOn (Ici 0) γ) (R L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ t > (0 : ℝ), ‖γ t‖ ≤ R → t ≤ L) :
    ({γ := γ, J := Ioi 0, bank := 0} : ContourPath).measure
      {s : Site | ‖s.1‖ ≤ R} < ∞ := by
  let p : ContourPath := {γ := γ, J := Ioi 0, bank := 0}
  have hp : p.Tame := path_tame_Ioi p rfl (hγ.continuousOn.mono Ioi_subset_Ici_self)
  have hs : AEMeasurable p.site ((volume.restrict p.J).withDensity
      (fun t => ENNReal.ofReal ‖deriv γ t‖)) :=
    ContourPath.aemeasurable_site hp.2.1 (withDensity_absolutelyContinuous _ _)
  have hset : MeasurableSet {s : Site | ‖s.1‖ ≤ R} :=
    isClosed_le continuous_fst.norm continuous_const |>.measurableSet
  have hc : LocallyLipschitzOn (uIcc 0 L) γ :=
    hγ.mono (by rw [uIcc_of_le hL]; exact Icc_subset_Ici_self)
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hi := complex_ac_intervalIntegrable_deriv hK.absolutelyContinuousOnInterval
  have hi' : IntegrableOn (deriv γ) (Icc 0 L) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mp hi
  change p.measure _ < ∞
  rw [ContourPath.measure, if_pos hp, Measure.map_apply_of_aemeasurable hs hset,
    withDensity_apply', Measure.restrict_restrict' measurableSet_Ioi]
  apply lt_of_le_of_lt (lintegral_mono_set ?_)
    ((hasFiniteIntegral_iff_norm _).mp hi'.hasFiniteIntegral)
  intro t ht
  exact ⟨le_of_lt ht.2, hb t ht.2 ht.1⟩

theorem path_sigmaFinite {γ : ℝ → ℂ} (hγ : LocallyLipschitzOn (Ici 0) γ)
    (hb : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t > (0 : ℝ), ‖γ t‖ ≤ R → t ≤ L) :
    SigmaFinite ({γ := γ, J := Ioi 0, bank := 0} : ContourPath).measure := by
  let S : ℕ → Set Site := fun n => {s | ‖s.1‖ ≤ n}
  refine ⟨⟨⟨S, fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro n
    obtain ⟨L,hL,hbL⟩ := hb n
    exact path_norm_ball_lt_top hγ n L hL hbL
  · ext s
    simp only [mem_iUnion, mem_univ, iff_true, S, mem_setOf_eq]
    exact exists_nat_ge ‖s.1‖

end CatalanCore.Uniform.Decay.Machine.Lowner

