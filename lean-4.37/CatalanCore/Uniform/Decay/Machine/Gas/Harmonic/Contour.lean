module

public import CatalanCore.Uniform.Decay.Machine.Contour
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.Separable
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.HarmonicAux

open MeasureTheory Filter Topology Set

theorem deriv_fiber_ae (γ : ℝ → ℂ) (a : ℂ) : ∀ᵐ t ∂volume, γ t = a → deriv γ t = 0 := by
  let S : Set ℝ := {t | γ t = a}
  have hc : {t ∈ S | 𝓝[S \ {t}] t = ⊥}.Countable := countable_ofPred_isolated_within
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hc.measure_zero volume)] with t ht hta
  have hne : (𝓝[S \ {t}] t).NeBot := ⟨fun hb => ht ⟨hta, hb⟩⟩
  have hacc : AccPt t (𝓟 S) := accPt_principal_iff_nhdsWithin.mpr hne
  exact deriv_zero_of_frequently_const (accPt_iff_frequently_nhdsNE.mp hacc)

theorem path_fiber_null (p : ContourPath) (a : ℂ) : p.measure {s | s.1 = a} = 0 := by
  classical
  have hs : MeasurableSet {s : ℂ × ℕ × ℕ | s.1 = a} := measurableSet_singleton a |>.preimage measurable_fst
  unfold ContourPath.measure
  split_ifs with hp
  · have hm := ContourPath.aemeasurable_site hp.2.1
      (withDensity_absolutelyContinuous (volume.restrict p.J) fun t => ENNReal.ofReal ‖deriv p.γ t‖)
    rw [Measure.map_apply_of_aemeasurable hm hs, withDensity_apply' _ _]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hz : ∀ᵐ t ∂volume.restrict p.J, p.γ t = a → deriv p.γ t = 0 := ae_restrict_of_ae (deriv_fiber_ae p.γ a)
    have hm0 : AEMeasurable p.site (volume.restrict p.J) := hp.2.1.prodMk aemeasurable_const
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem₀ (hm0.nullMeasurableSet_preimage hs)] with t ht hta
    have he : p.γ t = a := hta
    simp [ht he]
  · simp

theorem contour_fiber_null (Γ : Contour) (a : ℂ) : Γ.measure {s | s.1 = a} = 0 := by
  induction Γ with
  | nil => simp [Contour.measure]
  | cons p Γ ih =>
    have he : Contour.measure (p :: Γ) = p.measure + Contour.measure Γ := by simp [Contour.measure]
    rw [he, Measure.add_apply, path_fiber_null, ih, add_zero]

theorem contour_finite_null (Γ : Contour) (F : Finset ℂ) : Γ.measure {s | s.1 ∈ F} = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have he : {s : ℂ × ℕ × ℕ | s.1 ∈ insert a F} = {s | s.1 = a} ∪ {s | s.1 ∈ F} := by ext s; simp
    rw [he]
    exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [contour_fiber_null, ih, add_zero])) bot_le

end CatalanCore.Uniform.Decay.Machine.HarmonicAux
