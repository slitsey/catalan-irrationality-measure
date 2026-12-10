module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Geometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Choice
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner

theorem punctured_range (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ)) :
    L.range \ {(J : ℂ)} = (fun t : ℝ => L.γ (t : ℂ)) '' Ico (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    intro he
    apply hn
    simp only [mem_singleton_iff]
    simpa only [he, ofReal_one] using hJ
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, ?_⟩
    intro he
    have hh : L.γ (t : ℂ) = L.γ 1 := (mem_singleton_iff.mp he).trans hJ.symm
    have heq := L.injOn ⟨ht.1, ht.2.le⟩ (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by simpa using hh)
    exact ht.2.ne heq

/-- All free-arc topology except positive-set contact follows from the analytic leg. -/
theorem freeArc_of_touch (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {G : ℂ → ℝ} (hzero : ∀ z ∈ L.range, G z = 0)
    (htouch : ∃ z ∈ L.range, z ∈ closure (PositiveUpper G)) :
    FreeArcHypotheses G J L.range := by
  have hc : ContinuousOn (fun t : ℝ => L.γ (t : ℂ)) (Icc (0 : ℝ) 1) :=
    L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  have hp := punctured_range L hJ
  refine ⟨L.isCompact_range, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htouch⟩
  · exact (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).image _ hc
  · rintro z ⟨t, ht, rfl⟩
    rcases lt_or_eq_of_le ht.2 with hi | rfl
    · exact (hup t ⟨ht.1, hi⟩).le
    · simpa only [ofReal_one, hJ, ofReal_im] using (le_refl (0 : ℝ))
  · intro z hz
    rw [hzero z hz]
  · exact ⟨1, by norm_num, by simpa using hJ⟩
  · rw [hp]
    exact isPreconnected_Ico.image _ (hc.mono Ico_subset_Icc_self)
  · rw [hp]
    rintro z ⟨t, ht, rfl⟩
    exact hup t ht
  · rw [hp]
    have hh := (hc 1 (show (1 : ℝ) ∈ Icc 0 1 by norm_num)).mono Ico_subset_Icc_self
    have he := hh.mem_closure_image (show (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) by rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨zero_le_one, le_rfl⟩)
    simpa only [ofReal_one, hJ] using he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.freeArc_of_touch
