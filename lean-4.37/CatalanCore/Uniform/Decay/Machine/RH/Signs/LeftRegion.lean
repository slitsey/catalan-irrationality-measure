module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Enclosure

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Topology Bornology TauCeti

/-- Fill the reflected upper path to obtain a bounded symmetric region with
the exact open real trace and a negative upper frontier. -/
theorem exists_reflected_path_region {c : ℝ → ℂ} (hc : Continuous c)
    {a b : ℝ} (hab : a < b) (h0 : c 0 = b) (h1 : c 1 = a)
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (c t).im)
    {W : ℂ → ℝ} (hneg : ∀ t ∈ Ioc (0 : ℝ) 1, W (c t) < 0) :
    ∃ U : Set ℂ, IsOpen U ∧ IsBounded U ∧
      (∀ z : ℂ, z ∈ U ↔ star z ∈ U) ∧
      (∀ x : ℝ, (x : ℂ) ∈ U ↔ x ∈ Ioo a b) ∧
      (∀ x : ℝ, (x : ℂ) ∈ closure U → a ≤ x ∧ x ≤ b) ∧
      ∀ z ∈ frontier U, 0 < z.im → W z < 0 := by
  let K : Set ℂ := reflectedPathTrace c
  let U : Set ℂ := filledHull K \ K
  have hK := isCompact_reflectedPathTrace hc
  have hbound : IsBounded U := (isBounded_filledHull.mpr hK.isBounded).subset sdiff_subset
  have htrace (r : ℝ) (hr : (r : ℂ) ∈ K) : a ≤ r ∧ r ≤ b := by
    rcases (reflectedPathTrace_real h0 h1 hup r).mp hr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hcup (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (c t).im := by
    by_cases ht0 : t = 0
    · subst t; simp [h0]
    by_cases ht1 : t = 1
    · subst t; simp [h1]
    exact (hup t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩).le
  refine ⟨U, hK.isClosed.isOpen_filledHull_sdiff, hbound, ?_, ?_, ?_, ?_⟩
  · intro z
    change (z ∈ filledHull K ∧ z ∉ K) ↔ (star z ∈ filledHull K ∧ star z ∉ K)
    rw [conj_mem_planar_filledHull_iff (reflectedPathTrace_star (c := c)) z]
    exact and_congr Iff.rfl (not_congr (reflectedPathTrace_star z))
  · intro x
    constructor
    · intro hx
      have hxa : a < x := by
        by_contra hn
        rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt | heq
        · exact (not_mem_planar_filledHull_real_exterior htrace (Or.inl hlt)) hx.1
        · exact hx.2 ((reflectedPathTrace_real h0 h1 hup x).mpr (Or.inl heq))
      have hxb : x < b := by
        by_contra hn
        rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt | heq
        · exact (not_mem_planar_filledHull_real_exterior htrace (Or.inr hlt)) hx.1
        · exact hx.2 ((reflectedPathTrace_real h0 h1 hup x).mpr (Or.inr heq.symm))
      exact ⟨hxa, hxb⟩
    · intro hx
      refine ⟨real_mem_filledHull_reflectedPathTrace hc hab h0 h1 hup hx, ?_⟩
      intro hh
      rcases (reflectedPathTrace_real h0 h1 hup x).mp hh with hh | hh <;> linarith [hx.1, hx.2]
  · intro x hx
    have hxH : (x : ℂ) ∈ filledHull K :=
      (closure_minimal sdiff_subset (isClosed_planar_filledHull hK.isClosed hK.isBounded)) hx
    constructor
    · by_contra hn
      exact not_mem_planar_filledHull_real_exterior htrace (Or.inl (lt_of_not_ge hn)) hxH
    · by_contra hn
      exact not_mem_planar_filledHull_real_exterior htrace (Or.inr (lt_of_not_ge hn)) hxH
  · intro z hz hzim
    have hzK := frontier_planar_filledHull_sdiff_subset hK.isClosed hK.isBounded hz
    rcases hzK with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · apply hneg t
      refine ⟨?_, ht.2⟩
      by_contra hn
      have ht0 : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
      subst t
      have hh : (0 : ℝ) < 0 := by simpa only [h0, Complex.ofReal_im] using hzim
      exact (lt_irrefl (0 : ℝ)) hh
    · have hh := hcup t ht
      have hzneg : 0 < -(c t).im := by simpa only [← starRingEnd_apply, Complex.conj_im] using hzim
      linarith

end CatalanCore.Uniform.Decay.Machine.RH


