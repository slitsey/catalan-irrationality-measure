module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.EnclosureLog

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Topology Bornology TauCeti

/-- A real ray disjoint from a compact barrier belongs to its unbounded complement. -/
theorem not_mem_planar_filledHull_real_exterior {K : Set ℂ} {a b x : ℝ}
    (htrace : ∀ r : ℝ, (r : ℂ) ∈ K → a ≤ r ∧ r ≤ b) (hx : x < a ∨ b < x) :
    (x : ℂ) ∉ filledHull K := by
  intro hh
  rcases hx with hx | hx
  · let R : Set ℂ := Complex.ofReal '' Iic x
    have hRc : IsPreconnected R := isPreconnected_Iic.image _ Complex.continuous_ofReal.continuousOn
    have hxR : (x : ℂ) ∈ R := mem_image_of_mem _ le_rfl
    have hRK : R ⊆ Kᶜ := by
      rintro _ ⟨r, hr, rfl⟩ hK
      have hb := (htrace r hK).1
      exact not_lt_of_ge (hb.trans hr) hx
    have hsub := hRc.subset_connectedComponentIn hxR hRK
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp ((mem_filledHull_iff.mp hh).subset hsub)
    let r : ℝ := min x (-|M| - 1)
    have hr : r ≤ x := min_le_left _ _
    have hb := hM (r : ℂ) (mem_image_of_mem _ hr)
    rw [Complex.norm_real, Real.norm_eq_abs] at hb
    have hr' : r ≤ -|M| - 1 := min_le_right _ _
    linarith [neg_le_abs r, le_abs_self M]
  · let R : Set ℂ := Complex.ofReal '' Ici x
    have hRc : IsPreconnected R := isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn
    have hxR : (x : ℂ) ∈ R := mem_image_of_mem _ le_rfl
    have hRK : R ⊆ Kᶜ := by
      rintro _ ⟨r, hr, rfl⟩ hK
      exact not_lt_of_ge (hr.trans (htrace r hK).2) hx
    have hsub := hRc.subset_connectedComponentIn hxR hRK
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp ((mem_filledHull_iff.mp hh).subset hsub)
    let r : ℝ := max x (|M| + 1)
    have hr : x ≤ r := le_max_left _ _
    have hb := hM (r : ℂ) (mem_image_of_mem _ hr)
    rw [Complex.norm_real, Real.norm_eq_abs] at hb
    have hr' : |M| + 1 ≤ r := le_max_right _ _
    linarith [le_abs_self r, le_abs_self M]

noncomputable def reflectedPathTrace (c : ℝ → ℂ) : Set ℂ :=
  c '' Icc (0 : ℝ) 1 ∪ (fun t => star (c t)) '' Icc (0 : ℝ) 1

theorem isCompact_reflectedPathTrace {c : ℝ → ℂ} (hc : Continuous c) :
    IsCompact (reflectedPathTrace c) :=
  (isCompact_Icc.image hc).union (isCompact_Icc.image (Complex.continuous_conj.comp hc))

theorem reflectedPathTrace_star {c : ℝ → ℂ} (z : ℂ) :
    z ∈ reflectedPathTrace c ↔ star z ∈ reflectedPathTrace c := by
  have hs (w : ℂ) : w ∈ reflectedPathTrace c → star w ∈ reflectedPathTrace c := by
    rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t, ht, by simp⟩
  exact ⟨hs z, fun h => by simpa using hs (star z) h⟩
theorem reflectedPathTrace_real {c : ℝ → ℂ} {a b : ℝ}
    (h0 : c 0 = b) (h1 : c 1 = a)
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (c t).im) (x : ℝ) :
    (x : ℂ) ∈ reflectedPathTrace c ↔ x = a ∨ x = b := by
  constructor
  · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
    · by_cases ht0 : t = 0
      · subst t; right; exact_mod_cast (he.symm.trans h0)
      by_cases ht1 : t = 1
      · subst t; left; exact_mod_cast (he.symm.trans h1)
      have hi := hup t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      have hh : (0 : ℝ) < 0 := by simpa only [he, Complex.ofReal_im] using hi
      exact False.elim ((lt_irrefl (0 : ℝ)) hh)
    · have he' : c t = (x : ℂ) := by simpa using congrArg star he
      by_cases ht0 : t = 0
      · subst t; right; exact_mod_cast (he'.symm.trans h0)
      by_cases ht1 : t = 1
      · subst t; left; exact_mod_cast (he'.symm.trans h1)
      have hi := hup t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      have hh : (0 : ℝ) < 0 := by simpa only [he', Complex.ofReal_im] using hi
      exact False.elim ((lt_irrefl (0 : ℝ)) hh)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨1, by constructor <;> norm_num, h1⟩
    · exact Or.inl ⟨0, by constructor <;> norm_num, h0⟩

/-- The reflected upper path encloses its real endpoint interval. -/
theorem real_mem_filledHull_reflectedPathTrace {c : ℝ → ℂ} (hc : Continuous c)
    {a b x : ℝ} (hab : a < b) (h0 : c 0 = b) (h1 : c 1 = a)
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (c t).im) (hx : x ∈ Ioo a b) :
    (x : ℂ) ∈ filledHull (reflectedPathTrace c) := by
  let K := reflectedPathTrace c
  have hK := isCompact_reflectedPathTrace hc
  have htrace (r : ℝ) (hr : (r : ℂ) ∈ K) : a ≤ r ∧ r ≤ b := by
    rcases (reflectedPathTrace_real h0 h1 hup r).mp hr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hy : ((a - 1 : ℝ) : ℂ) ∉ filledHull K :=
    not_mem_planar_filledHull_real_exterior htrace (Or.inl (by linarith))
  by_contra hn
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have he := connectedComponentIn_compl_eq_of_unbounded_component hrank hK.isBounded
    (mem_filledHull_iff.not.mp hn) (mem_filledHull_iff.not.mp hy)
  have hymem : ((a - 1 : ℝ) : ℂ) ∈ Kᶜ := fun hh => hy (subset_filledHull hh)
  have hcomp : ((a - 1 : ℝ) : ℂ) ∈ connectedComponentIn Kᶜ (x : ℂ) := by
    rw [he]
    exact mem_connectedComponentIn hymem
  exact no_log_on_reflected_upper_path hc (by linarith : a - 1 < a) hx.1 hx.2 h0 h1 hup
    (hasContinuousLogOn_sub_div_sub hK.isClosed hcomp)

end CatalanCore.Uniform.Decay.Machine.RH



