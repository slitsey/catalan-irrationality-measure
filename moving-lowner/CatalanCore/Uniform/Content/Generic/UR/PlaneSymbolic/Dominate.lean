module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmCountedComplete
public import CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCountedComplete
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter MeasureTheory HOL

/-- Window-wise count domination along a level-to-line map. -/
structure LownerArmCountLe (line : ℚ → ℚ × ℚ) (c d : LownerArmWindowCount) : Prop where
  weight : c.weight = d.weight
  colLen : c.columns.moments.length ≤ d.columns.moments.length
  rowLen : c.rows.moments.length ≤ d.rows.moments.length
  colEarly : c.columns.early ≤ d.columns.early
  rowEarly : c.rows.early ≤ d.rows.early
  colHeld : ∀ z, c.columns.held z ≤ d.columns.heldLine (line z).1 (line z).2
  rowHeld : ∀ z, c.rows.held z ≤ d.rows.heldLine (line z).1 (line z).2
  colInf : c.columns.heldInf ≤ d.columns.heldInf
  rowInf : c.rows.heldInf ≤ d.rows.heldInf
  paired : c.paired = d.paired

/-- The held count on a line, in the classical `∃` form used by the field-side lemmas
    (`planeHeldLine` of `PLANE-SYMBOLIC-DESIGN` §2.2 is this expression verbatim). -/
theorem LownerArmSide.heldLine_eq (s : LownerArmSide) (μ ν : ℚ) :
    s.heldLine μ ν = s.moments.length -
      (open Classical in
        if ∃ m ∈ s.moments, μ * m.1 + ν * m.2 ≠ 0 then 1 else 0) := by
  classical
  rw [LownerArmSide.heldLine_eq_exists]
  congr 1
  by_cases h : ∃ m ∈ s.moments, μ * m.1 + ν * m.2 ≠ 0
  · rw [if_pos h, if_pos ((lownerArm_any_iff _ _ _).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((lownerArm_any_iff _ _ _).mp h'))]

/-- The count formula is monotone in both held dimensions and in the early count. -/
theorem lownerArm_count_mono (bC bR e bC' bR' e' : ℕ) (h1 : bC ≤ bC') (h2 : bR ≤ bR')
    (h3 : e ≤ e') :
    bC + bR - min (min bC bR) (bC + bR - e) ≤ bC' + bR' - min (min bC' bR') (bC' + bR' - e') := by
  omega

theorem LownerArmWindowCount.restricted_mono_zero (c d : LownerArmWindowCount)
    (h1 : c.columns.held 0 ≤ d.columns.held 0) (h2 : c.rows.held 0 ≤ d.rows.held 0)
    (h3 : c.columns.early ≤ d.columns.early) (h4 : c.rows.early ≤ d.rows.early)
    (h5 : c.paired = d.paired) :
    c.restricted 0 ≤ d.restricted 0 := by
  unfold LownerArmWindowCount.restricted
  dsimp only
  simp only [if_true, h5]
  split_ifs <;> omega

private theorem weighted_forall2_le (debit : ℚ) (R : LownerArmWindowCount → LownerArmWindowCount → Prop)
    (k k' : LownerArmWindowCount → ℕ) (x : ℚ) (cs ds : List LownerArmWindowCount)
    (h : List.Forall₂ R cs ds)
    (hR : ∀ c d, R c d → c.weight = d.weight ∧ k c ≤ k' d)
    (hw : ∀ c ∈ cs, 0 ≤ c.weight.eval x) :
    (lownerArmWeighted debit cs k).eval x ≤ (lownerArmWeighted debit ds k').eval x := by
  rw [lownerArmWeighted_eval, lownerArmWeighted_eval]
  have key : ∀ (cs ds : List LownerArmWindowCount), List.Forall₂ R cs ds →
      (∀ c ∈ cs, 0 ≤ c.weight.eval x) →
      (cs.map fun c => ((k c : ℕ) : ℚ) * c.weight.eval x).sum ≤
        (ds.map fun c => ((k' c : ℕ) : ℚ) * c.weight.eval x).sum := by
    intro cs ds h
    induction h with
    | nil => intros; simp
    | cons hcd hrest ih =>
      rename_i c d cs' ds'
      intro hw
      simp only [List.map_cons, List.sum_cons]
      obtain ⟨hweq, hk⟩ := hR c d hcd
      refine add_le_add ?_ (ih (fun e he => hw e (List.mem_cons_of_mem _ he)))
      rw [← hweq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (hw c List.mem_cons_self)
  linarith [key cs ds h hw]

/-- Domination of counts along a level-to-line map gives domination of candidate forms. -/
theorem lownerArmCandidateForms_dominated (debit : ℚ) (line : ℚ → ℚ × ℚ)
    (hline : ∀ z, (line z).1 ≠ 0 ∨ (line z).2 ≠ 0) (hzero : line 0 = (0, 1))
    (cs ds : List LownerArmWindowCount) (h : List.Forall₂ (LownerArmCountLe line) cs ds)
    (x : ℚ) (hw : ∀ c ∈ cs, 0 ≤ c.weight.eval x) :
    ∀ f ∈ lownerArmCandidateForms debit cs, ∃ g ∈ lownerArmCandidateForms debit ds,
      f.eval x ≤ g.eval x := by
  -- weights transfer to ds
  have hwd : ∀ d ∈ ds, 0 ≤ d.weight.eval x := by
    have : ∀ (cs ds : List LownerArmWindowCount), List.Forall₂ (LownerArmCountLe line) cs ds →
        (∀ c ∈ cs, 0 ≤ c.weight.eval x) → ∀ d ∈ ds, 0 ≤ d.weight.eval x := by
      intro cs ds h
      induction h with
      | nil => intro _ d hd; simp at hd
      | cons hcd hrest ih =>
        rename_i c d' cs' ds'
        intro hw d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · rw [← hcd.weight]; exact hw c List.mem_cons_self
        · exact ih (fun e he => hw e (List.mem_cons_of_mem _ he)) d hd
    exact this cs ds h hw
  intro f hf
  rcases lownerArmCandidateForms_mem_cases debit cs f hf with hf1 | ⟨z, _, hf2⟩ | ⟨hc, hf3⟩
  · -- the first form
    obtain ⟨g, hg, he⟩ := lownerArmCandidateForms_first_mem debit ds
    refine ⟨g, hg, ?_⟩
    rw [hf1, he x]
    refine weighted_forall2_le debit (LownerArmCountLe line) _ _ x cs ds h ?_ hw
    intro c d hcd
    exact ⟨hcd.weight, Nat.add_le_add hcd.colLen hcd.rowLen⟩
  · -- a level form
    have hle : ∀ c d, LownerArmCountLe line c d →
        c.restricted z ≤ d.restrictedLine (line z).1 (line z).2 := by
      intro c d hcd
      by_cases hz0 : z = 0
      · subst hz0
        have e1 : c.columns.held 0 ≤ d.columns.held 0 := by
          have := hcd.colHeld 0
          simp only [hzero] at this
          rwa [d.columns.heldLine_of_ne 0 1 one_ne_zero, neg_zero, zero_div] at this
        have e2 : c.rows.held 0 ≤ d.rows.held 0 := by
          have := hcd.rowHeld 0
          simp only [hzero] at this
          rwa [d.rows.heldLine_of_ne 0 1 one_ne_zero, neg_zero, zero_div] at this
        have hr : d.restrictedLine (line 0).1 (line 0).2 = d.restricted 0 := by
          rw [hzero]
          simp [LownerArmWindowCount.restrictedLine]
        rw [hr]
        exact c.restricted_mono_zero d e1 e2 hcd.colEarly hcd.rowEarly hcd.paired
      · rw [c.restricted_of_ne_zero z hz0]
        have e1 := hcd.colHeld z
        have e2 := hcd.rowHeld z
        by_cases hν : (line z).2 ≠ 0
        · have hr : d.restrictedLine (line z).1 (line z).2 =
              d.restricted (-(line z).1 / (line z).2) := by
            unfold LownerArmWindowCount.restrictedLine
            exact if_pos hν
          rw [hr]
          rw [d.columns.heldLine_of_ne _ _ hν] at e1
          rw [d.rows.heldLine_of_ne _ _ hν] at e2
          have h3 := d.restricted_ge_held (-(line z).1 / (line z).2)
          have h4 := d.restricted_paired (-(line z).1 / (line z).2)
          rw [hcd.paired]
          split_ifs with hp
          · have := h4 hp
            omega
          · omega
        · have hν0 : (line z).2 = 0 := not_not.mp hν
          have hμ : (line z).1 ≠ 0 := by
            rcases hline z with h' | h'
            · exact h'
            · exact absurd hν0 h'
          simp only [LownerArmWindowCount.restrictedLine, hν, if_false,
            LownerArmWindowCount.restrictedInf_eq]
          rw [hν0] at e1 e2
          rw [d.columns.heldLine_zero_right _ hμ] at e1
          rw [d.rows.heldLine_zero_right _ hμ] at e2
          rw [hcd.paired]
          split_ifs <;> omega
    obtain ⟨g, hg, hge⟩ := lownerArmCandidateForms_complete debit ds x hwd (line z).1
      (line z).2 (hline z)
    refine ⟨g, hg, le_trans ?_ hge⟩
    rw [hf2]
    exact weighted_forall2_le debit (LownerArmCountLe line) _ _ x cs ds h
      (fun c d hcd => ⟨hcd.weight, Nat.mul_le_mul_left 2 (hle c d hcd)⟩) hw
  · -- the infinity form
    obtain ⟨g, hg, hge⟩ := lownerArmCandidateForms_complete debit ds x hwd 1 0
      (Or.inl one_ne_zero)
    refine ⟨g, hg, le_trans ?_ hge⟩
    rw [hf3]
    refine weighted_forall2_le debit (LownerArmCountLe line) _ _ x cs ds h
      (fun c d hcd => ⟨hcd.weight, Nat.mul_le_mul_left 2 ?_⟩) hw
    unfold LownerArmWindowCount.restrictedLine
    rw [if_neg (by simp), LownerArmWindowCount.restrictedInf_eq,
      LownerArmWindowCount.restrictedInf_eq]
    rw [hcd.paired]
    split_ifs
    · exact Nat.add_le_add hcd.colInf hcd.rowInf
    · exact max_le_max hcd.colInf hcd.rowInf

/-- Density form, on one index band: generic winner density at most actual winner density,
    almost everywhere. -/
theorem lownerWinningTerms_density_dominated (band : LownerIndexBand) (hb : band.Valid)
    (fs gs : List Form) (hfs : fs ≠ [])
    (h : ∀ x : ℚ, band.interval.lower.toRat < x → x < band.interval.upper.toRat →
      ∀ f ∈ fs, ∃ g ∈ gs, f.eval x ≤ g.eval x) :
    ∀ᵐ x : ℝ, guardedAffineDensity .direct (lownerWinningTerms band fs) x ≤
      guardedAffineDensity .direct (lownerWinningTerms band gs) x := by
  filter_upwards [armWinningTerms_ae band hb fs, armWinningTerms_ae band hb gs] with x h1 h2
  rw [h1, h2]
  by_cases hx : armBandAt band x
  · rw [if_pos hx, if_pos hx]
    obtain ⟨i, f, hfi, hval, -⟩ := armGMax_first fs hfs x
    have hf : f ∈ fs := List.mem_of_getElem? hfi
    rw [hval]
    -- some form of gs lies above f at x, by density of the rationals
    have hex : ∃ g ∈ gs, armFormAt f x ≤ armFormAt g x := by
      by_contra hno
      push_neg at hno
      let U : Set ℝ := {y | (band.interval.lower.toRat : ℝ) < y ∧ y < (band.interval.upper.toRat : ℝ)} ∩
        ⋂ g ∈ {g | g ∈ gs}, {y | armFormAt g y < armFormAt f y}
      have hUo : IsOpen U := by
        refine (isOpen_Ioo (a := (band.interval.lower.toRat : ℝ))
          (b := (band.interval.upper.toRat : ℝ))).inter ?_
        refine Set.Finite.isOpen_biInter (List.finite_toSet gs) (fun g _ => ?_)
        exact isOpen_lt (by unfold armFormAt; fun_prop) (by unfold armFormAt; fun_prop)
      have hUx : x ∈ U := by
        refine ⟨hx, ?_⟩
        simp only [Set.mem_iInter, Set.mem_setOf_eq]
        exact fun g hg => hno g hg
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hUo ⟨x, hUx⟩
      obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
      obtain ⟨g, hg, hle⟩ := h q (Rat.cast_lt.mp hq1) (Rat.cast_lt.mp hq2) f hf
      have hlt := Set.mem_iInter₂.mp hq3 g hg
      simp only [Set.mem_setOf_eq] at hlt
      apply absurd hlt
      simp only [armFormAt, not_lt]
      exact_mod_cast hle
    obtain ⟨g, hg, hle⟩ := hex
    have hgne : gs ≠ [] := List.ne_nil_of_mem hg
    obtain ⟨j, gm, hgj, hvalg, hbest⟩ := armGMax_first gs hgne x
    rw [hvalg]
    obtain ⟨j', hj'⟩ := List.getElem?_of_mem hg
    have := hbest j' g hj'
    split_ifs at this <;> linarith
  · rw [if_neg hx, if_neg hx]

#print axioms lownerArmCandidateForms_dominated
#print axioms lownerWinningTerms_density_dominated

end CatalanCore.Uniform.Content.Generic.UR
