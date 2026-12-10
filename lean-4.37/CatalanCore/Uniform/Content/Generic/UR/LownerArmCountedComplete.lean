module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- Held dimension of a side on the projective moment line ⟨μ, ν⟩: the load μ·a + ν·b
    vanishes on the held space. -/
def LownerArmSide.heldLine (s : LownerArmSide) (μ ν : ℚ) : ℕ :=
  s.moments.length - if s.moments.any (fun (a, b) => μ * a + ν * b != 0) then 1 else 0

/-- Restricted count on the line ⟨μ, ν⟩: the finite level -μ/ν, or ∞ when ν = 0. -/
def LownerArmWindowCount.restrictedLine (c : LownerArmWindowCount) (μ ν : ℚ) : ℕ :=
  if ν ≠ 0 then c.restricted (-μ / ν) else c.restrictedInf

/-- The distinct finite levels the generator emits (before the forms are built). -/
def lownerArmLevels (cs : List LownerArmWindowCount) : List ℚ :=
  (0 :: cs.flatMap (fun c => c.columns.level.toList ++ c.rows.level.toList)).eraseDups

/-! ### Held counts as line counts -/

private theorem sub_ite_congr {n : ℕ} {b1 b2 : Bool} (h : b1 = true ↔ b2 = true) :
    n - (if b1 then 1 else 0) = n - (if b2 then 1 else 0) := by
  have : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
  rw [this]

theorem LownerArmSide.heldLine_eq_exists (s : LownerArmSide) (μ ν : ℚ) :
    s.heldLine μ ν = s.moments.length -
      (if s.moments.any (fun (a, b) => μ * a + ν * b != 0) then 1 else 0) := rfl

theorem lownerArm_any_iff (l : List (ℚ × ℚ)) (μ ν : ℚ) :
    l.any (fun (a, b) => μ * a + ν * b != 0) = true ↔ ∃ m ∈ l, μ * m.1 + ν * m.2 ≠ 0 := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a, b⟩, hm, h⟩
    exact ⟨(a, b), hm, by simpa using h⟩
  · rintro ⟨⟨a, b⟩, hm, h⟩
    exact ⟨(a, b), hm, by simpa using h⟩

theorem LownerArmSide.heldLine_of_ne (s : LownerArmSide) (μ ν : ℚ) (hν : ν ≠ 0) :
    s.heldLine μ ν = s.held (-μ / ν) := by
  unfold LownerArmSide.heldLine LownerArmSide.held
  apply sub_ite_congr
  rw [lownerArm_any_iff, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, ?_⟩
    obtain ⟨a, b⟩ := m
    simp only [bne_iff_ne, ne_eq]
    intro he
    apply h
    simp only at he ⊢
    rw [he]
    field_simp
    ring
  · rintro ⟨⟨a, b⟩, hm, h⟩
    refine ⟨(a, b), hm, ?_⟩
    simp only [bne_iff_ne, ne_eq] at h ⊢
    intro he
    apply h
    field_simp at he ⊢
    linarith

theorem LownerArmSide.held_eq_heldLine (s : LownerArmSide) (z : ℚ) :
    s.held z = s.heldLine (-z) 1 := by
  rw [LownerArmSide.heldLine_of_ne s (-z) 1 one_ne_zero]
  simp

theorem LownerArmSide.heldLine_zero_right (s : LownerArmSide) (μ : ℚ) (hμ : μ ≠ 0) :
    s.heldLine μ 0 = s.heldInf := by
  unfold LownerArmSide.heldLine LownerArmSide.heldInf
  apply sub_ite_congr
  rw [lownerArm_any_iff, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, ?_⟩
    obtain ⟨a, b⟩ := m
    simp only [bne_iff_ne, ne_eq, zero_mul, add_zero, mul_eq_zero, not_or] at h ⊢
    exact h.2
  · rintro ⟨⟨a, b⟩, hm, h⟩
    refine ⟨(a, b), hm, ?_⟩
    simp only [bne_iff_ne, ne_eq] at h
    simp only [zero_mul, add_zero, ne_eq, mul_eq_zero, not_or]
    exact ⟨hμ, h⟩

theorem LownerArmSide.heldInf_eq_heldLine (s : LownerArmSide) :
    s.heldInf = s.heldLine 1 0 := (s.heldLine_zero_right 1 one_ne_zero).symm

/-! ### Per-side comparison with level 0 -/

theorem LownerArmSide.held_le_zero (s : LownerArmSide) (z : ℚ) (hz : s.level ≠ some z) :
    s.held z ≤ s.held 0 := by
  unfold LownerArmSide.held
  by_cases h1 : s.moments.any (fun (a, b) => b != z * a) = true
  · rw [if_pos h1]
    split_ifs <;> omega
  · -- every moment satisfies b = z * a
    have hall : ∀ m ∈ s.moments, m.2 = z * m.1 := by
      intro m hm
      by_contra hne
      apply h1
      rw [List.any_eq_true]
      obtain ⟨a, b⟩ := m
      exact ⟨(a, b), hm, by simpa using hne⟩
    by_cases h0 : s.moments.any (fun (a, b) => b != 0 * a) = true
    · -- some moment has b ≠ 0, hence a ≠ 0: the level is z
      exfalso
      apply hz
      rw [List.any_eq_true] at h0
      obtain ⟨⟨a0, b0⟩, hm0, hb0⟩ := h0
      have ha0 : a0 ≠ 0 := by
        intro ha
        have := hall (a0, b0) hm0
        simp only at this
        simp only [zero_mul, bne_iff_ne, ne_eq] at hb0
        apply hb0
        rw [this, ha, mul_zero]
      have hfind : ∃ p, s.moments.find? (fun (a, _) => a != 0) = some p := by
        cases hf : s.moments.find? (fun (a, _) => a != 0) with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf (a0, b0) hm0
          simp [ha0] at this
        | some p => exact ⟨p, rfl⟩
      obtain ⟨⟨a, b⟩, hp⟩ := hfind
      have hmem := List.mem_of_find?_eq_some hp
      have hne : a ≠ 0 := by
        have := List.find?_some hp
        simpa using this
      have hb : b = z * a := hall (a, b) hmem
      unfold LownerArmSide.level
      rw [hp]
      have hq : b / a = z := by rw [hb]; field_simp
      have hallq : s.moments.all (fun (m, v) => v == z * m) = true := by
        rw [List.all_eq_true]
        rintro ⟨m, v⟩ hm
        simpa using hall (m, v) hm
      have hallq' : (s.moments.all fun x => x.2 == z * x.1) = true := by
        rw [List.all_eq_true]
        intro m hm
        simpa using hall m hm
      simp [hq, hallq']
    · rw [if_neg h1, if_neg h0]

theorem LownerArmSide.heldInf_le_zero (s : LownerArmSide) (h : s.levelInf = false) :
    s.heldInf ≤ s.held 0 := by
  unfold LownerArmSide.heldInf LownerArmSide.held
  by_cases h1 : s.moments.any (fun (a, _) => a != 0) = true
  · rw [if_pos h1]
    split_ifs <;> omega
  · rw [if_neg h1]
    by_cases h0 : s.moments.any (fun (a, b) => b != 0 * a) = true
    · exfalso
      unfold LownerArmSide.levelInf at h
      have hall : s.moments.all (fun (a, _) => a == 0) = true := by
        rw [List.all_eq_true]
        rintro ⟨a, b⟩ hm
        by_contra hne
        apply h1
        rw [List.any_eq_true]
        exact ⟨(a, b), hm, by simpa using hne⟩
      have hany : s.moments.any (fun (_, b) => b != 0) = true := by
        rw [List.any_eq_true] at h0 ⊢
        obtain ⟨⟨a, b⟩, hm, hb⟩ := h0
        exact ⟨(a, b), hm, by simpa using hb⟩
      rw [hall, hany] at h
      simp at h
    · rw [if_neg h0]

/-! ### Window counts -/

theorem LownerArmWindowCount.restricted_ge_held (c : LownerArmWindowCount) (z : ℚ) :
    max (c.columns.held z) (c.rows.held z) ≤ c.restricted z := by
  unfold LownerArmWindowCount.restricted
  dsimp only
  split_ifs <;> omega

theorem LownerArmWindowCount.restricted_of_ne_zero (c : LownerArmWindowCount) (z : ℚ)
    (hz : z ≠ 0) : c.restricted z = if c.paired then c.columns.held z + c.rows.held z
      else max (c.columns.held z) (c.rows.held z) := by
  unfold LownerArmWindowCount.restricted
  dsimp only
  rw [if_neg hz]
  split_ifs <;> omega

theorem LownerArmWindowCount.restricted_paired (c : LownerArmWindowCount) (z : ℚ)
    (h : c.paired = true) : c.restricted z = c.columns.held z + c.rows.held z := by
  simp [LownerArmWindowCount.restricted, h]

theorem LownerArmWindowCount.restrictedInf_eq (c : LownerArmWindowCount) :
    c.restrictedInf = if c.paired then c.columns.heldInf + c.rows.heldInf
      else max c.columns.heldInf c.rows.heldInf := rfl

/-! ### Weighted forms -/

theorem lownerArmWeighted_eval (debit : ℚ) (cs : List LownerArmWindowCount)
    (k : LownerArmWindowCount → ℕ) (x : ℚ) :
    (lownerArmWeighted debit cs k).eval x =
      debit + (cs.map fun c => ((k c : ℕ) : ℚ) * c.weight.eval x).sum := by
  unfold lownerArmWeighted
  suffices h : ∀ (cs : List LownerArmWindowCount) (t : Form),
      (cs.foldl (fun total c =>
        let m : ℚ := k c
        (⟨total.u + m * c.weight.u, total.v + m * c.weight.v⟩ : Form)) t).eval x =
      t.eval x + (cs.map fun c => ((k c : ℕ) : ℚ) * c.weight.eval x).sum by
    have := h cs ⟨debit, 0⟩
    simpa [Form.eval] using this
  intro cs
  induction cs with
  | nil => intro t; simp
  | cons c cs ih =>
    intro t
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, Form.eval]
    ring

theorem lownerArmWeighted_le (debit : ℚ) (cs : List LownerArmWindowCount)
    (k k' : LownerArmWindowCount → ℕ) (x : ℚ)
    (hw : ∀ c ∈ cs, 0 ≤ c.weight.eval x) (hk : ∀ c ∈ cs, k c ≤ k' c) :
    (lownerArmWeighted debit cs k).eval x ≤ (lownerArmWeighted debit cs k').eval x := by
  rw [lownerArmWeighted_eval, lownerArmWeighted_eval]
  have : ∀ cs : List LownerArmWindowCount, (∀ c ∈ cs, 0 ≤ c.weight.eval x) →
      (∀ c ∈ cs, k c ≤ k' c) →
      (cs.map fun c => ((k c : ℕ) : ℚ) * c.weight.eval x).sum ≤
        (cs.map fun c => ((k' c : ℕ) : ℚ) * c.weight.eval x).sum := by
    intro cs
    induction cs with
    | nil => intros; simp
    | cons c cs ih =>
      intro hw hk
      simp only [List.map_cons, List.sum_cons]
      refine add_le_add ?_ (ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
        (fun d hd => hk d (List.mem_cons_of_mem _ hd)))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk c List.mem_cons_self)
        (hw c List.mem_cons_self)
  linarith [this cs hw hk]

/-! ### The emitted list, up to duplicates -/

private theorem dedup_subset (l acc : List Form) :
    ∀ f ∈ l.foldl (fun fs f => if fs.any (lownerSameForm f) then fs else f :: fs) acc,
      f ∈ acc ∨ f ∈ l := by
  induction l generalizing acc with
  | nil => intro f hf; exact Or.inl hf
  | cons h t ih =>
    intro f hf
    rw [List.foldl_cons] at hf
    rcases ih _ f hf with h1 | h1
    · by_cases hh : acc.any (lownerSameForm h) = true
      · rw [if_pos hh] at h1; exact Or.inl h1
      · rw [if_neg hh] at h1
        rcases List.mem_cons.mp h1 with rfl | h1
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

private theorem dedup_acc (l acc : List Form) :
    ∀ e ∈ acc, e ∈ l.foldl (fun fs f => if fs.any (lownerSameForm f) then fs else f :: fs) acc := by
  induction l generalizing acc with
  | nil => intro e he; exact he
  | cons h t ih =>
    intro e he
    rw [List.foldl_cons]
    apply ih
    by_cases hh : acc.any (lownerSameForm h) = true
    · rw [if_pos hh]; exact he
    · rw [if_neg hh]; exact List.mem_cons_of_mem _ he

private theorem dedup_supset (l acc : List Form) :
    ∀ g ∈ l, ∃ f ∈ l.foldl (fun fs f => if fs.any (lownerSameForm f) then fs else f :: fs) acc,
      f.u = g.u ∧ f.v = g.v := by
  induction l generalizing acc with
  | nil => intro g hg; simp at hg
  | cons h t ih =>
    intro g hg
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · by_cases hh : acc.any (lownerSameForm g) = true
      · rw [List.any_eq_true] at hh
        obtain ⟨e, he, hse⟩ := hh
        refine ⟨e, dedup_acc t _ e (by rw [if_pos (List.any_eq_true.mpr ⟨e, he, hse⟩)]; exact he), ?_⟩
        have hs' : g.u = e.u ∧ g.v = e.v := by simpa [lownerSameForm] using hse
        exact ⟨hs'.1.symm, hs'.2.symm⟩
      · refine ⟨g, dedup_acc t _ g ?_, rfl, rfl⟩
        rw [if_neg hh]; exact List.mem_cons_self
    · exact ih _ g hg

theorem lownerArmCandidateForms_mem_cases (debit : ℚ) (cs : List LownerArmWindowCount)
    (f : Form) (hf : f ∈ lownerArmCandidateForms debit cs) :
    f = lownerArmWeighted debit cs
        (fun c => c.columns.moments.length + c.rows.moments.length) ∨
    (∃ z ∈ lownerArmLevels cs,
      f = lownerArmWeighted debit cs (fun c => 2 * c.restricted z)) ∨
    ((cs.any (fun c => c.columns.levelInf || c.rows.levelInf)) = true ∧
      f = lownerArmWeighted debit cs (fun c => 2 * c.restrictedInf)) := by
  unfold lownerArmCandidateForms at hf
  rw [List.mem_reverse] at hf
  rcases dedup_subset _ _ f hf with h | h
  · simp at h
  · simp only [List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨z, hz, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨z, hz, h.symm⟩)
    · split_ifs at h with hc
      · simp only [List.mem_singleton] at h
        exact Or.inr (Or.inr ⟨hc, h⟩)
      · simp at h

theorem lownerArmCandidateForms_level_mem (debit : ℚ) (cs : List LownerArmWindowCount)
    (z : ℚ) (hz : z ∈ lownerArmLevels cs) :
    ∃ f ∈ lownerArmCandidateForms debit cs, ∀ x : ℚ,
      f.eval x = (lownerArmWeighted debit cs (fun c => 2 * c.restricted z)).eval x := by
  unfold lownerArmCandidateForms
  obtain ⟨f, hf, hu, hv⟩ := dedup_supset
    ((lownerArmWeighted debit cs
      (fun c => c.columns.moments.length + c.rows.moments.length)) ::
      ((lownerArmLevels cs).map (fun z => lownerArmWeighted debit cs
        (fun c => 2 * c.restricted z)) ++
      if cs.any (fun c => c.columns.levelInf || c.rows.levelInf) = true then
        [lownerArmWeighted debit cs (fun c => 2 * c.restrictedInf)] else [])) []
    (lownerArmWeighted debit cs (fun c => 2 * c.restricted z))
    (by
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨z, hz, rfl⟩))
  refine ⟨f, List.mem_reverse.mpr hf, fun x => ?_⟩
  simp only [Form.eval, hu, hv]

theorem lownerArmCandidateForms_first_mem (debit : ℚ) (cs : List LownerArmWindowCount) :
    ∃ f ∈ lownerArmCandidateForms debit cs, ∀ x : ℚ,
      f.eval x = (lownerArmWeighted debit cs
        (fun c => c.columns.moments.length + c.rows.moments.length)).eval x := by
  unfold lownerArmCandidateForms
  obtain ⟨f, hf, hu, hv⟩ := dedup_supset
    ((lownerArmWeighted debit cs
      (fun c => c.columns.moments.length + c.rows.moments.length)) ::
      ((lownerArmLevels cs).map (fun z => lownerArmWeighted debit cs
        (fun c => 2 * c.restricted z)) ++
      if cs.any (fun c => c.columns.levelInf || c.rows.levelInf) = true then
        [lownerArmWeighted debit cs (fun c => 2 * c.restrictedInf)] else [])) []
    (lownerArmWeighted debit cs (fun c => c.columns.moments.length + c.rows.moments.length))
    List.mem_cons_self
  refine ⟨f, List.mem_reverse.mpr hf, fun x => ?_⟩
  simp only [Form.eval, hu, hv]

theorem lownerArmCandidateForms_inf_mem (debit : ℚ) (cs : List LownerArmWindowCount)
    (hc : (cs.any (fun c => c.columns.levelInf || c.rows.levelInf)) = true) :
    ∃ f ∈ lownerArmCandidateForms debit cs, ∀ x : ℚ,
      f.eval x = (lownerArmWeighted debit cs (fun c => 2 * c.restrictedInf)).eval x := by
  unfold lownerArmCandidateForms
  obtain ⟨f, hf, hu, hv⟩ := dedup_supset
    ((lownerArmWeighted debit cs
      (fun c => c.columns.moments.length + c.rows.moments.length)) ::
      ((lownerArmLevels cs).map (fun z => lownerArmWeighted debit cs
        (fun c => 2 * c.restricted z)) ++
      if cs.any (fun c => c.columns.levelInf || c.rows.levelInf) = true then
        [lownerArmWeighted debit cs (fun c => 2 * c.restrictedInf)] else [])) []
    (lownerArmWeighted debit cs (fun c => 2 * c.restrictedInf))
    (by
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      refine Or.inr (Or.inr ?_)
      rw [if_pos hc]
      exact List.mem_singleton_self _)
  refine ⟨f, List.mem_reverse.mpr hf, fun x => ?_⟩
  simp only [Form.eval, hu, hv]

theorem lownerArmLevels_zero_mem (cs : List LownerArmWindowCount) :
    (0 : ℚ) ∈ lownerArmLevels cs := by
  unfold lownerArmLevels
  rw [List.mem_eraseDups]
  exact List.mem_cons_self

theorem lownerArmLevels_mem_level (cs : List LownerArmWindowCount) (z : ℚ)
    (c : LownerArmWindowCount) (hc : c ∈ cs)
    (h : c.columns.level = some z ∨ c.rows.level = some z) :
    z ∈ lownerArmLevels cs := by
  unfold lownerArmLevels
  rw [List.mem_eraseDups]
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
  rcases h with h | h
  · simp [h]
  · simp [h]

/-- Max-completeness: for every projective moment line, some emitted form dominates the
    weighted count read on that line, wherever the window weights are nonnegative. -/
theorem lownerArmCandidateForms_complete (debit : ℚ) (cs : List LownerArmWindowCount) (x : ℚ)
    (hw : ∀ c ∈ cs, 0 ≤ c.weight.eval x) (μ ν : ℚ) (hμν : μ ≠ 0 ∨ ν ≠ 0) :
    ∃ f ∈ lownerArmCandidateForms debit cs,
      (lownerArmWeighted debit cs (fun c => 2 * c.restrictedLine μ ν)).eval x ≤ f.eval x := by
  by_cases hν : ν ≠ 0
  · have hr : ∀ c : LownerArmWindowCount, c.restrictedLine μ ν = c.restricted (-μ / ν) := by
      intro c; simp [LownerArmWindowCount.restrictedLine, hν]
    by_cases hz : (-μ / ν) ∈ lownerArmLevels cs
    · obtain ⟨f, hf, he⟩ := lownerArmCandidateForms_level_mem debit cs _ hz
      refine ⟨f, hf, ?_⟩
      rw [he x]
      simp only [hr]
      exact le_rfl
    · obtain ⟨f, hf, he⟩ := lownerArmCandidateForms_level_mem debit cs 0
        (lownerArmLevels_zero_mem cs)
      refine ⟨f, hf, ?_⟩
      rw [he x]
      apply lownerArmWeighted_le debit cs _ _ x hw
      intro c hc
      have hz0 : (-μ / ν) ≠ 0 := fun h0 => hz (h0 ▸ lownerArmLevels_zero_mem cs)
      have hcol : c.columns.level ≠ some (-μ / ν) := fun h =>
        hz (lownerArmLevels_mem_level cs _ c hc (Or.inl h))
      have hrow : c.rows.level ≠ some (-μ / ν) := fun h =>
        hz (lownerArmLevels_mem_level cs _ c hc (Or.inr h))
      rw [hr, c.restricted_of_ne_zero _ hz0]
      have h1 := c.columns.held_le_zero _ hcol
      have h2 := c.rows.held_le_zero _ hrow
      have h3 := c.restricted_ge_held 0
      have h4 := c.restricted_paired 0
      split_ifs with hp
      · have := h4 hp
        omega
      · omega
  · have hν0 : ν = 0 := not_not.mp hν
    have hr : ∀ c : LownerArmWindowCount, c.restrictedLine μ ν = c.restrictedInf := by
      intro c; simp [LownerArmWindowCount.restrictedLine, hν0]
    by_cases hc : (cs.any (fun c => c.columns.levelInf || c.rows.levelInf)) = true
    · obtain ⟨f, hf, he⟩ := lownerArmCandidateForms_inf_mem debit cs hc
      refine ⟨f, hf, ?_⟩
      rw [he x]
      simp only [hr]
      exact le_rfl
    · obtain ⟨f, hf, he⟩ := lownerArmCandidateForms_level_mem debit cs 0
        (lownerArmLevels_zero_mem cs)
      refine ⟨f, hf, ?_⟩
      rw [he x]
      apply lownerArmWeighted_le debit cs _ _ x hw
      intro c hcm
      have hno : c.columns.levelInf = false ∧ c.rows.levelInf = false := by
        by_contra hne
        apply hc
        rw [List.any_eq_true]
        refine ⟨c, hcm, ?_⟩
        cases h1 : c.columns.levelInf <;> cases h2 : c.rows.levelInf <;> simp_all
      obtain ⟨hcol, hrow⟩ := hno
      rw [hr, c.restrictedInf_eq]
      have h1 := c.columns.heldInf_le_zero hcol
      have h2 := c.rows.heldInf_le_zero hrow
      have h3 := c.restricted_ge_held 0
      have h4 := c.restricted_paired 0
      split_ifs with hp
      · have := h4 hp
        omega
      · omega

#print axioms lownerArmCandidateForms_complete

end CatalanCore.Uniform.Content.Generic.UR
