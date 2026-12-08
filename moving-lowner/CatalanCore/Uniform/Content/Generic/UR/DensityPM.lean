module

public import CatalanCore.Uniform.Content.Generic.UR.IntegrationCells
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Density, piecewise maximum of affine functions (C01 steps 8-9, capacity-free route)

A *PM density* is `Φ` such that on every structural cell `(l, r)` (ends in a rational set `Bs` finite on
windows, no point of `Bs` inside) `Φ` is the maximum of a finite nonempty family of affine functions with
rational coefficients (the functions `g_c(x) = H c - Σ_{w<c} N(w; x)` of the ladder, `c` over the finite cut
range; `UR/DensityCap.readoff_phiMax_close`).  No capacity is needed, and nothing is asked of `Φ` on `Bs`.

* `PMModel`: a cell `(l, r)` and the family; `PMModel.ev` the maximum, `crossings` the points where two affine
  functions of different slope meet, `exists_form_of_free`: the maximum is one of the functions on a
  crossing-free interval.
* `PMData Φ`: the cellwise description.
* `PMData.cellData : CellData Φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set

namespace CatalanCore.Uniform.Content.Generic.UR

/-- A cell `(l, r)` with a finite nonempty family of rational affine functions `a.1 + a.2 x`. -/
structure PMModel where
  l : ℝ
  r : ℝ
  fam : Finset (ℚ × ℚ)
  ne : fam.Nonempty

namespace PMModel

variable (M : PMModel)

/-- The maximum of the family. -/
noncomputable def ev (y : ℝ) : ℝ := M.fam.sup' M.ne (fun a => (a.1 : ℝ) + (a.2 : ℝ) * y)

/-- The points where two functions of the family with different slopes meet. -/
def crossings : Set ℝ :=
  {y | ∃ a ∈ M.fam, ∃ b ∈ M.fam, a.2 ≠ b.2 ∧ (a.1 : ℝ) + (a.2 : ℝ) * y = (b.1 : ℝ) + (b.2 : ℝ) * y}

lemma crossing_eq {a b : ℚ × ℚ} (hne : a.2 ≠ b.2) {y : ℝ}
    (hy : (a.1 : ℝ) + (a.2 : ℝ) * y = (b.1 : ℝ) + (b.2 : ℝ) * y) :
    (((b.1 - a.1) / (a.2 - b.2) : ℚ) : ℝ) = y := by
  have h : (a.2 : ℝ) - b.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  push_cast
  rw [div_eq_iff h]
  linarith

lemma crossings_rat : ∀ b ∈ M.crossings, ∃ q : ℚ, (q : ℝ) = b := by
  rintro y ⟨a, _, b, _, hne, hy⟩
  exact ⟨_, crossing_eq hne hy⟩

lemma crossings_finite : M.crossings.Finite := by
  refine ((Finset.finite_toSet (M.fam ×ˢ M.fam)).image
    (fun ab : (ℚ × ℚ) × (ℚ × ℚ) => (((ab.2.1 - ab.1.1) / (ab.1.2 - ab.2.2) : ℚ) : ℝ))).subset ?_
  rintro y ⟨a, ha, b, hb, hne, hy⟩
  exact ⟨(a, b), by simp [ha, hb], crossing_eq hne hy⟩

lemma ev_continuous : Continuous M.ev := by
  unfold ev
  exact Continuous.finset_sup'_apply M.ne fun a _ => by fun_prop

lemma le_ev {y : ℝ} {a : ℚ × ℚ} (ha : a ∈ M.fam) : (a.1 : ℝ) + (a.2 : ℝ) * y ≤ M.ev y :=
  Finset.le_sup' (fun a : ℚ × ℚ => (a.1 : ℝ) + (a.2 : ℝ) * y) ha

/-- **The maximum of affine functions is one of them on an interval free of crossings.** -/
theorem exists_form_of_free {l r : ℝ} (hlr : l < r) (hfree : ∀ y ∈ M.crossings, y ∉ Ioo l r) :
    ∃ a ∈ M.fam, ∀ x ∈ Ioo l r, M.ev x = a.1 + a.2 * x := by
  set x0 : ℝ := (l + r) / 2 with hx0d
  have hx0 : x0 ∈ Ioo l r := ⟨by rw [hx0d]; linarith, by rw [hx0d]; linarith⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' M.ne (fun a : ℚ × ℚ => (a.1 : ℝ) + (a.2 : ℝ) * x0)
  refine ⟨a, ha, fun x hx => ?_⟩
  apply le_antisymm
  · unfold ev
    apply Finset.sup'_le
    intro b hb
    by_contra hlt
    push Not at hlt
    have hb0 : (b.1 : ℝ) + (b.2 : ℝ) * x0 ≤ (a.1 : ℝ) + (a.2 : ℝ) * x0 := by
      exact (Finset.le_sup' (fun a : ℚ × ℚ => (a.1 : ℝ) + (a.2 : ℝ) * x0) hb).trans hmax.le
    have hcont : Continuous (fun y : ℝ => ((b.1 : ℝ) + (b.2 : ℝ) * y) - ((a.1 : ℝ) + (a.2 : ℝ) * y)) := by
      fun_prop
    have h0 : (0 : ℝ) ∈ uIcc (((b.1 : ℝ) + (b.2 : ℝ) * x0) - ((a.1 : ℝ) + (a.2 : ℝ) * x0))
        (((b.1 : ℝ) + (b.2 : ℝ) * x) - ((a.1 : ℝ) + (a.2 : ℝ) * x)) := by
      rw [mem_uIcc]; left; constructor <;> linarith
    obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hcont.continuousOn h0
    have hyI : y ∈ Ioo l r := (convex_Ioo l r).ordConnected.uIcc_subset hx0 hx hy
    have hne : a.2 ≠ b.2 := by
      intro h
      have : (b.1 : ℝ) + (b.2 : ℝ) * x0 - ((a.1 : ℝ) + (a.2 : ℝ) * x0) =
          (b.1 : ℝ) + (b.2 : ℝ) * x - ((a.1 : ℝ) + (a.2 : ℝ) * x) := by
        rw [← h]; ring
      linarith
    exact hfree y ⟨a, ha, b, hb, hne, by simp only at hy0; linarith⟩ hyI
  · exact M.le_ev ha

theorem affine_of_free {l r : ℝ} (hlr : l < r) (hfree : ∀ y ∈ M.crossings, y ∉ Ioo l r) :
    ∃ A B : ℚ, ∀ x ∈ Ioo l r, M.ev x = A + B * x := by
  obtain ⟨a, -, ha⟩ := M.exists_form_of_free hlr hfree
  exact ⟨a.1, a.2, ha⟩

end PMModel

/-- **A PM density.**  `Bs` are the structural breakpoints (rational, finite on windows); every `x > 0` off `Bs`
lies in the open cell `((model x).l, (model x).r)` whose ends are `0` or in `Bs`, with no point of `Bs` inside;
the model is constant on its cell; `Φ` is the model's maximum there.  Nothing is asked of `Φ` on `Bs`. -/
structure PMData (Φ : ℝ → ℝ) where
  Bs : Set ℝ
  Bs_rat : ∀ b ∈ Bs, ∃ q : ℚ, (q : ℝ) = b
  Bs_fin : ∀ lo hi : ℝ, 0 < lo → (Bs ∩ Icc lo hi).Finite
  model : ℝ → PMModel
  cell_mem : ∀ x, 0 < x → x ∉ Bs → x ∈ Ioo (model x).l (model x).r
  cell_free : ∀ x, 0 < x → x ∉ Bs → ∀ b ∈ Bs, b ∉ Ioo (model x).l (model x).r
  cell_l : ∀ x, 0 < x → x ∉ Bs → (model x).l = 0 ∨ (model x).l ∈ Bs
  cell_l_nonneg : ∀ x, 0 < x → x ∉ Bs → 0 ≤ (model x).l
  cell_r : ∀ x, 0 < x → x ∉ Bs → (model x).r ∈ Bs
  model_const : ∀ x, 0 < x → x ∉ Bs → ∀ y ∈ Ioo (model x).l (model x).r, model y = model x
  phi_eq : ∀ x, 0 < x → x ∉ Bs → Φ x = (model x).ev x

namespace PMData

variable {Φ : ℝ → ℝ} (D : PMData Φ)

/-- The breakpoints of the density: the structural ones and the crossings of the models. -/
def brk : Set ℝ := D.Bs ∪ {y | 0 < y ∧ y ∈ (D.model y).crossings}

private lemma r_mono {y hi : ℝ} (hy : 0 < y) (hyB : y ∉ D.Bs) (hh : 0 < hi) (hhB : hi ∉ D.Bs)
    (hyh : y ≤ hi) : (D.model y).r ≤ (D.model hi).r := by
  by_contra hlt
  push Not at hlt
  exact D.cell_free y hy hyB _ (D.cell_r hi hh hhB)
    ⟨lt_of_lt_of_le (D.cell_mem y hy hyB).1 (hyh.trans (D.cell_mem hi hh hhB).2.le), hlt⟩

private lemma eq_of_same_r {y y' : ℝ} (hy : 0 < y) (hyB : y ∉ D.Bs) (hy' : 0 < y') (hyB' : y' ∉ D.Bs)
    (hr : (D.model y).r = (D.model y').r) (hl : (D.model y).l ≤ (D.model y').l) :
    D.model y' = D.model y := by
  have hll : (D.model y).l = (D.model y').l := by
    by_contra hne
    have hlt : (D.model y).l < (D.model y').l := lt_of_le_of_ne hl hne
    rcases D.cell_l y' hy' hyB' with h0 | hB
    · have := D.cell_l_nonneg y hy hyB
      linarith
    · refine D.cell_free y hy hyB _ hB ⟨hlt, ?_⟩
      have h1 := (D.cell_mem y' hy' hyB').1
      have h2 := (D.cell_mem y' hy' hyB').2
      rw [hr]; linarith
  refine D.model_const y hy hyB y' ⟨?_, ?_⟩
  · rw [hll]; exact (D.cell_mem y' hy' hyB').1
  · rw [hr]; exact (D.cell_mem y' hy' hyB').2

lemma models_finite {lo hi : ℝ} (hlo : 0 < lo) :
    {m : PMModel | ∃ y ∈ Icc lo hi, y ∉ D.Bs ∧ D.model y = m}.Finite := by
  by_cases hlh : lo ≤ hi
  · obtain ⟨hi', hhi', hB', hh'⟩ : ∃ hi' : ℝ, hi ≤ hi' ∧ hi' ∉ D.Bs ∧ 0 < hi' := by
      have hfin := D.Bs_fin lo (hi + 1) hlo
      have : ∃ y : ℝ, hi < y ∧ y < hi + 1 ∧ y ∉ D.Bs := by
        by_contra hcon
        push Not at hcon
        have hsub : Ioo hi (hi + 1) ⊆ D.Bs ∩ Icc lo (hi + 1) := fun y hy =>
          ⟨hcon y hy.1 hy.2, hlh.trans hy.1.le, hy.2.le⟩
        exact (Set.Ioo_infinite (by linarith : hi < hi + 1)) (hfin.subset hsub)
      obtain ⟨y, h1, h2, h3⟩ := this
      exact ⟨y, h1.le, h3, by linarith [hlo, hlh]⟩
    set R : ℝ := (D.model hi').r
    refine Set.Finite.of_finite_image (f := PMModel.r) ?_ ?_
    · refine ((D.Bs_fin lo R hlo).subset ?_)
      rintro _ ⟨m, ⟨y, hy, hyB, rfl⟩, rfl⟩
      have hy0 : 0 < y := lt_of_lt_of_le hlo hy.1
      refine ⟨D.cell_r y hy0 hyB, ?_, D.r_mono hy0 hyB hh' hB' (hy.2.trans hhi')⟩
      exact hy.1.trans (D.cell_mem y hy0 hyB).2.le
    · rintro _ ⟨y, hy, hyB, rfl⟩ _ ⟨y', hy', hyB', rfl⟩ hr
      have hy0 : 0 < y := lt_of_lt_of_le hlo hy.1
      have hy0' : 0 < y' := lt_of_lt_of_le hlo hy'.1
      rcases le_total (D.model y).l (D.model y').l with h | h
      · exact (D.eq_of_same_r hy0 hyB hy0' hyB' hr h).symm
      · exact D.eq_of_same_r hy0' hyB' hy0 hyB hr.symm h
  · have : {m : PMModel | ∃ y ∈ Icc lo hi, y ∉ D.Bs ∧ D.model y = m} = ∅ := by
      ext m; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨y, hy, _⟩
      exact hlh (hy.1.trans hy.2)
    rw [this]; exact finite_empty

/-- **`CellData` of a PM density.** -/
noncomputable def cellData : CellData Φ where
  brk := D.brk
  rat := by
    rintro b (hb | ⟨-, hb⟩)
    · exact D.Bs_rat b hb
    · exact (D.model b).crossings_rat b hb
  fin := by
    intro lo hi hlo
    have h1 := D.Bs_fin lo hi hlo
    have h2 := (D.models_finite (hi := hi) hlo).biUnion fun m _ => m.crossings_finite
    refine (h1.union h2).subset ?_
    rintro b ⟨hb | ⟨hb0, hb⟩, hb1, hb2⟩
    · exact Or.inl ⟨hb, hb1, hb2⟩
    · by_cases hbB : b ∈ D.Bs
      · exact Or.inl ⟨hbB, hb1, hb2⟩
      · exact Or.inr (mem_biUnion (x := D.model b) ⟨b, ⟨hb1, hb2⟩, hbB, rfl⟩ hb)
  affine := by
    intro l r hl hlr hno
    set x₀ : ℝ := (l + r) / 2 with hx₀
    have hx₀l : l < x₀ := by rw [hx₀]; linarith
    have hx₀r : x₀ < r := by rw [hx₀]; linarith
    have hx0 : 0 < x₀ := by linarith
    have hBfree : ∀ b ∈ D.Bs, b ∉ Ioo l r := fun b hb hbm => hno b (Or.inl hb) hbm
    have hx₀B : x₀ ∉ D.Bs := fun h => hBfree _ h ⟨hx₀l, hx₀r⟩
    set M := D.model x₀ with hM
    have hcell := D.cell_mem x₀ hx0 hx₀B
    have hML : M.l ≤ l := by
      by_contra h
      push Not at h
      rcases D.cell_l x₀ hx0 hx₀B with h0 | h0
      · rw [← hM] at h0; linarith
      · rw [← hM] at h0
        exact hBfree _ h0 ⟨h, lt_trans hcell.1 hx₀r⟩
    have hMR : r ≤ M.r := by
      by_contra h
      push Not at h
      exact hBfree _ (D.cell_r x₀ hx0 hx₀B) ⟨lt_trans hx₀l hcell.2, h⟩
    have hnoM : ∀ b ∈ M.crossings, b ∉ Ioo l r := by
      intro b hb hbm
      have hb0 : 0 < b := lt_trans hl hbm.1
      have hbc : b ∈ Ioo (D.model x₀).l (D.model x₀).r :=
        ⟨lt_of_le_of_lt hML hbm.1, lt_of_lt_of_le hbm.2 hMR⟩
      have := D.model_const x₀ hx0 hx₀B b hbc
      exact hno b (Or.inr ⟨hb0, by rw [this]; exact hb⟩) hbm
    obtain ⟨A, B, hAB⟩ := M.affine_of_free hlr hnoM
    refine ⟨A, B, fun x hx => ?_⟩
    have hx0' : 0 < x := lt_trans hl hx.1
    have hxc : x ∈ Ioo (D.model x₀).l (D.model x₀).r :=
      ⟨lt_of_le_of_lt hML hx.1, lt_of_lt_of_le hx.2 hMR⟩
    have hxB : x ∉ D.Bs := fun h => hBfree _ h hx
    rw [D.phi_eq x hx0' hxB, D.model_const x₀ hx0 hx₀B x hxc]
    exact hAB x hx

end PMData

/-- A positive point outside the break set has a gap bounded by adjacent breaks or zero. -/
lemma pmGap_exists {Bs : Set ℝ}
    (hfin : ∀ lo hi : ℝ, 0 < lo → (Bs ∩ Icc lo hi).Finite)
    {x : ℝ} (hx : 0 < x) (hxB : x ∉ Bs) {b : ℝ} (hb : b ∈ Bs) (hxb : x < b) :
    ∃ l r : ℝ, (l = 0 ∨ l ∈ Bs) ∧ 0 ≤ l ∧ r ∈ Bs ∧
      x ∈ Ioo l r ∧ ∀ y ∈ Bs, y ∉ Ioo l r := by
  classical
  let U := (hfin x b hx).toFinset
  have hU (y : ℝ) : y ∈ U ↔ y ∈ Bs ∧ x ≤ y ∧ y ≤ b := by simp [U]
  have hbU : b ∈ U := (hU b).2 ⟨hb, hxb.le, le_rfl⟩
  let r := U.min' ⟨b, hbU⟩
  obtain ⟨hrB, hxr, hrb⟩ := (hU r).1 (Finset.min'_mem _ _)
  have hxr' : x < r := hxr.lt_of_ne (fun he => hxB (he.symm ▸ hrB))
  have hright (y : ℝ) (hy : y ∈ Bs) (hxy : x ≤ y) : r ≤ y := by
    by_cases hyb : y ≤ b
    · exact Finset.min'_le _ _ ((hU y).2 ⟨hy, hxy, hyb⟩)
    · exact hrb.trans (le_of_not_ge hyb)
  suffices hleft : ∃ l : ℝ, (l = 0 ∨ l ∈ Bs) ∧ 0 ≤ l ∧ l < x ∧
      ∀ y ∈ Bs, 0 < y → y ≤ x → y ≤ l by
    obtain ⟨l, hlB, hl0, hlx, hl⟩ := hleft
    refine ⟨l, r, hlB, hl0, hrB, ⟨hlx, hxr'⟩, ?_⟩
    intro y hy hyI
    rcases le_total y x with hyx | hxy
    · exact hyI.1.not_ge (hl y hy (hl0.trans_lt hyI.1) hyx)
    · exact hyI.2.not_ge (hright y hy hxy)
  by_cases h : ∃ a ∈ Bs, 0 < a ∧ a < x
  · obtain ⟨a, haB, ha₀, hax⟩ := h
    let L := (hfin a x ha₀).toFinset
    have hL (y : ℝ) : y ∈ L ↔ y ∈ Bs ∧ a ≤ y ∧ y ≤ x := by simp [L]
    have haL : a ∈ L := (hL a).2 ⟨haB, le_rfl, hax.le⟩
    let l := L.max' ⟨a, haL⟩
    obtain ⟨hlB, hal, hlx⟩ := (hL l).1 (Finset.max'_mem _ _)
    refine ⟨l, Or.inr hlB, ha₀.le.trans hal, hlx.lt_of_ne (fun he => hxB (he ▸ hlB)), ?_⟩
    intro y hy _ hyx
    by_cases hay : a ≤ y
    · exact Finset.le_max' _ _ ((hL y).2 ⟨hy, hay, hyx⟩)
    · exact (le_of_not_ge hay).trans hal
  · refine ⟨0, Or.inl rfl, le_rfl, hx, ?_⟩
    intro y hy hy₀ hyx
    exact (h ⟨y, hy, hy₀, hyx.lt_of_ne (fun he => hxB (he ▸ hy))⟩).elim

/-- Two gaps containing the same point have the same endpoints. -/
lemma pmGap_unique {Bs : Set ℝ} {x l r l' r' : ℝ}
    (hl : l = 0 ∨ l ∈ Bs) (hl₀ : 0 ≤ l) (hr : r ∈ Bs)
    (hx : x ∈ Ioo l r) (hf : ∀ b ∈ Bs, b ∉ Ioo l r)
    (hl' : l' = 0 ∨ l' ∈ Bs) (hl₀' : 0 ≤ l') (hr' : r' ∈ Bs)
    (hx' : x ∈ Ioo l' r') (hf' : ∀ b ∈ Bs, b ∉ Ioo l' r') :
    l' = l ∧ r' = r := by
  have left_le {a b t : ℝ} (ha : a = 0 ∨ a ∈ Bs) (hb : 0 ≤ b)
      (hat : a < t) (ht : ∀ y ∈ Bs, y ∉ Ioo b t) : a ≤ b := by
    rcases ha with rfl | ha
    · exact hb
    · exact le_of_not_gt (fun h => ht a ha ⟨h, hat⟩)
  exact ⟨le_antisymm
    (left_le hl' hl₀ (hx'.1.trans hx.2) hf)
    (left_le hl hl₀' (hx.1.trans hx'.2) hf'),
    le_antisymm
      (le_of_not_gt (fun h => hf' r hr ⟨hx'.1.trans hx.2, h⟩))
      (le_of_not_gt (fun h => hf r' hr' ⟨hx.1.trans hx'.2, h⟩))⟩

/-- Assemble cell data from a maximum of affine functions on each structural gap. -/
noncomputable def PMData.ofLocal {Φ : ℝ → ℝ} (Bs : Set ℝ)
    (hrat : ∀ b ∈ Bs, ∃ q : ℚ, (q : ℝ) = b)
    (hfin : ∀ lo hi : ℝ, 0 < lo → (Bs ∩ Icc lo hi).Finite)
    (habove : ∀ x : ℝ, 0 < x → ∃ b ∈ Bs, x < b)
    (hlocal : ∀ l r : ℝ, 0 ≤ l → l < r → (∀ b ∈ Bs, b ∉ Ioo l r) →
      ∃ fam : Finset (ℚ × ℚ), ∃ hne : fam.Nonempty,
        ∀ x ∈ Ioo l r, Φ x = (PMModel.mk l r fam hne).ev x) : PMData Φ := by
  classical
  have gap (x : ℝ) (hx : 0 < x ∧ x ∉ Bs) :
      ∃ l r : ℝ, (l = 0 ∨ l ∈ Bs) ∧ 0 ≤ l ∧ r ∈ Bs ∧
        x ∈ Ioo l r ∧ ∀ y ∈ Bs, y ∉ Ioo l r := by
    obtain ⟨b, hb, hxb⟩ := habove x hx.1
    exact pmGap_exists hfin hx.1 hx.2 hb hxb
  let l := fun x hx => (gap x hx).choose
  let r := fun x hx => (gap x hx).choose_spec.choose
  have hgap (x : ℝ) (hx : 0 < x ∧ x ∉ Bs) :
      (l x hx = 0 ∨ l x hx ∈ Bs) ∧ 0 ≤ l x hx ∧ r x hx ∈ Bs ∧
      x ∈ Ioo (l x hx) (r x hx) ∧ ∀ y ∈ Bs, y ∉ Ioo (l x hx) (r x hx) :=
    (gap x hx).choose_spec.choose_spec
  let cell := fun (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
      (hf : ∀ y ∈ Bs, y ∉ Ioo a b) =>
    PMModel.mk a b (hlocal a b ha hab hf).choose
      (hlocal a b ha hab hf).choose_spec.choose
  have hcell {a b a' b' : ℝ} (ea : a = a') (eb : b = b')
      (ha : 0 ≤ a) (hab : a < b) (hf : ∀ y ∈ Bs, y ∉ Ioo a b)
      (ha' : 0 ≤ a') (hab' : a' < b') (hf' : ∀ y ∈ Bs, y ∉ Ioo a' b') :
      cell a b ha hab hf = cell a' b' ha' hab' hf' := by
    subst a'
    subst b'
    rfl
  let pick := fun x hx => cell (l x hx) (r x hx) (hgap x hx).2.1
    ((hgap x hx).2.2.2.1.1.trans (hgap x hx).2.2.2.1.2) (hgap x hx).2.2.2.2
  let model := fun x => if hx : 0 < x ∧ x ∉ Bs then pick x hx else ⟨0, 0, {0}, by simp⟩
  have hmodel (x : ℝ) (hx : 0 < x ∧ x ∉ Bs) : model x = pick x hx := dite_eq_left hx
  refine ⟨Bs, hrat, hfin, model, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hxB
    rw [hmodel x ⟨hx, hxB⟩]
    exact (hgap x ⟨hx, hxB⟩).2.2.2.1
  · intro x hx hxB
    rw [hmodel x ⟨hx, hxB⟩]
    exact (hgap x ⟨hx, hxB⟩).2.2.2.2
  · intro x hx hxB
    rw [hmodel x ⟨hx, hxB⟩]
    exact (hgap x ⟨hx, hxB⟩).1
  · intro x hx hxB
    rw [hmodel x ⟨hx, hxB⟩]
    exact (hgap x ⟨hx, hxB⟩).2.1
  · intro x hx hxB
    rw [hmodel x ⟨hx, hxB⟩]
    exact (hgap x ⟨hx, hxB⟩).2.2.1
  · intro x hx hxB y hy
    let hx' : 0 < x ∧ x ∉ Bs := ⟨hx, hxB⟩
    rw [hmodel x hx'] at hy ⊢
    change y ∈ Ioo (l x hx') (r x hx') at hy
    obtain ⟨hl, hl₀, hr, _, hf⟩ := hgap x hx'
    have hy' : 0 < y ∧ y ∉ Bs := ⟨hl₀.trans_lt hy.1, fun hb => hf y hb hy⟩
    obtain ⟨hl', hl₀', hr', hym, hf'⟩ := hgap y hy'
    obtain ⟨el, er⟩ := pmGap_unique hl hl₀ hr hy hf hl' hl₀' hr' hym hf'
    rw [hmodel y hy']
    have hxy := (hgap x hx').2.2.2.1.1.trans (hgap x hx').2.2.2.1.2
    exact hcell el er hl₀' (hym.1.trans hym.2) hf' hl₀ hxy hf
  · intro x hx hxB
    let hx' : 0 < x ∧ x ∉ Bs := ⟨hx, hxB⟩
    rw [hmodel x hx']
    obtain ⟨_, hl₀, _, hm, hf⟩ := hgap x hx'
    exact (hlocal (l x hx') (r x hx') hl₀ (hm.1.trans hm.2) hf).choose_spec.choose_spec x hm

end CatalanCore.Uniform.Content.Generic.UR
