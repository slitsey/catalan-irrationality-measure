module

public import CatalanCore.Uniform.Content.Generic.UR.DensityKey
public import CatalanCore.Uniform.Content.Generic.UR.DensityPM

@[expose] public section

/-!
# Density, the real weight of a type is affine between breakpoints (C01 step 8, item A)

`lenR σ x = max 0 (hi σ x - lo σ x)` is the length of a type interval at a REAL `x` (the same formula as
`IntervalSpec.len`, `lenR_cast`).  `lenR_affine`: on an interval `(l, r)`, `0 ≤ l`, containing no break of
`G`, the length of the interval cut out by forms of the family `G.formFam` is `A + B x`, `A, B ∈ ℚ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Set Classical

namespace CatalanCore.Uniform.Content.Generic.UR

/-- Real evaluation of a form. -/
def Form.evalR (f : Form) (x : ℝ) : ℝ := (f.u : ℝ) + (f.v : ℝ) * x

namespace IntervalSpec

variable (σ : IntervalSpec)

noncomputable def loR (x : ℝ) : ℝ := σ.Ls.sup' σ.hL (fun f => f.evalR x)
noncomputable def hiR (x : ℝ) : ℝ := σ.Us.inf' σ.hU (fun f => f.evalR x)
noncomputable def lenR (x : ℝ) : ℝ := max 0 (σ.hiR x - σ.loR x)

lemma loR_cast (x : ℚ) : σ.loR (x : ℝ) = ((σ.lo x : ℚ) : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro f hf
    have : f.evalR (x : ℝ) = ((f.eval x : ℚ) : ℝ) := by simp [Form.evalR, Form.eval]
    rw [this]
    exact Rat.cast_le.mpr (Finset.le_sup' (fun f : Form => f.eval x) hf)
  · obtain ⟨f, hf, he⟩ := Finset.exists_mem_eq_sup' σ.hL (fun f : Form => f.eval x)
    have h1 : σ.lo x = f.eval x := he
    rw [h1]
    have : f.evalR (x : ℝ) = ((f.eval x : ℚ) : ℝ) := by simp [Form.evalR, Form.eval]
    rw [← this]
    exact Finset.le_sup' (fun f : Form => f.evalR (x : ℝ)) hf

lemma hiR_cast (x : ℚ) : σ.hiR (x : ℝ) = ((σ.hi x : ℚ) : ℝ) := by
  apply le_antisymm
  · obtain ⟨f, hf, he⟩ := Finset.exists_mem_eq_inf' σ.hU (fun f : Form => f.eval x)
    have h1 : σ.hi x = f.eval x := he
    rw [h1]
    have : f.evalR (x : ℝ) = ((f.eval x : ℚ) : ℝ) := by simp [Form.evalR, Form.eval]
    rw [← this]
    exact Finset.inf'_le (fun f : Form => f.evalR (x : ℝ)) hf
  · apply Finset.le_inf'
    intro f hf
    have : f.evalR (x : ℝ) = ((f.eval x : ℚ) : ℝ) := by simp [Form.evalR, Form.eval]
    rw [this]
    exact Rat.cast_le.mpr (Finset.inf'_le (fun f : Form => f.eval x) hf)

lemma lenR_cast (x : ℚ) : σ.lenR (x : ℝ) = ((σ.len x : ℚ) : ℝ) := by
  unfold lenR len
  rw [σ.hiR_cast, σ.loR_cast]
  push_cast
  rfl

end IntervalSpec

/-- A finite set of forms as a PM model. -/
noncomputable def famOf (S : Finset Form) (hS : S.Nonempty) : PMModel :=
  ⟨0, 0, S.image (fun f => (f.u, f.v)), hS.image _⟩

lemma ev_famOf (S : Finset Form) (hS : S.Nonempty) (x : ℝ) :
    (famOf S hS).ev x = S.sup' hS (fun f => f.evalR x) := by
  unfold PMModel.ev famOf
  rw [Finset.sup'_image]
  rfl

/-- Two distinct forms of the family that meet at a positive real meet at a break. -/
lemma break_of_cross {G : NodeFamily} {f g : Form} (hf : f ∈ G.formFam) (hg : g ∈ G.formFam) (hne : f ≠ g)
    {y : ℝ} (hy : 0 < y) (h : f.evalR y = g.evalR y) : ∃ b ∈ G.breaks, (b : ℝ) = y := by
  have hv : f.v ≠ g.v := by
    intro hv
    apply hne
    have hvR : (f.v : ℝ) = g.v := by exact_mod_cast hv
    have hu : (f.u : ℝ) = g.u := by
      unfold Form.evalR at h; rw [hvR] at h; linarith
    have hu' : f.u = g.u := by exact_mod_cast hu
    cases f; cases g; simp_all
  have hvR : (f.v : ℝ) - g.v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv)
  have hcast : (((g.u - f.u) / (f.v - g.v) : ℚ) : ℝ) = y := by
    push_cast
    rw [div_eq_iff hvR]
    unfold Form.evalR at h
    linarith
  have hb0 : (0 : ℚ) < (g.u - f.u) / (f.v - g.v) := by
    have : (0 : ℝ) < (((g.u - f.u) / (f.v - g.v) : ℚ) : ℝ) := by rw [hcast]; exact hy
    exact_mod_cast this
  refine ⟨(g.u - f.u) / (f.v - g.v), ⟨hb0, f, hf, g, hg, hne, ?_⟩, hcast⟩
  have hv' : f.v - g.v ≠ 0 := sub_ne_zero.mpr hv
  simp only [Form.eval]
  field_simp
  ring

/-- Negation of a form. -/
def negF (f : Form) : Form := ⟨-f.u, -f.v⟩

lemma sup'_neg_image (S : Finset Form) (hS : S.Nonempty) (x : ℝ) :
    (S.image negF).sup' (hS.image _) (fun f => f.evalR x) = -S.inf' hS (fun f => f.evalR x) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    have := Finset.inf'_le (fun f : Form => f.evalR x) hf
    have e : (negF f).evalR x = -f.evalR x := by simp [negF, Form.evalR]; ring
    rw [e]; linarith
  · obtain ⟨f, hf, he⟩ := Finset.exists_mem_eq_inf' hS (fun f : Form => f.evalR x)
    rw [he]
    have e : (negF f).evalR x = -f.evalR x := by simp [negF, Form.evalR]; ring
    rw [← e]
    exact Finset.le_sup' (fun f : Form => f.evalR x) (Finset.mem_image_of_mem _ hf)

/-- Pure form: the maximum of a finite set of forms is one of them on an interval where no two of different
slope meet. -/
lemma exists_attain_sup (S : Finset Form) (hS : S.Nonempty) {l r : ℝ} (hlr : l < r)
    (hfree : ∀ f ∈ S, ∀ g ∈ S, f.v ≠ g.v → ∀ y ∈ Ioo l r, f.evalR y ≠ g.evalR y) :
    ∃ f ∈ S, ∀ x ∈ Ioo l r, S.sup' hS (fun f => f.evalR x) = f.evalR x := by
  have hc : ∀ y ∈ (famOf S hS).crossings, y ∉ Ioo l r := by
    rintro y ⟨a, ha, b, hb, hne, hy⟩ hyI
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hb
    exact hfree f hf g hg hne y hyI hy
  obtain ⟨a, ha, hx⟩ := (famOf S hS).exists_form_of_free hlr hc
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨f, hf, fun x hxI => by rw [← ev_famOf]; exact hx x hxI⟩

lemma exists_attain_inf (S : Finset Form) (hS : S.Nonempty) {l r : ℝ} (hlr : l < r)
    (hfree : ∀ f ∈ S, ∀ g ∈ S, f.v ≠ g.v → ∀ y ∈ Ioo l r, f.evalR y ≠ g.evalR y) :
    ∃ f ∈ S, ∀ x ∈ Ioo l r, S.inf' hS (fun f => f.evalR x) = f.evalR x := by
  have hfree' : ∀ f ∈ S.image negF, ∀ g ∈ S.image negF, f.v ≠ g.v → ∀ y ∈ Ioo l r, f.evalR y ≠ g.evalR y := by
    intro f hf g hg hv y hy
    obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hg
    have hv0 : f0.v ≠ g0.v := fun h => hv (by simp [negF, h])
    intro he
    apply hfree f0 hf0 g0 hg0 hv0 y hy
    simp only [negF, Form.evalR, Rat.cast_neg] at he ⊢
    linarith
  obtain ⟨f, hf, hx⟩ := exists_attain_sup (S.image negF) (hS.image _) hlr hfree'
  obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp hf
  refine ⟨f0, hf0, fun x hxI => ?_⟩
  have h1 := hx x hxI
  rw [sup'_neg_image S hS x] at h1
  have e : (negF f0).evalR x = -f0.evalR x := by simp [negF, Form.evalR]; ring
  rw [e] at h1
  linarith

lemma lowF_formFam_any {G : NodeFamily} (q : QVec G) (s : TyBits G) : ∀ f ∈ lowF G q s, f ∈ G.formFam := by
  intro f hf
  rcases lowF_cases hf with rfl | ⟨T, -, rfl⟩ | ⟨T, -, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, q T, Or.inl rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, q T, Or.inr rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

lemma upF_formFam_any {G : NodeFamily} (q : QVec G) (s : TyBits G) : ∀ f ∈ upF G q s, f ∈ G.formFam := by
  intro f hf
  rcases upF_cases hf with rfl | ⟨T, -, rfl⟩ | ⟨T, -, rfl⟩ | ⟨-, rfl⟩
  · unfold rangeF
    split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, q T, Or.inl rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, q T, Or.inr rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- **The real length of a type interval is affine between breaks.** -/
theorem lenR_affine {G : NodeFamily} (q : QVec G) (s : TyBits G) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hnb : ∀ b ∈ G.breaks, (b : ℝ) ∉ Ioo l r) :
    ∃ A B : ℚ, ∀ x ∈ Ioo l r, (spec G q s).lenR x = A + B * x := by
  have hfree : ∀ S : Finset Form, (∀ f ∈ S, f ∈ G.formFam) →
      ∀ f ∈ S, ∀ g ∈ S, f.v ≠ g.v → ∀ y ∈ Ioo l r, f.evalR y ≠ g.evalR y := by
    intro S hS f hf g hg hv y hy he
    have hne : f ≠ g := fun h => hv (by rw [h])
    obtain ⟨b, hb, hby⟩ := break_of_cross (hS f hf) (hS g hg) hne (lt_of_le_of_lt hl hy.1) he
    exact hnb b hb (by rw [hby]; exact hy)
  obtain ⟨fL, hfL, hL⟩ := exists_attain_sup (lowF G q s) (spec G q s).hL hlr (hfree _ (lowF_formFam_any q s))
  obtain ⟨fU, hfU, hU⟩ := exists_attain_inf (upF G q s) (spec G q s).hU hlr (hfree _ (upF_formFam_any q s))
  have hlen : ∀ x ∈ Ioo l r, (spec G q s).lenR x = max 0 (fU.evalR x - fL.evalR x) := by
    intro x hx
    have e1 : (spec G q s).loR x = fL.evalR x := hL x hx
    have e2 : (spec G q s).hiR x = fU.evalR x := hU x hx
    unfold IntervalSpec.lenR
    rw [e1, e2]
  by_cases hpos : ∀ x ∈ Ioo l r, 0 ≤ fU.evalR x - fL.evalR x
  · refine ⟨fU.u - fL.u, fU.v - fL.v, fun x hx => ?_⟩
    rw [hlen x hx, max_eq_right (hpos x hx)]
    simp only [Form.evalR]; push_cast; ring
  · push Not at hpos
    obtain ⟨x1, hx1, hneg⟩ := hpos
    refine ⟨0, 0, fun x hx => ?_⟩
    have hle : fU.evalR x - fL.evalR x ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hcont : Continuous (fun y : ℝ => fU.evalR y - fL.evalR y) := by
        unfold Form.evalR; fun_prop
      have h0 : (0 : ℝ) ∈ uIcc (fU.evalR x1 - fL.evalR x1) (fU.evalR x - fL.evalR x) := by
        rw [Set.mem_uIcc]; left; constructor <;> linarith
      obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hcont.continuousOn h0
      have hyI : y ∈ Ioo l r := (convex_Ioo l r).ordConnected.uIcc_subset hx1 hx hy
      have hne : fU ≠ fL := by
        intro h; rw [h] at hneg; linarith
      obtain ⟨b, hb, hby⟩ := break_of_cross (upF_formFam_any q s fU hfU) (lowF_formFam_any q s fL hfL) hne
        (lt_of_le_of_lt hl hyI.1) (by simp only at hy0; linarith)
      exact hnb b hb (by rw [hby]; exact hyI)
    rw [hlen x hx, max_eq_left hle]
    simp

/-- The floor vector at a real point, including at the structural breakpoints. -/
noncomputable def qvecR (G : NodeFamily) (x : ℝ) : QVec G := fun T => ⌊(T.1 : ℝ) / x⌋

lemma qvecR_cast (G : NodeFamily) (x : ℚ) : qvecR G (x : ℝ) = qvec G x := by
  funext T
  simp [qvecR, qvec, qT, ← Rat.cast_div]

/-- The floor vector is constant inside each open interval free of structural breaks. -/
theorem qvecR_eq_of_free {G : NodeFamily} {l r x y : ℝ} (hl : 0 ≤ l)
    (hnb : ∀ b ∈ G.breaks, (b : ℝ) ∉ Ioo l r)
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) : qvecR G x = qvecR G y := by
  funext T
  have ordered (a b : ℝ) (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r)
      (hlt : qvecR G a T < qvecR G b T) : False := by
    let m := qvecR G b T
    have ha₀ : 0 < a := hl.trans_lt ha.1
    have hb₀ : 0 < b := hl.trans_lt hb.1
    have hlt' : (T.1 : ℝ) / a < (m : ℝ) := Int.floor_lt.mp hlt
    have hle' : (m : ℝ) ≤ (T.1 : ℝ) / b := Int.floor_le _
    rw [div_lt_iff₀ ha₀] at hlt'
    rw [le_div_iff₀ hb₀] at hle'
    let f := phiF T.1 m
    have hfa : f.evalR a < 0 := by
      simpa [f, phiF, Form.evalR, sub_eq_add_neg] using sub_neg.mpr hlt'
    have hfb : 0 ≤ f.evalR b := by
      simpa [f, phiF, Form.evalR, sub_eq_add_neg] using sub_nonneg.mpr hle'
    have hf : f ∈ G.formFam :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, m, Or.inl rfl⟩)))
    have hzero : (⟨0, 0⟩ : Form) ∈ G.formFam := Or.inl rfl
    have hne : f ≠ (⟨0, 0⟩ : Form) := by
      intro he
      simp [he, Form.evalR] at hfa
    have hcont : Continuous f.evalR := by unfold Form.evalR; fun_prop
    have h0 : (0 : ℝ) ∈ uIcc (f.evalR a) (f.evalR b) := by
      rw [Set.mem_uIcc]
      exact Or.inl ⟨hfa.le, hfb⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hcont.continuousOn h0
    have hzI : z ∈ Ioo l r := (convex_Ioo l r).ordConnected.uIcc_subset ha hb hz
    have he : f.evalR z = (⟨0, 0⟩ : Form).evalR z := by simpa [Form.evalR] using hz0
    obtain ⟨q, hq, hqz⟩ := break_of_cross hf hzero hne (hl.trans_lt hzI.1) he
    exact hnb q hq (by rw [hqz]; exact hzI)
  rcases lt_trichotomy (qvecR G x T) (qvecR G y T) with h | h | h
  · exact (ordered x y hx hy h).elim
  · exact h
  · exact (ordered y x hy hx h).elim

end CatalanCore.Uniform.Content.Generic.UR
