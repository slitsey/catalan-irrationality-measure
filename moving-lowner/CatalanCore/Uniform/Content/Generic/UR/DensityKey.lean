module

public import CatalanCore.Uniform.Content.Generic.UR.DensityBridgeType
public import CatalanCore.Uniform.Content.Generic.UR.DensityBridgeForms
public import CatalanCore.Uniform.Content.Generic.UR.DensityLabels

@[expose] public section

/-!
# Density, keys and weights of the class types (C01 step 8, item A)

A *key* of a label `(x, β)` of a family `G` (the row family: `G = F` or the fold of a reflected `F`) is the
pair of the integer vector `q = (⌊T/x⌋)_T` over the thresholds and the side bits `tyOf` of `β` against the
forms `φ_T = T - q_T x`, `ψ_T = (q_T + 1) x - T` and `c' x`.  The key fixes the datum shape
(`datum_shape_eq_of_ty`), hence the read-off rung list.  Here: the interval of labels of a type `s` at a point
with vector `q` is cut out by the forms `lowF q s`, `upF q s` (all in `formFam`); the number of labels
`j/n`, `0 ≤ j < p`, of the type is `n · len` up to `2` (`typeCnt_close`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Classical

namespace CatalanCore.Uniform.Content.Generic.UR

section Key

variable (G : NodeFamily)

/-- Integer vectors over the thresholds. -/
abbrev QVec := G.thresholdSet → ℤ

/-- The type bits of `tyOf`. -/
abbrev TyBits := (G.thresholdSet → Bool × Bool) × Bool

/-- `φ_T = T - q x`. -/
def phiF (T : ℚ) (q : ℤ) : Form := ⟨T, -(q : ℚ)⟩

/-- `ψ_T = (q + 1) x - T`. -/
def psiF (T : ℚ) (q : ℤ) : Form := ⟨-T, (q : ℚ) + 1⟩

/-- The upper end of the label range: `x` (one-sided) or `x/2` (reflected). -/
def rangeF : Form := if G.reflection = true then ⟨0, 1 / 2⟩ else ⟨0, 1⟩

/-- Lower bounds of the labels of type `s`: `0`, `φ_T` (bit `β ≤ φ_T` false), `ψ_T` (bit `β < ψ_T` false),
`c' x` (bit `β < c' x` false). -/
noncomputable def lowF (q : QVec G) (s : TyBits G) : Finset Form :=
  insert ⟨0, 0⟩
    (((univ.filter (fun T : G.thresholdSet => (s.1 T).1 = false)).image (fun T => phiF T.1 (q T))) ∪
      ((univ.filter (fun T : G.thresholdSet => (s.1 T).2 = false)).image (fun T => psiF T.1 (q T))) ∪
      (if s.2 = false then {(⟨0, G.cp⟩ : Form)} else ∅))

/-- Upper bounds of the labels of type `s`. -/
noncomputable def upF (q : QVec G) (s : TyBits G) : Finset Form :=
  insert (rangeF G)
    (((univ.filter (fun T : G.thresholdSet => (s.1 T).1 = true)).image (fun T => phiF T.1 (q T))) ∪
      ((univ.filter (fun T : G.thresholdSet => (s.1 T).2 = true)).image (fun T => psiF T.1 (q T))) ∪
      (if s.2 = true then {(⟨0, G.cp⟩ : Form)} else ∅))

/-- The interval of the labels of type `s` at the vector `q`. -/
noncomputable def spec (q : QVec G) (s : TyBits G) : IntervalSpec where
  Ls := lowF G q s
  Us := upF G q s
  hL := ⟨⟨0, 0⟩, by simp [lowF]⟩
  hU := ⟨rangeF G, by simp [upF]⟩

/-- The integer vector at the point `x`. -/
def qvec (x : ℚ) : QVec G := fun T => qT T.1 x

variable {G}

lemma lowF_phi {q : QVec G} {s : TyBits G} {T : G.thresholdSet} (h : (s.1 T).1 = false) :
    phiF T.1 (q T) ∈ lowF G q s := by
  simp only [lowF, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and]
  right; left; left; exact ⟨T, h, rfl⟩

lemma lowF_psi {q : QVec G} {s : TyBits G} {T : G.thresholdSet} (h : (s.1 T).2 = false) :
    psiF T.1 (q T) ∈ lowF G q s := by
  simp only [lowF, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and]
  right; left; right; exact ⟨T, h, rfl⟩

lemma lowF_cp {q : QVec G} {s : TyBits G} (h : s.2 = false) : (⟨0, G.cp⟩ : Form) ∈ lowF G q s := by
  simp [lowF, h]

lemma lowF_zero {q : QVec G} {s : TyBits G} : (⟨0, 0⟩ : Form) ∈ lowF G q s := by simp [lowF]

lemma upF_phi {q : QVec G} {s : TyBits G} {T : G.thresholdSet} (h : (s.1 T).1 = true) :
    phiF T.1 (q T) ∈ upF G q s := by
  simp only [upF, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and]
  right; left; left; exact ⟨T, h, rfl⟩

lemma upF_psi {q : QVec G} {s : TyBits G} {T : G.thresholdSet} (h : (s.1 T).2 = true) :
    psiF T.1 (q T) ∈ upF G q s := by
  simp only [upF, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and]
  right; left; right; exact ⟨T, h, rfl⟩

lemma upF_cp {q : QVec G} {s : TyBits G} (h : s.2 = true) : (⟨0, G.cp⟩ : Form) ∈ upF G q s := by
  simp [upF, h]

lemma upF_range {q : QVec G} {s : TyBits G} : rangeF G ∈ upF G q s := by simp [upF]

lemma lowF_cases {q : QVec G} {s : TyBits G} {f : Form} (hf : f ∈ lowF G q s) :
    f = ⟨0, 0⟩ ∨ (∃ T : G.thresholdSet, (s.1 T).1 = false ∧ f = phiF T.1 (q T)) ∨
      (∃ T : G.thresholdSet, (s.1 T).2 = false ∧ f = psiF T.1 (q T)) ∨ (s.2 = false ∧ f = ⟨0, G.cp⟩) := by
  simp only [lowF, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and] at hf
  rcases hf with h | (⟨T, hT, h⟩ | ⟨T, hT, h⟩) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨T, hT, h.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨T, hT, h.symm⟩))
  · by_cases hs : s.2 = false
    · simp only [hs, if_true, mem_singleton] at h
      exact Or.inr (Or.inr (Or.inr ⟨hs, h⟩))
    · simp [hs] at h

lemma upF_cases {q : QVec G} {s : TyBits G} {f : Form} (hf : f ∈ upF G q s) :
    f = rangeF G ∨ (∃ T : G.thresholdSet, (s.1 T).1 = true ∧ f = phiF T.1 (q T)) ∨
      (∃ T : G.thresholdSet, (s.1 T).2 = true ∧ f = psiF T.1 (q T)) ∨ (s.2 = true ∧ f = ⟨0, G.cp⟩) := by
  simp only [upF, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and] at hf
  rcases hf with h | (⟨T, hT, h⟩ | ⟨T, hT, h⟩) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨T, hT, h.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨T, hT, h.symm⟩))
  · by_cases hs : s.2 = true
    · simp only [hs, if_true, mem_singleton] at h
      exact Or.inr (Or.inr (Or.inr ⟨hs, h⟩))
    · simp [hs] at h

/-- The forms of the type interval are forms of the family (at the integer vector of any point). -/
lemma lowF_formFam (x : ℚ) (s : TyBits G) : ∀ f ∈ lowF G (qvec G x) s, f ∈ G.formFam := by
  intro f hf
  rcases lowF_cases hf with rfl | ⟨T, -, rfl⟩ | ⟨T, -, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, qT T.1 x, Or.inl rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, qT T.1 x, Or.inr (by simp [psiF, qvec])⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

lemma upF_formFam (x : ℚ) (s : TyBits G) : ∀ f ∈ upF G (qvec G x) s, f ∈ G.formFam := by
  intro f hf
  rcases upF_cases hf with rfl | ⟨T, -, rfl⟩ | ⟨T, -, rfl⟩ | ⟨-, rfl⟩
  · unfold rangeF
    split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, qT T.1 x, Or.inl rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T.1, T.2, qT T.1 x, Or.inr (by simp [psiF, qvec])⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-! ### Membership in a type interval -/

lemma phiF_eval (T : ℚ) (q : ℤ) (x : ℚ) : (phiF T q).eval x = T - (q : ℚ) * x := by
  simp [phiF, Form.eval]; ring

lemma psiF_eval (T : ℚ) (q : ℤ) (x : ℚ) : (psiF T q).eval x = ((q : ℚ) + 1) * x - T := by
  simp [psiF, Form.eval]; ring

lemma rangeF_eval (x : ℚ) : (rangeF G).eval x = if G.reflection = true then x / 2 else x := by
  unfold rangeF; split_ifs <;> simp [Form.eval] <;> ring

/-- A label of type `s` lies in the closed interval. -/
lemma tyOf_imp {x β : ℚ} {s : TyBits G} (h0 : 0 ≤ β)
    (hr : (G.reflection = false → β < x) ∧ (G.reflection = true → 2 * β < x)) (h : tyOf G x β = s) :
    (∀ f ∈ lowF G (qvec G x) s, f.eval x ≤ β) ∧ (∀ f ∈ upF G (qvec G x) s, β ≤ f.eval x) := by
  subst h
  have hs1 : ∀ T : G.thresholdSet, ((tyOf G x β).1 T).1 = decide (β ≤ phi T.1 x) := fun T => rfl
  have hs2 : ∀ T : G.thresholdSet, ((tyOf G x β).1 T).2 = decide (β < psi T.1 x) := fun T => rfl
  have hs3 : (tyOf G x β).2 = decide (β < G.cp * x) := rfl
  have hphi : ∀ T : G.thresholdSet, phi T.1 x = (phiF T.1 (qvec G x T)).eval x := fun T => by
    rw [phiF_eval]; simp [phi, qvec]
  have hpsi : ∀ T : G.thresholdSet, psi T.1 x = (psiF T.1 (qvec G x T)).eval x := fun T => by
    rw [psiF_eval]; simp [psi, phi, qvec]; ring
  constructor
  · intro f hf
    rcases lowF_cases hf with rfl | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨hT, rfl⟩
    · simpa [Form.eval] using h0
    · rw [← hphi]
      rw [hs1 T] at hT
      have := of_decide_eq_false hT
      exact (not_le.mp this).le
    · rw [← hpsi]
      rw [hs2 T] at hT
      have := of_decide_eq_false hT
      exact not_lt.mp this
    · rw [hs3] at hT
      have := of_decide_eq_false hT
      simpa [Form.eval] using not_lt.mp this
  · intro f hf
    rcases upF_cases hf with rfl | ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨hT, rfl⟩
    · rw [rangeF_eval]
      split_ifs with hrf
      · have := hr.2 hrf; linarith
      · have := hr.1 (by simpa using hrf); linarith
    · rw [← hphi]
      rw [hs1 T] at hT
      exact of_decide_eq_true hT
    · rw [← hpsi]
      rw [hs2 T] at hT
      exact (of_decide_eq_true hT).le
    · rw [hs3] at hT
      have := of_decide_eq_true hT
      simpa [Form.eval] using this.le

/-- A point strictly inside the interval has the type `s`. -/
lemma tyOf_of_forms {x β : ℚ} {s : TyBits G} (hlow : ∀ f ∈ lowF G (qvec G x) s, f.eval x < β)
    (hup : ∀ f ∈ upF G (qvec G x) s, β < f.eval x) : tyOf G x β = s := by
  have hphi : ∀ T : G.thresholdSet, phi T.1 x = (phiF T.1 (qvec G x T)).eval x := fun T => by
    rw [phiF_eval]; simp [phi, qvec]
  have hpsi : ∀ T : G.thresholdSet, psi T.1 x = (psiF T.1 (qvec G x T)).eval x := fun T => by
    rw [psiF_eval]; simp [psi, phi, qvec]; ring
  obtain ⟨s1, s2⟩ := s
  unfold tyOf
  refine Prod.ext ?_ ?_
  · funext T
    refine Prod.ext ?_ ?_
    · show decide (β ≤ phi T.1 x) = (s1 T).1
      cases hb : (s1 T).1
      · have := hlow _ (lowF_phi (q := qvec G x) (s := (s1, s2)) (T := T) hb)
        rw [← hphi] at this
        simp [not_le.mpr this]
      · have := hup _ (upF_phi (q := qvec G x) (s := (s1, s2)) (T := T) hb)
        rw [← hphi] at this
        simp [this.le]
    · show decide (β < psi T.1 x) = (s1 T).2
      cases hb : (s1 T).2
      · have := hlow _ (lowF_psi (q := qvec G x) (s := (s1, s2)) (T := T) hb)
        rw [← hpsi] at this
        simp [not_lt.mpr this.le]
      · have := hup _ (upF_psi (q := qvec G x) (s := (s1, s2)) (T := T) hb)
        rw [← hpsi] at this
        simp [this]
  · show decide (β < G.cp * x) = s2
    cases hb : s2
    · have := hlow _ (lowF_cp (q := qvec G x) (s := (s1, s2)) hb)
      simp only [Form.eval, zero_add] at this
      simp [not_lt.mpr this.le]
    · have := hup _ (upF_cp (q := qvec G x) (s := (s1, s2)) hb)
      simp only [Form.eval, zero_add] at this
      simp [this]

/-! ### The label count of a type -/

/-- The labels `j` (`0 ≤ j < p`) of a row family: all of them one-sided, `1 ≤ j`, `2 j < p` reflected. -/
def ValidLab (G : NodeFamily) (p j : ℕ) : Prop := G.reflection = true → 1 ≤ j ∧ 2 * j < p

/-- The labels of type `s` at `x = p/n`. -/
noncomputable def typeSet (G : NodeFamily) (n p : ℕ) (s : TyBits G) : Finset ℕ :=
  (range p).filter fun j => ValidLab G p j ∧ tyOf G ((p : ℚ) / n) ((j : ℚ) / n) = s

/-- **The number of labels of a type is `n · len` up to `2`.** -/
theorem typeCnt_close {n p : ℕ} (hn : 0 < n) (s : TyBits G) :
    |((typeSet G n p s).card : ℝ) - n * (((spec G (qvec G ((p : ℚ) / n)) s).len ((p : ℚ) / n) : ℚ) : ℝ)| ≤ 2 := by
  set x : ℚ := (p : ℚ) / n with hx
  set σ := spec G (qvec G x) s with hσ
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hn'' : (0 : ℝ) < n := by exact_mod_cast hn
  -- membership => closed interval
  have hmem : ∀ j ∈ typeSet G n p s, σ.lo x ≤ (j : ℚ) / n ∧ (j : ℚ) / n ≤ σ.hi x := by
    intro j hj
    simp only [typeSet, mem_filter, mem_range] at hj
    obtain ⟨hjp, hv, hty⟩ := hj
    have h0 : 0 ≤ (j : ℚ) / n := by positivity
    have hr : (G.reflection = false → (j : ℚ) / n < x) ∧ (G.reflection = true → 2 * ((j : ℚ) / n) < x) := by
      constructor
      · intro _
        rw [hx, div_lt_div_iff_of_pos_right hn']
        exact_mod_cast hjp
      · intro hrf
        have := (hv hrf).2
        rw [hx]
        have h2 : (2 * j : ℚ) < p := by exact_mod_cast this
        rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn']
        exact h2
    obtain ⟨h1, h2⟩ := tyOf_imp h0 hr hty
    constructor
    · exact Finset.sup'_le _ _ fun f hf => h1 f hf
    · exact Finset.le_inf' _ _ fun f hf => h2 f hf
  by_cases hab : σ.lo x ≤ σ.hi x
  · have hlen : σ.len x = σ.hi x - σ.lo x := by
      unfold IntervalSpec.len
      exact max_eq_right (by linarith)
    have ha : (0 : ℝ) ≤ ((σ.lo x : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ σ.lo x := by
        have h := Finset.le_sup' (fun f : Form => f.eval x) (lowF_zero (q := qvec G x) (s := s))
        have e0 : (⟨0, 0⟩ : Form).eval x = 0 := by simp [Form.eval]
        rw [e0] at h
        exact h
      exact_mod_cast this
    have hb : ((σ.hi x : ℚ) : ℝ) ≤ (p : ℝ) / n := by
      have : σ.hi x ≤ x := by
        have h1 := Finset.inf'_le (fun f : Form => f.eval x) (upF_range (q := qvec G x) (s := s))
        have h2 : (rangeF G).eval x ≤ x := by
          rw [rangeF_eval]; split_ifs
          · have : 0 ≤ x := by rw [hx]; positivity
            linarith
          · exact le_rfl
        exact le_trans h1 h2
      have : ((σ.hi x : ℚ) : ℝ) ≤ ((x : ℚ) : ℝ) := by exact_mod_cast this
      simpa [hx] using this
    have hS : ((typeSet G n p s : Finset ℕ)) ⊆ range p := fun j hj => (mem_filter.mp hj).1
    have key := label_count_between hn (a := ((σ.lo x : ℚ) : ℝ)) (b := ((σ.hi x : ℚ) : ℝ)) ha
      (by exact_mod_cast hab) hb (typeSet G n p s) hS ?_ ?_
    · rw [hlen]; push_cast; exact key
    · intro j hj hlo hhi
      rw [mem_range] at hj
      have hlo' : σ.lo x < (j : ℚ) / n := by
        have h2 : ((σ.lo x : ℚ) : ℝ) < (((j : ℚ) / n : ℚ) : ℝ) := by push_cast; exact hlo
        exact Rat.cast_lt.mp h2
      have hhi' : (j : ℚ) / n < σ.hi x := by
        have h2 : (((j : ℚ) / n : ℚ) : ℝ) < ((σ.hi x : ℚ) : ℝ) := by push_cast; exact hhi
        exact Rat.cast_lt.mp h2
      have hlow : ∀ f ∈ lowF G (qvec G x) s, f.eval x < (j : ℚ) / n := fun f hf =>
        lt_of_le_of_lt (Finset.le_sup' (fun f : Form => f.eval x) hf) hlo'
      have hup : ∀ f ∈ upF G (qvec G x) s, (j : ℚ) / n < f.eval x := fun f hf =>
        lt_of_lt_of_le hhi' (Finset.inf'_le (fun f : Form => f.eval x) hf)
      refine mem_filter.mpr ⟨mem_range.mpr hj, ?_, tyOf_of_forms hlow hup⟩
      intro hrf
      have h0 : (0 : ℚ) < (j : ℚ) / n := by
        have := hlow ⟨0, 0⟩ lowF_zero
        simpa [Form.eval] using this
      have h1 := hup (rangeF G) upF_range
      rw [rangeF_eval, if_pos hrf] at h1
      constructor
      · have : (0 : ℚ) < j := by
          have := (div_pos_iff_of_pos_right hn').mp h0
          exact this
        exact_mod_cast this
      · have : (j : ℚ) / n < ((p : ℚ) / n) / 2 := by rw [hx] at h1; exact h1
        have h3 : (2 * j : ℚ) < p := by
          have h4 : (j : ℚ) / n * 2 < ((p : ℚ) / n) := by linarith
          rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hn'] at h4
          linarith
        exact_mod_cast h3
    · intro j hj
      obtain ⟨h1, h2⟩ := hmem j hj
      constructor
      · have h3 : ((σ.lo x : ℚ) : ℝ) ≤ (((j : ℚ) / n : ℚ) : ℝ) := Rat.cast_le.mpr h1
        push_cast at h3; exact h3
      · have h3 : (((j : ℚ) / n : ℚ) : ℝ) ≤ ((σ.hi x : ℚ) : ℝ) := Rat.cast_le.mpr h2
        push_cast at h3; exact h3
  · have hempty : typeSet G n p s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
      obtain ⟨h1, h2⟩ := hmem j hj
      exact hab (h1.trans h2)
    have hlen : σ.len x = 0 := by
      unfold IntervalSpec.len
      exact max_eq_left (by linarith [not_le.mp hab])
    rw [hempty, hlen]
    simp

end Key

end CatalanCore.Uniform.Content.Generic.UR
