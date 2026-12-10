module

public import CatalanCore.Uniform.Content.Generic.UR.IntegrationTail

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.Eval (psiR)

/-- A rational constant and finite lists of (argument, coefficient) pairs. -/
structure ClosedExpr where
  rat : ℚ
  logs : List (ℕ × ℚ)
  psi : List (ℚ × ℚ)
  psi1 : List (ℚ × ℚ)
  logGamma : List (ℚ × ℚ)
  deriving DecidableEq, Repr

namespace ClosedExpr

/-- Every argument of a transcendental atom is positive. -/
def WF (e : ClosedExpr) : Prop :=
  (∀ t ∈ e.logs, 0 < t.1) ∧
  (∀ t ∈ e.psi, 0 < t.1) ∧
  (∀ t ∈ e.psi1, 0 < t.1) ∧
  (∀ t ∈ e.logGamma, 0 < t.1)

private def decideList {α : Type} (p : α → Prop) [DecidablePred p] :
    (xs : List α) → Decidable (∀ x ∈ xs, p x)
  | [] => isTrue (by simp)
  | a :: as =>
    letI := decideList p as
    decidable_of_iff (p a ∧ ∀ x ∈ as, p x) (by simp)

instance (e : ClosedExpr) : Decidable e.WF := by
  unfold WF
  letI := decideList (fun t : ℕ × ℚ => 0 < t.1) e.logs
  letI := decideList (fun t : ℚ × ℚ => 0 < t.1) e.psi
  letI := decideList (fun t : ℚ × ℚ => 0 < t.1) e.psi1
  letI := decideList (fun t : ℚ × ℚ => 0 < t.1) e.logGamma
  infer_instance

/-- Evaluate a list of argument-coefficient pairs against a real-valued function. -/
noncomputable def evalTerms {α : Type} (f : α → ℝ) (xs : List (α × ℚ)) : ℝ :=
  (xs.map (fun t => (t.2 : ℝ) * f t.1)).sum

/-- Interpret the coefficients in the reals and evaluate each atom. -/
noncomputable def eval (e : ClosedExpr) : ℝ :=
  (e.rat : ℝ) + evalTerms (fun n : ℕ => Real.log (n : ℝ)) e.logs +
    evalTerms (fun q : ℚ => psiR (q : ℝ)) e.psi +
    evalTerms (fun q : ℚ => psi1R (q : ℝ)) e.psi1 +
    evalTerms (fun q : ℚ => Real.log (Real.Gamma (q : ℝ))) e.logGamma

end ClosedExpr

/-- The C44 span, extended by log Γ at positive rational arguments. -/
noncomputable def closedFormΓ : Submodule ℚ ℝ :=
  closedForm ⊔ Submodule.span ℚ {x | ∃ r : ℚ, 0 < r ∧ x = Real.log (Real.Gamma (r : ℝ))}

theorem closedForm_le_closedFormΓ : closedForm ≤ closedFormΓ := le_sup_left

namespace ClosedExpr

private theorem evalTerms_mem {α : Type} {p : α → Prop} (f : α → ℝ)
    (hf : ∀ x, p x → f x ∈ closedFormΓ) (xs : List (α × ℚ))
    (hxs : ∀ t ∈ xs, p t.1) : evalTerms f xs ∈ closedFormΓ := by
  induction xs with
  | nil => exact closedFormΓ.zero_mem
  | cons t ts ih =>
    change (t.2 : ℝ) * f t.1 + evalTerms f ts ∈ closedFormΓ
    have ht := hf t.1 (hxs t (by simp))
    have hs : (t.2 : ℝ) * f t.1 ∈ closedFormΓ := by
      simpa only [Rat.smul_def] using closedFormΓ.smul_mem t.2 ht
    exact closedFormΓ.add_mem hs (ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu)))

theorem eval_mem (e : ClosedExpr) (h : e.WF) : e.eval ∈ closedFormΓ := by
  obtain ⟨hl, hp, hp1, hg⟩ := h
  have h₀ := closedForm_le_closedFormΓ (rat_mem_closedForm e.rat)
  have h₁ := evalTerms_mem (fun n : ℕ => Real.log (n : ℝ))
    (fun n (_ : 0 < n) => closedForm_le_closedFormΓ (log_mem_closedForm n)) e.logs hl
  have h₂ := evalTerms_mem (fun q : ℚ => psiR (q : ℝ))
    (fun _ hq => closedForm_le_closedFormΓ (psi_mem_closedForm hq)) e.psi hp
  have h₃ := evalTerms_mem (fun q : ℚ => psi1R (q : ℝ))
    (fun _ hq => closedForm_le_closedFormΓ (psi1_mem_closedForm hq)) e.psi1 hp1
  have hγ (q : ℚ) (hq : 0 < q) : Real.log (Real.Gamma (q : ℝ)) ∈ closedFormΓ := by
    let atoms : Set ℝ := {x | ∃ r : ℚ, 0 < r ∧ x = Real.log (Real.Gamma (r : ℝ))}
    have hle : Submodule.span ℚ atoms ≤ closedFormΓ := le_sup_right
    exact hle (Submodule.subset_span ⟨q, hq, rfl⟩)
  have h₄ := evalTerms_mem _ hγ e.logGamma hg
  exact closedFormΓ.add_mem (closedFormΓ.add_mem (closedFormΓ.add_mem
    (closedFormΓ.add_mem h₀ h₁) h₂) h₃) h₄

def add (e f : ClosedExpr) : ClosedExpr where
  rat := e.rat + f.rat
  logs := e.logs ++ f.logs
  psi := e.psi ++ f.psi
  psi1 := e.psi1 ++ f.psi1
  logGamma := e.logGamma ++ f.logGamma

private def scaleTerms {α : Type} (q : ℚ) (xs : List (α × ℚ)) : List (α × ℚ) :=
  xs.map (fun t => (t.1, q * t.2))

def smul (q : ℚ) (e : ClosedExpr) : ClosedExpr where
  rat := q * e.rat
  logs := scaleTerms q e.logs
  psi := scaleTerms q e.psi
  psi1 := scaleTerms q e.psi1
  logGamma := scaleTerms q e.logGamma

private theorem evalTerms_append {α : Type} (f : α → ℝ) (xs ys : List (α × ℚ)) :
    evalTerms f (xs ++ ys) = evalTerms f xs + evalTerms f ys := by
  simp only [evalTerms, List.map_append, List.sum_append]

private theorem evalTerms_scale {α : Type} (f : α → ℝ) (q : ℚ) (xs : List (α × ℚ)) :
    evalTerms f (scaleTerms q xs) = (q : ℝ) * evalTerms f xs := by
  induction xs with
  | nil => simp [scaleTerms, evalTerms]
  | cons t ts ih =>
    simp only [scaleTerms, evalTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Rat.cast_mul]
    ring

theorem eval_add (e f : ClosedExpr) : (e.add f).eval = e.eval + f.eval := by
  simp only [add, eval, evalTerms_append, Rat.cast_add]
  ring

theorem eval_smul (q : ℚ) (e : ClosedExpr) : (e.smul q).eval = (q : ℝ) * e.eval := by
  simp only [smul, eval, evalTerms_scale, Rat.cast_mul]
  ring

private def insertTerm {α : Type} [DecidableEq α] (a : α) (c : ℚ) :
    List (α × ℚ) → List (α × ℚ)
  | [] => if c = 0 then [] else [(a, c)]
  | (b, d) :: ts =>
    if a = b then
      if c + d = 0 then ts else (a, c + d) :: ts
    else (b, d) :: insertTerm a c ts

private def mergeTerms {α : Type} [DecidableEq α] : List (α × ℚ) → List (α × ℚ)
  | [] => []
  | (a, c) :: ts => insertTerm a c (mergeTerms ts)

private theorem evalTerms_insert {α : Type} [DecidableEq α] (f : α → ℝ)
    (a : α) (c : ℚ) (xs : List (α × ℚ)) :
    evalTerms f (insertTerm a c xs) = (c : ℝ) * f a + evalTerms f xs := by
  induction xs with
  | nil =>
    by_cases hc : c = 0 <;> simp [insertTerm, hc, evalTerms]
  | cons t ts ih =>
    obtain ⟨b, d⟩ := t
    by_cases hab : a = b
    · subst b
      by_cases hcd : c + d = 0
      · simp only [insertTerm, ↓reduceIte, hcd, evalTerms, List.map_cons, List.sum_cons]
        have hcd' := congrArg (fun q : ℚ => (q : ℝ)) hcd
        push_cast at hcd'
        linear_combination -(f a) * hcd'
      · simp only [insertTerm, ↓reduceIte, hcd, evalTerms, List.map_cons, List.sum_cons,
          Rat.cast_add]
        ring
    · simp only [insertTerm, hab, ↓reduceIte, evalTerms, List.map_cons, List.sum_cons]
      unfold evalTerms at ih
      rw [ih]
      ring

private theorem evalTerms_merge {α : Type} [DecidableEq α] (f : α → ℝ)
    (xs : List (α × ℚ)) : evalTerms f (mergeTerms xs) = evalTerms f xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, c⟩ := t
    change evalTerms f (insertTerm a c (mergeTerms ts)) = (c : ℝ) * f a + evalTerms f ts
    rw [evalTerms_insert, ih]

private theorem psiR_succ {x : ℝ} (hx : 0 < x) :
    psiR (x + 1) = psiR x + (1 / x) := by
  have hreg (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have step := Complex.digamma_apply_add_one (x : ℂ) hreg
  have hre := congrArg Complex.re step
  simp only [Complex.add_re] at hre
  have hinv : ((x : ℂ)⁻¹).re = 1 / x := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hinv] at hre
  simpa only [psiR, Complex.ofReal_add, Complex.ofReal_one] using hre

/-- Reduce ψ by integer shifts. Fuel is the rational argument's nonnegative floor. -/
private def reducePsi (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (q, 0)
  | fuel + 1 =>
    if 1 < q then
      let shifted := q - 1
      let reduced := reducePsi shifted fuel
      (reduced.1, reduced.2 + 1 / shifted)
    else (q, 0)

private theorem reducePsi_eval (q : ℚ) (fuel : ℕ) :
    psiR ((reducePsi q fuel).1 : ℝ) + ((reducePsi q fuel).2 : ℝ) = psiR (q : ℝ) := by
  induction fuel generalizing q with
  | zero => simp [reducePsi]
  | succ n ih =>
    by_cases h : 1 < q
    · have hpos : 0 < (q : ℝ) - 1 := by
        exact sub_pos.mpr (by exact_mod_cast h)
      have hs := psiR_succ hpos
      rw [sub_add_cancel] at hs
      simp only [reducePsi, h, ↓reduceIte, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
      rw [← add_assoc, ih, Rat.cast_sub, Rat.cast_one, ← hs]
    · simp [reducePsi, h]

private def normPsi : List (ℚ × ℚ) → ℚ × List (ℚ × ℚ)
  | [] => (0, [])
  | (q, c) :: ts =>
    let reduced := reducePsi q (⌊q⌋).toNat
    let tail := normPsi ts
    (c * reduced.2 + tail.1, insertTerm reduced.1 c tail.2)

private theorem normPsi_eval (xs : List (ℚ × ℚ)) :
    ((normPsi xs).1 : ℝ) + evalTerms (fun q : ℚ => psiR (q : ℝ)) (normPsi xs).2 =
      evalTerms (fun q : ℚ => psiR (q : ℝ)) xs := by
  induction xs with
  | nil => simp [normPsi, evalTerms]
  | cons t ts ih =>
    obtain ⟨q, c⟩ := t
    simp only [normPsi]
    rw [Rat.cast_add, Rat.cast_mul, evalTerms_insert]
    change (c : ℝ) * ((reducePsi q (⌊q⌋).toNat).2 : ℝ) + ((normPsi ts).1 : ℝ) +
      ((c : ℝ) * psiR ((reducePsi q (⌊q⌋).toNat).1 : ℝ) +
        evalTerms (fun q : ℚ => psiR (q : ℝ)) (normPsi ts).2) =
      (c : ℝ) * psiR (q : ℝ) + evalTerms (fun q : ℚ => psiR (q : ℝ)) ts
    rw [← reducePsi_eval q (⌊q⌋).toNat, ← ih]
    ring

/-- Combine equal atoms and move digamma arguments down by the recurrence. -/
def norm (e : ClosedExpr) : ClosedExpr :=
  let reduced := normPsi e.psi
  { rat := e.rat + reduced.1
    logs := mergeTerms e.logs
    psi := reduced.2
    psi1 := mergeTerms e.psi1
    logGamma := mergeTerms e.logGamma }

theorem eval_norm (e : ClosedExpr) : e.norm.eval = e.eval := by
  simp only [norm, eval, Rat.cast_add, evalTerms_merge]
  rw [← normPsi_eval e.psi]
  ring

theorem add_wf {e f : ClosedExpr} (he : e.WF) (hf : f.WF) : (e.add f).WF := by
  obtain ⟨hl, hp, hp1, hg⟩ := he
  obtain ⟨hl', hp', hp1', hg'⟩ := hf
  unfold WF add
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hl t) (hl' t)
  · intro t ht
    exact (List.mem_append.mp ht).elim (hp t) (hp' t)
  · intro t ht
    exact (List.mem_append.mp ht).elim (hp1 t) (hp1' t)
  · intro t ht
    exact (List.mem_append.mp ht).elim (hg t) (hg' t)

private theorem insertTerm_all {α : Type} [DecidableEq α] {p : α → Prop}
    {a : α} (ha : p a) (c : ℚ) (xs : List (α × ℚ)) (h : ∀ t ∈ xs, p t.1) :
    ∀ t ∈ insertTerm a c xs, p t.1 := by
  induction xs with
  | nil =>
    by_cases hc : c = 0
    · simp [insertTerm, hc]
    · intro t ht
      have he : t = (a, c) := by simpa [insertTerm, hc] using ht
      subst t
      exact ha
  | cons v vs ih =>
    obtain ⟨b, d⟩ := v
    have hv : ∀ t ∈ vs, p t.1 := fun t ht => h t (List.mem_cons_of_mem _ ht)
    by_cases hb : a = b
    · by_cases hs : c + d = 0
      · simpa [insertTerm, hb, hs] using hv
      · intro t ht
        have ht' : t = (a, c + d) ∨ t ∈ vs := by simpa [insertTerm, hb, hs] using ht
        rcases ht' with rfl | ht'
        · exact ha
        · exact hv _ ht'
    · intro t ht
      have ht' : t = (b, d) ∨ t ∈ insertTerm a c vs := by simpa [insertTerm, hb] using ht
      rcases ht' with rfl | ht'
      · exact h _ (by simp)
      · exact ih hv _ ht'

private theorem mergeTerms_all {α : Type} [DecidableEq α] {p : α → Prop}
    (xs : List (α × ℚ)) (h : ∀ t ∈ xs, p t.1) : ∀ t ∈ mergeTerms xs, p t.1 := by
  induction xs with
  | nil => simp [mergeTerms]
  | cons t xs ih =>
    obtain ⟨a, c⟩ := t
    exact insertTerm_all (h (a, c) (by simp)) c (mergeTerms xs)
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

private theorem reducePsi_pos (q : ℚ) (hq : 0 < q) (fuel : ℕ) :
    0 < (reducePsi q fuel).1 := by
  induction fuel generalizing q with
  | zero => exact hq
  | succ n ih =>
    by_cases h : 1 < q
    · simpa only [reducePsi, ite_eq_left h] using ih (q - 1) (sub_pos.mpr h)
    · simpa only [reducePsi, ite_eq_right h] using hq

private theorem normPsi_all (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    ∀ t ∈ (normPsi xs).2, 0 < t.1 := by
  induction xs with
  | nil => simp [normPsi]
  | cons t xs ih =>
    obtain ⟨q, c⟩ := t
    have hq : 0 < q := h (q, c) (by simp)
    have hxs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact insertTerm_all (reducePsi_pos q hq (⌊q⌋).toNat) c (normPsi xs).2 hxs

theorem norm_wf {e : ClosedExpr} (h : e.WF) : e.norm.WF := by
  obtain ⟨hl, hp, hp1, hg⟩ := h
  exact ⟨mergeTerms_all _ hl, normPsi_all _ hp, mergeTerms_all _ hp1, mergeTerms_all _ hg⟩

end ClosedExpr

end CatalanCore.Uniform.Content.Generic.UR

