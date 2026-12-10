module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalGammaPrecise
public import CatalanCore.Uniform.Content.Generic.UR.ClosedExpr

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.Eval

namespace ClosedExpr

private def preciseMass {α : Type} : List (α × ℚ) → ℕ
  | [] => 0
  | a :: as => ⌈|a.2|⌉₊ + 1 + preciseMass as

private def preciseBudget (e : ClosedExpr) : ℕ :=
  1 + (preciseMass e.logs + preciseMass e.psi + preciseMass e.psi1 + preciseMass e.logGamma)

private def preciseBits (e : ClosedExpr) (k : ℕ) : ℕ := k + (preciseBudget e).log2 + 6

private def preciseTerm (T : ℕ) (c : ℚ) (I : ClosedInterval) : Iv :=
  if c = 0 then ⟨0, 0⟩ else closedToFixed T (I.scale c)

private def preciseTerms {α : Type} (T : ℕ) (f : α → ClosedInterval) :
    List (α × ℚ) → Iv
  | [] => ⟨0, 0⟩
  | a :: as =>
    if a.2 = 0 then preciseTerms T f as
    else (preciseTerm T a.2 (f a.1)).add (preciseTerms T f as)

private theorem preciseTerms_sound {α : Type} {T : ℕ} {f : α → ClosedInterval}
    {g : α → ℝ} {valid : α → Prop} (h : ∀ x, valid x → (f x).Has (g x))
    (xs : List (α × ℚ)) (hx : ∀ a ∈ xs, valid a.1) :
    EncT T (preciseTerms T f xs) (evalTerms g xs) := by
  induction xs with
  | nil => simp [preciseTerms, EncT, evalTerms]
  | cons a as ih =>
    have ht := ih (fun t ht ↦ hx t (List.mem_cons_of_mem _ ht))
    have ha := h a.1 (hx a (List.mem_cons_self ..))
    by_cases ha₀ : a.2 = 0
    · simpa [preciseTerms, evalTerms, ha₀] using ht
    · simpa only [preciseTerms, preciseTerm, ite_eq_right ha₀, evalTerms, List.map_cons,
        List.sum_cons] using enc_add (closedToFixed_sound (ClosedInterval.has_scale ha a.2)) ht

private theorem preciseTerms_width {α : Type} {p : ℕ} {f : α → ClosedInterval}
    {valid : α → Prop} (h : ∀ x, valid x → (f x).width ≤ 2 / (2 : ℝ) ^ p)
    (xs : List (α × ℚ)) (hx : ∀ a ∈ xs, valid a.1) :
    (closedFromFixed (closedOddScale p) (preciseTerms (closedOddScale p) f xs)).width ≤
      2 * (preciseMass xs : ℝ) / (2 : ℝ) ^ p := by
  let T := closedOddScale p
  have hT : (0 : ℝ) < T := by exact_mod_cast closedOddScale_pos p
  have hgrid := closedOddScale_ge_real p
  induction xs with
  | nil => simp [preciseTerms, preciseMass, closedFromFixed_width, Iv.tickWidth]
  | cons a as ih =>
    have ht := ih (fun t ht ↦ hx t (List.mem_cons_of_mem _ ht))
    have ha := h a.1 (hx a (List.mem_cons_self ..))
    have hc : |(a.2 : ℝ)| ≤ (⌈|a.2|⌉₊ : ℕ) := by
      have hh : |a.2| ≤ (⌈|a.2|⌉₊ : ℕ) := Nat.le_ceil _
      exact_mod_cast hh
    have htail : 0 ≤ (preciseMass as : ℝ) := Nat.cast_nonneg _
    by_cases hz : a.2 = 0
    · simp only [preciseTerms, hz, ↓reduceIte]
      refine ht.trans ?_
      simp only [preciseMass, Nat.cast_add, Nat.cast_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := Nat.cast_nonneg (α := ℝ) (⌈|a.2|⌉₊)
      linarith only [h]
    · have hv := closedFromToFixed_width (closedOddScale_pos p) ((f a.1).scale a.2)
      rw [ClosedInterval.width_scale] at hv
      have hm := (mul_le_mul_of_nonneg_left ha (abs_nonneg (a.2 : ℝ))).trans
        (mul_le_mul_of_nonneg_right hc (by positivity))
      have hh : 2 / (T : ℝ) ≤ 2 / (2 : ℝ) ^ p :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hgrid
      have hhead := hv.trans (add_le_add hm hh)
      simp only [preciseTerms, preciseTerm, hz, ↓reduceIte]
      rw [closedFromFixed_width, Iv.tickWidth_add, add_div]
      rw [closedFromFixed_width] at hhead ht
      refine (add_le_add hhead ht).trans_eq ?_
      simp only [preciseMass, Nat.cast_add, Nat.cast_one]
      ring

private def preciseExpressionTicks (T p : ℕ) (e : ClosedExpr) : Iv :=
  let logs := preciseTerms T (closedLogNatPrecise p) e.logs
  if e.psi = [] ∧ e.psi1 = [] ∧ e.logGamma = [] then logs else
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    let centres := closedPreciseCentres p rows
    let digamma := preciseTerms T (fun q ↦ (closedPsiDeltaPrecise p rows q).add centres.psi) e.psi
    let trigamma := preciseTerms T (closedTrigammaPrecise p rows) e.psi1
    let gamma := preciseTerms T (closedLogGammaPrecise p rows centres) e.logGamma
    ((logs.add digamma).add trigamma).add gamma

/-- Certified evaluation with variable precision and a single shared Taylor coefficient table. -/
def enclosePrecise (e : ClosedExpr) (k : ℕ) : ClosedInterval :=
  let p := preciseBits e k
  let T := closedOddScale p
  (ClosedInterval.point e.rat).add (closedFromFixed T (preciseExpressionTicks T p e))

private theorem precisePsi_sound (p : ℕ) {q : ℚ} (hq : 0 < q) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    let centres := closedPreciseCentres p rows
    ((closedPsiDeltaPrecise p rows q).add centres.psi).Has (psiR (q : ℝ)) := by
  have h := ClosedInterval.has_add (closedPsiDeltaPrecise_sound p hq) (closedPreciseCentres_sound p).1
  simpa only [sub_add_cancel] using h

private theorem precisePsi_width (p : ℕ) {q : ℚ} (hq : 0 < q) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    let centres := closedPreciseCentres p rows
    ((closedPsiDeltaPrecise p rows q).add centres.psi).width ≤ 2 / (2 : ℝ) ^ p := by
  dsimp only
  rw [ClosedInterval.width_add]
  refine (add_le_add (closedPsiDeltaPrecise_width p hq) (closedPreciseCentres_width p).1).trans ?_
  rw [pow_add (2 : ℝ) p 10]
  norm_num
  field_simp
  <;> nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

theorem enclosePrecise_sound (e : ClosedExpr) (h : e.WF) (k : ℕ) :
    (e.enclosePrecise k).Has e.eval := by
  let p := preciseBits e k
  let T := closedOddScale p
  let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
  let centres := closedPreciseCentres p rows
  obtain ⟨hl, hp, ht, hg⟩ := h
  have hT : 0 < T := closedOddScale_pos p
  have hlog := preciseTerms_sound (T := T) (valid := fun n : ℕ ↦ 0 < n)
    (fun _ hn ↦ closedLogNatPrecise_sound hn p) e.logs hl
  have hpsi := preciseTerms_sound (T := T) (valid := fun q : ℚ ↦ 0 < q)
    (fun _ hq ↦ precisePsi_sound p hq) e.psi hp
  have htrigamma := preciseTerms_sound (T := T) (valid := fun q : ℚ ↦ 0 < q)
    (fun _ hq ↦ closedTrigammaPrecise_sound p hq) e.psi1 ht
  have hgamma := preciseTerms_sound (T := T) (valid := fun q : ℚ ↦ 0 < q)
    (fun _ hq ↦ closedLogGammaPrecise_sound p hq) e.logGamma hg
  unfold enclosePrecise preciseExpressionTicks
  dsimp only
  split
  · rename_i hh
    simpa only [ClosedExpr.eval, hh.1, hh.2.1, hh.2.2, evalTerms, List.map_nil, List.sum_nil, add_zero] using
      ClosedInterval.has_add (ClosedInterval.has_point e.rat) (closedFromFixed_sound hT hlog)
  · have h := ClosedInterval.has_add (ClosedInterval.has_point e.rat)
      (closedFromFixed_sound hT (enc_add (enc_add (enc_add hlog hpsi) htrigamma) hgamma))
    simpa only [ClosedExpr.eval, add_assoc] using h


private theorem preciseBudget_width (e : ClosedExpr) (k : ℕ) :
    2 * (preciseBudget e : ℝ) / (2 : ℝ) ^ (preciseBits e k) ≤ 1 / (2 : ℝ) ^ k := by
  let B := preciseBudget e
  have hb := (closed_pow_log2_succ B).le
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  calc
    _ ≤ 2 * (2 : ℝ) ^ (B.log2 + 1) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)
    _ ≤ _ := by
      unfold preciseBits
      rw [pow_add (2 : ℝ) (k + B.log2) 6, pow_add (2 : ℝ) k B.log2, pow_succ (2 : ℝ) B.log2]
      norm_num
      nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B.log2)]

theorem enclosePrecise_width (e : ClosedExpr) (h : e.WF) (k : ℕ) :
    (e.enclosePrecise k).width ≤ 1 / (2 : ℝ) ^ k := by
  let p := preciseBits e k
  let T := closedOddScale p
  let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
  let centres := closedPreciseCentres p rows
  let w := (2 : ℝ) ^ p
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨hl, hp, ht, hg⟩ := h
  have h1 : 1 / w ≤ 2 / w := div_le_div_of_nonneg_right (by norm_num) hw.le
  have hlog := preciseTerms_width (valid := fun n : ℕ ↦ 0 < n)
    (fun _ hn ↦ (closedLogNatPrecise_width hn p).trans h1) e.logs hl
  have hpsi := preciseTerms_width (valid := fun q : ℚ ↦ 0 < q)
    (fun _ hq ↦ precisePsi_width p hq) e.psi hp
  have htrigamma := preciseTerms_width (valid := fun q : ℚ ↦ 0 < q)
    (fun _ hq ↦ (closedTrigammaPrecise_width p hq).trans h1) e.psi1 ht
  have hgamma := preciseTerms_width (valid := fun q : ℚ ↦ 0 < q)
    (fun _ hq ↦ (closedLogGammaPrecise_width p hq).trans h1) e.logGamma hg
  refine le_trans ?_ (preciseBudget_width e k)
  unfold enclosePrecise
  dsimp only
  rw [ClosedInterval.width_add, ClosedInterval.width_point, zero_add]
  unfold preciseExpressionTicks
  dsimp only
  split
  · refine hlog.trans ?_
    apply div_le_div_of_nonneg_right _ hw.le
    have hm : (preciseMass e.logs : ℝ) ≤ (preciseBudget e : ℝ) := by
      exact_mod_cast (show preciseMass e.logs ≤ preciseBudget e by unfold preciseBudget; omega)
    linarith only [hm]
  · rw [closedFromFixed_width] at hlog hpsi htrigamma hgamma ⊢
    simp only [Iv.tickWidth_add, add_div]
    refine (add_le_add (add_le_add (add_le_add hlog hpsi) htrigamma) hgamma).trans ?_
    rw [← add_div, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hw.le
    unfold preciseBudget
    push_cast
    linarith

end ClosedExpr

end CatalanCore.Uniform.Content.Generic.UR
