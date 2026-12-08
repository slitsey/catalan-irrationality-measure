module

public import CatalanCore.Uniform.Content.Generic.UR.ClosedExpr
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset ClosedExpr
open CatalanCore.Uniform.Content.Generic.Eval (psiR psiR_hasSum)
open scoped Topology

private theorem harmonic_real_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ range n, (((k + 1 : ℕ) : ℝ))⁻¹ := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem harmonic_blocks (d n : ℕ) :
    (∑ k ∈ range n, ∑ j ∈ range d, (((k * d + j + 1 : ℕ) : ℝ))⁻¹) =
      (harmonic (n * d) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, harmonic_real_sum (n * d + d),
      sum_range_add, harmonic_real_sum (n * d)]

private theorem psi_grid_partial (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (∑ j ∈ range d, ∑ k ∈ range n,
      (1 / ((k : ℝ) + 1) - 1 / (((j : ℝ) + 1) / d + k))) =
      (d : ℝ) * ((harmonic n : ℝ) - (harmonic (n * d) : ℝ)) := by
  have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hterm (k j : ℕ) : 1 / (((j : ℝ) + 1) / d + k) =
      (d : ℝ) * (((k * d + j + 1 : ℕ) : ℝ))⁻¹ := by
    push_cast
    rw [show ((j : ℝ) + 1) / d + k = ((k : ℝ) * d + j + 1) / d by field_simp <;> ring]
    rw [one_div_div, div_eq_mul_inv]
  have hleft : (∑ _j ∈ range d, ∑ k ∈ range n, 1 / ((k : ℝ) + 1)) =
      (d : ℝ) * (harmonic n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, harmonic_real_sum,
      one_div, Nat.cast_add, Nat.cast_one]
  have hright : (∑ j ∈ range d, ∑ k ∈ range n, (d : ℝ) * (((k * d + j + 1 : ℕ) : ℝ))⁻¹) =
      (d : ℝ) * (harmonic (n * d) : ℝ) := by
    simp_rw [← Finset.mul_sum]
    rw [← harmonic_blocks d n]
    congr 1
    exact Finset.sum_comm
  simp_rw [hterm, sum_sub_distrib]
  rw [hleft, hright, mul_sub]

set_option maxHeartbeats 800000 in
private theorem psi_grid_full (d : ℕ) (hd : 0 < d) :
    (∑ j ∈ range d, psiR (((j : ℝ) + 1) / d)) =
      (d : ℝ) * psiR 1 - (d : ℝ) * Real.log d := by
  have hps (j : ℕ) (_ : j ∈ range d) :
      Tendsto (fun n : ℕ => ∑ k ∈ range n,
        (1 / ((k : ℝ) + 1) - 1 / (((j : ℝ) + 1) / d + k))) atTop
        (𝓝 (psiR (((j : ℝ) + 1) / d) + Real.eulerMascheroniConstant)) :=
    (psiR_hasSum (by positivity)).tendsto_sum_nat
  have hfinite := tendsto_finsetSum _ hps
  have hmul : Tendsto (fun n : ℕ => n * d) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b, fun n hn => hn.trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1 ≤ d from hd))⟩
  have hdiff := Real.tendsto_harmonic_sub_log.sub
    (Real.tendsto_harmonic_sub_log.comp hmul)
  have hDiffLog : Tendsto (fun n : ℕ => (d : ℝ) *
      ((harmonic n : ℝ) - (harmonic (n * d) : ℝ))) atTop
      (𝓝 (-(d : ℝ) * Real.log d)) := by
    have h := (tendsto_const_nhds (x := (d : ℝ))).mul
      (hdiff.sub (tendsto_const_nhds (x := Real.log d)))
    simp only [sub_self, zero_sub, mul_neg, neg_mul] at h ⊢
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)).ne'
    have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    dsimp only [Function.comp_apply]
    rw [Nat.cast_mul, Real.log_mul hnR hdR]
    ring
  have hlim := tendsto_nhds_unique hfinite
    (hDiffLog.congr (fun n => (psi_grid_partial d hd n).symm))
  have hone : psiR 1 + Real.eulerMascheroniConstant = 0 := by
    have hz : HasSum (fun _ : ℕ => (0 : ℝ)) (psiR 1 + Real.eulerMascheroniConstant) := by
      convert psiR_hasSum (x := 1) one_pos using 1
      funext k
      rw [add_comm (k : ℝ), sub_self]
    rw [← hz.tsum_eq, tsum_zero]
  rw [sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlim
  linarith only [hlim, congrArg (fun z : ℝ => (d : ℝ) * z) hone]

/-- Complete interior Gauss grids reduce to a digamma value at one and an integer logarithm. -/
theorem psi_complete_grid (d : ℕ) (hd : 0 < d) :
    (∑ j ∈ range (d - 1), psiR (((j : ℝ) + 1) / d)) =
      ((d - 1 : ℕ) : ℝ) * psiR 1 - (d : ℝ) * Real.log d := by
  have hN : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have h := psi_grid_full d hd
  rw [← hN, sum_range_succ] at h
  rw [hN] at h
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hN
  rw [hcast, div_self (Nat.cast_pos.mpr hd).ne'] at h
  linarith only [h, congrArg (fun z : ℝ => z * psiR 1) hcast]


private abbrev PsiAtom := ℚ × ℚ

private def takePsiAtom (atom : PsiAtom) : List PsiAtom → Option (List PsiAtom)
  | [] => none
  | x :: xs => if x = atom then some xs else (takePsiAtom atom xs).map (x :: ·)

private def takePsiGrid : List PsiAtom → List PsiAtom → Option (List PsiAtom)
  | [], xs => some xs
  | atom :: atoms, xs => (takePsiAtom atom xs).bind (takePsiGrid atoms)

private theorem takePsiAtom_perm (atom : PsiAtom) {xs rest : List PsiAtom}
    (h : takePsiAtom atom xs = some rest) : xs.Perm (atom :: rest) := by
  induction xs generalizing rest with
  | nil => simp [takePsiAtom] at h
  | cons x xs ih =>
    by_cases he : x = atom
    · simp only [takePsiAtom, he, ite_true, Option.some.injEq] at h
      subst x
      subst rest
      exact List.Perm.refl _
    · cases hm : takePsiAtom atom xs with
      | none => simp [takePsiAtom, he, hm] at h
      | some tail =>
        simp only [takePsiAtom, he, ite_false, hm, Option.map_some, Option.some.injEq] at h
        subst rest
        exact ((ih hm).cons x).trans (List.Perm.swap atom x tail)

private theorem takePsiGrid_perm {atoms xs rest : List PsiAtom}
    (h : takePsiGrid atoms xs = some rest) : xs.Perm (atoms ++ rest) := by
  induction atoms generalizing xs rest with
  | nil =>
    simp only [takePsiGrid, Option.some.injEq] at h
    subst rest
    simp
  | cons atom atoms ih =>
    cases ha : takePsiAtom atom xs with
    | none => simp [takePsiGrid, ha] at h
    | some remaining =>
      simp [takePsiGrid, ha] at h
      exact (takePsiAtom_perm atom ha).trans ((ih h).cons atom)

private def psiGrid (d : ℕ) (c : ℚ) : List PsiAtom :=
  (List.range (d - 1)).map (fun j : ℕ => (((j : ℚ) + 1) / d, c))

private theorem psiGrid_eval (d : ℕ) (c : ℚ) (hd : 0 < d) :
    evalTerms (fun q : ℚ => psiR (q : ℝ)) (psiGrid d c) =
      ((c * (d - 1 : ℕ) : ℚ) : ℝ) * psiR 1 +
        ((-c * (d : ℚ) : ℚ) : ℝ) * Real.log d := by
  have h (n : ℕ) :
      evalTerms (fun q : ℚ => psiR (q : ℝ))
        ((List.range n).map (fun j : ℕ => (((j : ℚ) + 1) / d, c))) =
      (c : ℝ) * ∑ j ∈ range n, psiR (((j : ℝ) + 1) / d) := by
    induction n with
    | zero => simp [evalTerms]
    | succ n ih =>
      rw [List.range_succ, Finset.sum_range_succ]
      simp only [List.map_append, List.map_singleton, evalTerms, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast] at ih ⊢
      rw [ih, mul_add]
  rw [psiGrid, h, psi_complete_grid d hd]
  push_cast
  ring

private def collapsePsiGrid (e : ClosedExpr) (d : ℕ) : ClosedExpr :=
  if 1 < d ∧ d ≤ e.psi.length + 1 then
    match e.psi.find? (fun a => decide (a.1 = 1 / (d : ℚ))) with
    | none => e
    | some a =>
      match takePsiGrid (psiGrid d a.2) e.psi with
      | none => e
      | some rest =>
        { e with
          psi := (1, a.2 * (d - 1 : ℕ)) :: rest
          logs := (d, -a.2 * (d : ℚ)) :: e.logs }
  else e

private theorem collapsePsiGrid_eval (e : ClosedExpr) (d : ℕ) :
    (collapsePsiGrid e d).eval = e.eval := by
  classical
  unfold collapsePsiGrid
  split
  · rename_i hd
    split
    · rfl
    · rename_i atom _hfind
      split
      · rfl
      · rename_i rest hrest
        let f (q : ℚ) := psiR (q : ℝ)
        have hperm := takePsiGrid_perm hrest
        have he : evalTerms f e.psi = evalTerms f (psiGrid d atom.2) + evalTerms f rest := by
          have h := ((hperm.map (fun a : PsiAtom => (a.2 : ℝ) * f a.1)).sum_eq)
          simpa only [evalTerms, List.map_append, List.sum_append] using h
        have hgrid := psiGrid_eval d atom.2 (Nat.zero_lt_one.trans hd.1)
        change evalTerms f (psiGrid d atom.2) = _ at hgrid
        rw [hgrid] at he
        simp only [ClosedExpr.eval, evalTerms, List.map_cons, List.sum_cons, Rat.cast_one] at he ⊢
        linarith only [he]
  · rfl

private theorem collapsePsiGrid_wf (e : ClosedExpr) (d : ℕ) (hwf : e.WF) :
    (collapsePsiGrid e d).WF := by
  classical
  unfold collapsePsiGrid
  split
  · rename_i hd
    split
    · exact hwf
    · rename_i atom _hfind
      split
      · exact hwf
      · rename_i rest hrest
        have hp := takePsiGrid_perm hrest
        refine ⟨?_, ?_, hwf.2.2.1, hwf.2.2.2⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Nat.zero_lt_one.trans hd.1
          · exact hwf.1 a ha
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · norm_num
          · exact hwf.2.1 a (hp.mem_iff.mpr (List.mem_append_right _ ha))
  · exact hwf

/-- Compress complete rational digamma grids without changing the expression's value. -/
def ClosedExpr.collapseDigammaGrids (e : ClosedExpr) : ClosedExpr :=
  let ds := (e.psi.filterMap fun a =>
    if a.1.num = 1 ∧ 1 < a.1.den then some a.1.den else none).eraseDups
  (ds.foldl collapsePsiGrid e).norm

theorem ClosedExpr.eval_collapseDigammaGrids (e : ClosedExpr) :
    e.collapseDigammaGrids.eval = e.eval := by
  have h (ds : List ℕ) (f : ClosedExpr) : (ds.foldl collapsePsiGrid f).eval = f.eval := by
    induction ds generalizing f with
    | nil => rfl
    | cons d ds ih => exact (ih (collapsePsiGrid f d)).trans (collapsePsiGrid_eval f d)
  unfold ClosedExpr.collapseDigammaGrids
  rw [ClosedExpr.eval_norm, h]

theorem ClosedExpr.collapseDigammaGrids_wf {e : ClosedExpr} (he : e.WF) :
    e.collapseDigammaGrids.WF := by
  have h (ds : List ℕ) (f : ClosedExpr) (hf : f.WF) : (ds.foldl collapsePsiGrid f).WF := by
    induction ds generalizing f with
    | nil => exact hf
    | cons d ds ih => exact ih (collapsePsiGrid f d) (collapsePsiGrid_wf f d hf)
  exact ClosedExpr.norm_wf (h _ e he)

end CatalanCore.Uniform.Content.Generic.UR
