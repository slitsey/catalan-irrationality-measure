module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityLeafError

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity

/-- An internal induction invariant, to be derived from zero ties and guard margins.
It is not WF data and is not a hypothesis of any final generic-B conclusion. -/
noncomputable def GExpr.TraceAligned (env : List ℤ) (n p : ℕ) (x : ℝ) : GExpr → Prop
  | .affine _ _ _ => True
  | .integer a => a.disc env n p = a.cont env x
  | .add a b => a.TraceAligned env n p x ∧ b.TraceAligned env n p x
  | .scale _ a => a.TraceAligned env n p x
  | .indexScale _ a => a.TraceAligned env n p x
  | .choose g a b => by
      classical
      exact (if g.disc env n p then a.TraceAligned env n p x else b.TraceAligned env n p x) ∧
        ((if g.disc env n p then a.contAt env x else b.contAt env x) =
          if g.cont env x then a.contAt env x else b.contAt env x)
  | .min a b => a.TraceAligned env n p x ∧ b.TraceAligned env n p x
  | .max a b => a.TraceAligned env n p x ∧ b.TraceAligned env n p x
  | .sum lo hi body => lo.disc env n p = lo.cont env x ∧ hi.disc env n p = hi.cont env x ∧
      ∀ i ∈ GExpr.indices (lo.cont env x) (hi.cont env x), body.TraceAligned (i :: env) n p x
  | .labels order body => ∀ i ∈ order, body.TraceAligned (i :: env) n p x
  | .residue a => ⌊a.disc env n p⌋ = ⌊a.cont env x⌋

/-- The structural unscaled leaf-error budget at frozen continuum indices. -/
noncomputable def GExpr.errorBudget (env : List ℤ) (x : ℝ) : GExpr → ℝ
  | .affine _ _ offset => |(offset.eval env : ℝ)|
  | .integer _ => 0
  | .add a b => a.errorBudget env x + b.errorBudget env x
  | .scale c a => |(c : ℝ)| * a.errorBudget env x
  | .indexScale c a => |(c.eval env : ℝ)| * a.errorBudget env x
  | .choose _ a b => Max.max (a.errorBudget env x) (b.errorBudget env x)
  | .min a b => Max.max (a.errorBudget env x) (b.errorBudget env x)
  | .max a b => Max.max (a.errorBudget env x) (b.errorBudget env x)
  | .sum lo hi body =>
      ((GExpr.indices (lo.cont env x) (hi.cont env x)).map fun i => body.errorBudget (i :: env) x).sum
  | .labels order body => (order.map fun i => body.errorBudget (i :: env) x).sum
  | .residue a => |(a.offset.eval env : ℝ)|

theorem GExpr.errorBudget_nonneg (E : GExpr) (env : List ℤ) (x : ℝ) :
    0 ≤ E.errorBudget env x := by
  induction E generalizing env with
  | affine a b offset => exact abs_nonneg _
  | integer a => exact le_rfl
  | add a b iha ihb => exact add_nonneg (iha env) (ihb env)
  | scale c a ih => exact mul_nonneg (abs_nonneg _) (ih env)
  | indexScale c a ih => exact mul_nonneg (abs_nonneg _) (ih env)
  | choose g a b iha ihb => exact (iha env).trans (le_max_left _ _)
  | min a b iha ihb => exact (iha env).trans (le_max_left _ _)
  | max a b iha ihb => exact (iha env).trans (le_max_left _ _)
  | sum lo hi body ih =>
      apply List.sum_nonneg
      intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact ih (i :: env)
  | labels order body ih =>
      apply List.sum_nonneg
      intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact ih (i :: env)
  | residue a => exact abs_nonneg _

/-- Structural error propagation once the frozen integer choices are aligned.
The final sparse theorem must derive this invariant; consumers never supply it. -/
theorem GExpr.trace_error (E : GExpr) (env : List ℤ) (n p : ℕ)
    (hn : 0 < n) (hp : 0 < p)
    (hA : E.TraceAligned env n p ((p : ℝ) / n)) :
    |E.discAt env n p - (n : ℝ) * E.contAt env ((p : ℝ) / n)| ≤
      E.errorBudget env ((p : ℝ) / n) := by
  classical
  induction E generalizing env with
  | affine a b offset =>
      rw [GExpr.affine_error a b offset env n p hn]
      exact le_rfl
  | integer a =>
      rw [GExpr.integer_error a env n p hA]
      simp [GExpr.errorBudget]
  | add a b iha ihb =>
      obtain ⟨ha, hb⟩ := hA
      have hh := error_add (iha env ha) (ihb env hb)
      dsimp only [GExpr.discAt, GExpr.contAt, GExpr.errorBudget]
      convert hh using 1 <;> congr 1 <;> ring
  | scale c a ih =>
      have hh := error_scale (s := (c : ℝ)) (ih env hA)
      dsimp only [GExpr.discAt, GExpr.contAt, GExpr.errorBudget]
      convert hh using 1 <;> congr 1 <;> ring
  | indexScale c a ih =>
      have hh := error_scale (s := (c.eval env : ℝ)) (ih env hA)
      dsimp only [GExpr.discAt, GExpr.contAt, GExpr.errorBudget]
      convert hh using 1 <;> congr 1 <;> ring
  | choose g a b iha ihb =>
      obtain ⟨hsub, hlead⟩ := hA
      dsimp only [GExpr.discAt, GExpr.contAt, GExpr.errorBudget]
      by_cases hg : g.disc env n p
      · simp only [if_pos hg] at hsub hlead ⊢
        rw [← hlead]
        exact (iha env hsub).trans (le_max_left _ _)
      · simp only [if_neg hg] at hsub hlead ⊢
        rw [← hlead]
        exact (ihb env hsub).trans (le_max_right _ _)
  | min a b iha ihb =>
      obtain ⟨ha, hb⟩ := hA
      dsimp only [GExpr.discAt, GExpr.contAt, GExpr.errorBudget]
      rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
      exact error_min (iha env ha) (ihb env hb)
  | max a b iha ihb =>
      obtain ⟨ha, hb⟩ := hA
      dsimp only [GExpr.discAt, GExpr.contAt, GExpr.errorBudget]
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]
      exact error_max (iha env ha) (ihb env hb)
  | sum lo hi body ih =>
      obtain ⟨hlo, hhi, hbody⟩ := hA
      have hh := error_list_sum (GExpr.indices (lo.cont env ((p : ℝ) / n))
        (hi.cont env ((p : ℝ) / n)))
        (fun i => body.discAt (i :: env) n p)
        (fun i => (n : ℝ) * body.contAt (i :: env) ((p : ℝ) / n))
        (fun i => body.errorBudget (i :: env) ((p : ℝ) / n))
        (fun i hi => ih (i :: env) (hbody i hi))
      simpa only [GExpr.discAt, GExpr.contAt, GExpr.errorBudget,
        hlo, hhi, List.sum_map_mul_left] using hh
  | labels order body ih =>
      have hh := error_list_sum order (fun i => body.discAt (i :: env) n p)
        (fun i => (n : ℝ) * body.contAt (i :: env) ((p : ℝ) / n))
        (fun i => body.errorBudget (i :: env) ((p : ℝ) / n))
        (fun i hi => ih (i :: env) (hA i hi))
      simpa only [GExpr.discAt, GExpr.contAt, GExpr.errorBudget,
        List.sum_map_mul_left] using hh
  | residue a =>
      rw [GExpr.residue_error a env n p hn hp hA]
      exact le_rfl

#print axioms GExpr.trace_error

end CatalanCore.Uniform.Content.Generic.UR
