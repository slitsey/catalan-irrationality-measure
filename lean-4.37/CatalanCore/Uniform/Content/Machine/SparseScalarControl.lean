module

import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCoreCorrectness
import all CatalanCore.Uniform.Content.Machine.SparseChartCorrectness

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity MeasureTheory Set Filter
namespace GExpr.ScalarControl

/- The scalar callback owns only the control/maximum spine. The counted additive
   block and the I/F singleton-bound bodies use the existing chart compiler.
   In particular no counted contribution is lowered separately per max candidate. -/
private def commonAffine? (env : List ℤ) : GExpr → GExpr → Option Form
  | .affine a b _, .affine c d _ =>
      if a.eval env=c.eval env ∧ b.eval env=d.eval env then
        some ⟨a.eval env,b.eval env⟩ else none
  | _, _ => none

private theorem commonAffine?_sound (env : List ℤ) (A B : GExpr) (f : Form)
    (h : commonAffine? env A B=some f) :
    ∀ x : ℝ, formValue f x=A.contAt env x ∧ formValue f x=B.contAt env x := by
  cases A <;> cases B <;> simp only [commonAffine?,reduceCtorEq] at h
  rename_i a b ao c d bo
  split at h
  · rename_i he
    cases Option.some.inj h
    intro x
    simp [formValue,GExpr.contAt,he.1,he.2]
  · contradiction

/- E's debit/debit guard is erased by its evaluated affine forms. Otherwise
   guards retain their actual live domains: an inactive I/F floor is not expanded
   over the entire outer domain. Every recursive call is on a strict child. -/
private def compileAt (skip : Bool) (env : List ℤ) (lo hi : ℚ) (E : GExpr) :
    List (HeadCompile.Run Form) :=
  match E with
  | .max A B => HeadCompile.extrema false
      (compileAt false env lo hi A) (compileAt false env lo hi B)
  | .min A B => HeadCompile.extrema true
      (compileAt false env lo hi A) (compileAt false env lo hi B)
  | .choose g A B =>
      match commonAffine? env A B with
      | some f => HeadCompile.single lo hi f
      | none => (HeadCompile.Kernel.guardRuns env lo hi g).flatMap fun p =>
          if p.value then compileAt false env p.lower p.upper A
          else compileAt false env p.lower p.upper B
  | _ => GExpr.ChartCompile.compileAt skip env lo hi E
termination_by structural E -- kernel-ok: structural recursion on the scalar control syntax

private theorem compileAt_correct (E : GExpr) (skip : Bool) (env : List ℤ)
    (lo hi : ℚ) (hlo : 0<lo) :
    GExpr.ChartCompile.Correct E env lo hi (compileAt skip env lo hi E) := by
  classical
  induction E generalizing skip env lo hi with
  | max A B hA hB =>
    exact GExpr.ChartCompile.extrema_correct false A B env lo hi _ _
      (hA false env lo hi hlo) (hB false env lo hi hlo)
  | min A B hA hB =>
    exact GExpr.ChartCompile.extrema_correct true A B env lo hi _ _
      (hA false env lo hi hlo) (hB false env lo hi hlo)
  | choose g A B hA hB =>
    rw [compileAt]
    cases hc : commonAffine? env A B with
    | some f =>
      refine ⟨HeadCompile.single_partition lo hi f,Filter.Eventually.of_forall ?_⟩
      intro x r hr hx
      rw [HeadCompile.single_value lo hi f r hr]
      have hs := commonAffine?_sound env A B f hc x
      change formValue f x=(if g.cont env x then A.contAt env x else B.contAt env x)
      split
      · exact hs.1
      · exact hs.2
    | none =>
      apply GExpr.ChartCompile.choose_correct g A B env lo hi hlo
      intro p hp
      have hpl : 0<p.lower := hlo.trans_le
        ((GExpr.ChartCompile.guard_partition env lo hi g hlo).bounds p hp).1
      cases hv : p.value with
      | false => simpa only [hv,Bool.false_eq_true,ite_false] using hB false env p.lower p.upper hpl
      | true => simpa only [hv,ite_true] using hA false env p.lower p.upper hpl
  | affine a b off => exact GExpr.ChartCompile.compileAt_correct _ skip env lo hi hlo
  | integer a => exact GExpr.ChartCompile.compileAt_correct _ skip env lo hi hlo
  | add A B hA hB => exact GExpr.ChartCompile.compileAt_correct _ skip env lo hi hlo
  | scale c A hA => exact GExpr.ChartCompile.compileAt_correct _ skip env lo hi hlo
  | indexScale c A hA => exact GExpr.ChartCompile.compileAt_correct _ skip env lo hi hlo
  | sum l u body ih => exact GExpr.ChartCompile.compileAt_correct _ skip env lo hi hlo
  | labels order body ih => exact GExpr.ChartCompile.compileAt_correct _ skip env lo hi hlo
  | residue a => exact GExpr.ChartCompile.compileAt_correct _ skip env lo hi hlo

#print axioms compileAt_correct

end GExpr.ScalarControl
end CatalanCore.Uniform.Content.Generic.UR
