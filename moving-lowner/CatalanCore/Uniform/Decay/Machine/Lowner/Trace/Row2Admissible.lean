module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Mark

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Complex Polynomial

/-- The algebraic factorization fixes the square of the marked tip value. -/
theorem numerator_tip_sq (v : Numbers.Values) (hv : Numbers.AlgebraicN1 v) :
    (CoverAux.eval (coverData v).N ((v.xi : ℂ) + (v.eta : ℂ) * I)) ^ 2 =
      ((coverData v).piValue I) ^ 2 := by
  let a : ℂ := (v.xi : ℂ) + (v.eta : ℂ) * I
  have hz : (coverData v).z I = a := by simp [CoverAux.Data.z, coverData, a]
  have hq : CoverAux.eval (coverData v).Q a = 0 := by
    simp [CoverAux.Data.Q, CoverAux.eval, coverData, a, mul_pow]
  have hh := congrArg (fun p : Polynomial ℝ => CoverAux.eval p a) (coverData_characteristic v hv)
  have heval : (CoverAux.eval (coverData v).N a) ^ 2 - CoverAux.eval (coverData v).E a =
      (CoverAux.eval (C (coverData v).A) a) * (CoverAux.eval (coverData v).H a) ^ 2 *
      CoverAux.eval (coverData v).Q a * CoverAux.eval (CoverAux.branches (coverData v).roots) a := by
    simpa [CoverAux.eval] using hh
  rw [hq, mul_zero, zero_mul] at heval
  have hs : (CoverAux.eval (coverData v).N a) ^ 2 = CoverAux.eval (coverData v).E a := sub_eq_zero.mp heval
  have hp : ((coverData v).piValue I) ^ 2 = CoverAux.eval (coverData v).E a := by
    simpa only [hz] using (coverData v).piValue_sq I
  exact hs.trans hp.symm

/-- The strict real signs select N/Pi=+1, excluding the other algebraic mark. -/
theorem tip_mark (v : Numbers.Values) (hv : Numbers.AlgebraicN1 v) (hbox : Numbers.Box v) :
    CoverAux.eval (coverData v).N ((v.xi : ℂ) + (v.eta : ℂ) * I) = (coverData v).piValue I := by
  let n := CoverAux.eval (coverData v).N ((v.xi : ℂ) + (v.eta : ℂ) * I)
  let p := (coverData v).piValue I
  have hs : n ^ 2 = p ^ 2 := numerator_tip_sq v hv
  have hf : (n - p) * (n + p) = 0 := by
    calc
      _ = n ^ 2 - p ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hs
  rcases mul_eq_zero.mp hf with h | h
  · exact sub_eq_zero.mp h
  · have hn : n.re < 0 := numerator_tip_re_neg v hbox
    have hp : p.re < 0 := piValue_tip_re_neg v hbox
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at hr
    linarith

/-- Row 2's certified algebraic coordinates supply Cover's full admissibility. -/
theorem coverData_admissible (v : Numbers.Values) (hv : Numbers.AlgebraicN1 v)
    (hbox : Numbers.Box v) : (coverData v).Admissible := by
  refine ⟨hv.eta_pos, hv.A_pos, coverData_characteristic v hv, ?_, tip_mark v hv hbox⟩
  simp [coverData, CoverAux.eval]

#print axioms tip_mark
#print axioms coverData_admissible

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

