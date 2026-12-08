module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Defs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Complex Polynomial

 theorem coverData_characteristic (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (ε : ℝ) (hε : ε^2=1) :
    (coverData p v ε).N^2-(coverData p v ε).E =
      C (coverData p v ε).A*(coverData p v ε).H^2*(coverData p v ε).Q*
        CoverAux.branches (coverData p v ε).roots := by
  have hc : (C ε:Polynomial ℝ)^2=1 := by rw [←map_pow,hε,map_one]
  rw [coverData_E]
  change (C ε*numerator p v.v)^2-energy p =
    C v.A*(C ε)^2*((X-C v.xi)^2+C (v.eta^2))*((X-C v.s)*((X-C v.s)*1))
  rw [mul_pow,hc,one_mul,factor_polynomial p v hv]
  ring

 theorem piValue_independent (p : Parameters) (v : Coordinates) (ε : ℝ) (w : ℂ) :
    (coverData p v ε).piValue w=(coverData p v 1).piValue w := rfl

 theorem numerator_tip_sq (p : Parameters) (v : Coordinates) (hv : Shape p v) :
    (CoverAux.eval (numerator p v.v) ((v.xi:ℂ)+(v.eta:ℂ)*I))^2=
      ((coverData p v 1).piValue I)^2 := by
  let d := coverData p v 1
  let a : ℂ := (v.xi:ℂ)+(v.eta:ℂ)*I
  have hz : d.z I=a := by simp [d,CoverAux.Data.z,coverData,a]
  have hq : CoverAux.eval d.Q a=0 := by simp [d,CoverAux.Data.Q,CoverAux.eval,coverData,a,mul_pow]
  have hh := congrArg (fun q : Polynomial ℝ => CoverAux.eval q a)
    (coverData_characteristic p v hv 1 (by norm_num))
  have heval : CoverAux.eval d.N a^2-CoverAux.eval d.E a =
      CoverAux.eval (C d.A) a*CoverAux.eval d.H a^2*CoverAux.eval d.Q a*
        CoverAux.eval (CoverAux.branches d.roots) a := by simpa [CoverAux.eval] using hh
  rw [hq,mul_zero,zero_mul] at heval
  have hs : CoverAux.eval d.N a^2=CoverAux.eval d.E a := sub_eq_zero.mp heval
  have hp : d.piValue I^2=CoverAux.eval d.E a := by simpa only [hz] using d.piValue_sq I
  have h := hs.trans hp.symm
  simpa only [d,coverData,CoverAux.eval_mul,CoverAux.eval_C,Complex.ofReal_one,one_mul] using h

 theorem admissible_of_mark (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (ε : ℝ) (hε : ε^2=1)
    (hmark : CoverAux.eval (coverData p v ε).N ((v.xi:ℂ)+(v.eta:ℂ)*I)=(coverData p v ε).piValue I) :
    (coverData p v ε).Admissible := by
  have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  refine ⟨hv.eta_pos,hv.A_pos,coverData_characteristic p v hv ε hε,?_,hmark⟩
  simpa only [coverData,CoverAux.eval_C] using Complex.ofReal_ne_zero.mpr hε0

/-- Simultaneously changing N and H by a common sign always gives Cover's
mark. Its logarithmic differential and all real norm signs are unchanged. -/
 theorem exists_admissible (p : Parameters) (v : Coordinates) (hv : Shape p v) :
    ∃ ε : ℝ, ε^2=1 ∧ (coverData p v ε).Admissible := by
  let n := CoverAux.eval (numerator p v.v) ((v.xi:ℂ)+(v.eta:ℂ)*I)
  let q := (coverData p v 1).piValue I
  have hs : n^2=q^2 := numerator_tip_sq p v hv
  have hh : (n-q)*(n+q)=0 := by linear_combination hs
  rcases mul_eq_zero.mp hh with h|h
  · refine ⟨1,by norm_num,admissible_of_mark p v hv 1 (by norm_num) ?_⟩
    change CoverAux.eval (C (1:ℝ)*numerator p v.v) ((v.xi:ℂ)+(v.eta:ℂ)*I)=q
    simp only [CoverAux.eval_mul,CoverAux.eval_C,Complex.ofReal_one,one_mul]
    exact sub_eq_zero.mp h
  · refine ⟨-1,by norm_num,admissible_of_mark p v hv (-1) (by norm_num) ?_⟩
    rw [piValue_independent]
    change CoverAux.eval (C (-1)*numerator p v.v) ((v.xi:ℂ)+(v.eta:ℂ)*I)=q
    simp only [CoverAux.eval_mul,CoverAux.eval_C,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
    have hn : n = -q := eq_neg_of_add_eq_zero_left h
    change -n=q
    rw [hn,neg_neg]

#print axioms exists_admissible
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe

