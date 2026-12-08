module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Defs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Defs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple

noncomputable def numerator (p : Parameters) (u : ℝ) : Polynomial ℝ :=
  -X^4+C (p.k:ℝ)*X^3+C (p.b:ℝ)*X^2+C (p.d:ℝ)*X+C u
noncomputable def energy (p : Parameters) : Polynomial ℝ :=
  (X^2*(X+C (p.g:ℝ)))^2*((X-1)*(X-C (p.e:ℝ)))
noncomputable def coverData (p : Parameters) (v : Coordinates) (ε : ℝ) : CoverAux.Data where
  ξ := v.xi
  η := v.eta
  A := v.A
  e := p.e
  heads := [(0,1),(-(p.g:ℝ),1)]
  roots := [v.s,v.s]
  N := C ε*numerator p v.v
  H := C ε

 theorem g_positive (p : Parameters) : (0:ℝ)<p.g := by exact_mod_cast p.g_pos
 theorem e_gt_one (p : Parameters) : (1:ℝ)<p.e := by
  have hc : (0:ℝ)<p.c := by exact_mod_cast p.c_pos
  unfold Parameters.e
  push_cast
  linarith
 theorem charges_weight (p : Parameters) : (p.charges.map Prod.snd).sum = -2 := by
  norm_num [Parameters.charges]
 theorem coverData_P (p : Parameters) (v : Coordinates) (ε : ℝ) :
    (coverData p v ε).P=X^2*(X+C (p.g:ℝ)) := by
  simp [coverData,CoverAux.Data.P,CoverAux.poles]
  ring
 theorem coverData_E (p : Parameters) (v : Coordinates) (ε : ℝ) :
    (coverData p v ε).E=energy p := by
  rw [CoverAux.Data.E,coverData_P]
  simp only [coverData,energy,map_one]
  ring
 theorem factor_polynomial (p : Parameters) (v : Coordinates) (hv : Shape p v) :
    numerator p v.v^2-energy p=C v.A*(X-C v.s)^2*((X-C v.xi)^2+C (v.eta^2)) := by
  apply Polynomial.funext
  intro z
  simpa [numerator,energy,Parameters.N,Parameters.n0,Parameters.P,Parameters.q] using hv.factor z

#print axioms factor_polynomial
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
