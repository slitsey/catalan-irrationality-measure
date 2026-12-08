module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Defs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Polynomial

noncomputable def differentialNumerator (p : Parameters) (u z : ℝ) : ℝ :=
  -p.N u (-(p.g:ℝ))*z*(z-1)*(z-p.e)-2*p.N u 0*(z+p.g)*(z-1)*(z-p.e)-
    (1/2:ℝ)*p.N u 1*z*(z+p.g)*(z-p.e)-(1/2:ℝ)*p.N u (p.e:ℝ)*z*(z+p.g)*(z-1)

 theorem differentialNumerator_balance (p : Parameters) (u z : ℝ) :
    2*z*p.P z*differentialNumerator p u z =
      2*(p.P z^2*p.q z)*p.np z-p.N u z*p.P z*p.B z := by
  unfold differentialNumerator Parameters.N Parameters.n0 Parameters.B Parameters.np Parameters.P Parameters.q Parameters.k Parameters.b Parameters.d Parameters.a Parameters.e
  push_cast
  ring

 theorem characteristic_derivative_at_s (p : Parameters) (v : Coordinates) (hv : Shape p v) :
    2*p.N v.v v.s*p.np v.s-p.P v.s*p.B v.s=0 := by
  have h := congrArg (fun q : Polynomial ℝ => q.derivative.eval v.s) (factor_polynomial p v hv)
  convert h using 1 <;>
    simp [numerator,energy,Parameters.N,Parameters.n0,Parameters.np,Parameters.P,Parameters.q,
      Parameters.B,Polynomial.derivative_mul,Polynomial.derivative_pow] <;> ring

 theorem differentialNumerator_s (p : Parameters) (v : Coordinates) (hv : Shape p v) :
    differentialNumerator p v.v v.s=0 := by
  have hs := hv.factor v.s
  simp only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,zero_mul] at hs
  have he : p.N v.v v.s^2=p.P v.s^2*p.q v.s := sub_eq_zero.mp hs
  have hd := characteristic_derivative_at_s p v hv
  have hz : 2*v.s*p.P v.s*differentialNumerator p v.v v.s=0 := by
    rw [differentialNumerator_balance,←he]
    linear_combination p.N v.v v.s*hd
  have hp : 0<p.P v.s := mul_pos (sq_pos_of_pos hv.s_pos) (add_pos hv.s_pos (g_positive p))
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (mul_pos (mul_pos (by norm_num) hv.s_pos) hp))

#print axioms differentialNumerator_s
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe

