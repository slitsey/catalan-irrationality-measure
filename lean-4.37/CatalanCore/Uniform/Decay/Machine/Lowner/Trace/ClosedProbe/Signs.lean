module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.BoundaryNorm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.RealAlgebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.QuadraticSigns
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Monotone
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Complex Set

 theorem realY_square (p : Parameters) (v : Coordinates) (hv : Shape p v) (t : ℝ) :
    realY p v t ^ 2 = p.N v.v t ^ 2-(p.P t^2*p.q t) := by
  rw [realY,mul_pow,mul_pow,Real.sq_sqrt hv.A_pos.le,Primitive.R_square]
  exact (hv.factor t).symm

 theorem phase_real_pos (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {t : ℝ} (hts : t < v.s) (ht : ∀ q ∈ p.charges, t ≠ q.1) :
    0 < (phase v.xi v.eta p.charges (Primitive.w v.xi v.eta t:ℂ)).re := by
  have hy : realY p v t < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hv.A_pos) (sub_neg.mpr hts))
    (Primitive.R_positive v.xi v.eta t hv.eta_pos)
  have hs := realY_square p v hv t
  have he : p.N v.v t^2-realY p v t^2 ≠ 0 := by
    rw [show p.N v.v t^2-realY p v t^2=(p.P t^2*p.q t) by linarith]
    exact energy_ne_zero p v ht
  have h := one_lt_quadratic_ratio (numerator_negative p v hv hRight t) hy he
  have hm := phase_norm_real p v hv hRight ht
  rw [show (p.P t^2*p.q t) = p.N v.v t^2-realY p v t^2 by linarith] at hm
  rw [←hm,Complex.norm_exp] at h
  have hp : 1 < Real.exp (phase v.xi v.eta p.charges (Primitive.w v.xi v.eta t:ℂ)).re := by
    nlinarith [Real.exp_pos (phase v.xi v.eta p.charges (Primitive.w v.xi v.eta t:ℂ)).re]
  exact Real.exp_lt_exp.mp (by simpa using hp)

 theorem phase_real_neg (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {t : ℝ} (hts : v.s < t) (ht : ∀ q ∈ p.charges, t ≠ q.1) :
    (phase v.xi v.eta p.charges (Primitive.w v.xi v.eta t:ℂ)).re < 0 := by
  have hy : 0 < realY p v t := mul_pos
    (mul_pos (Real.sqrt_pos.mpr hv.A_pos) (sub_pos.mpr hts))
    (Primitive.R_positive v.xi v.eta t hv.eta_pos)
  have hs := realY_square p v hv t
  have he : p.N v.v t^2-realY p v t^2 ≠ 0 := by
    rw [show p.N v.v t^2-realY p v t^2=(p.P t^2*p.q t) by linarith]
    exact energy_ne_zero p v ht
  have h := quadratic_ratio_lt_one (numerator_negative p v hv hRight t) hy he
  have hm := phase_norm_real p v hv hRight ht
  rw [show (p.P t^2*p.q t) = p.N v.v t^2-realY p v t^2 by linarith] at hm
  rw [←hm,Complex.norm_exp] at h
  have hp : Real.exp (phase v.xi v.eta p.charges (Primitive.w v.xi v.eta t:ℂ)).re < 1 := by
    nlinarith [Real.exp_pos (phase v.xi v.eta p.charges (Primitive.w v.xi v.eta t:ℂ)).re]
  exact Real.exp_lt_exp.mp (by simpa using hp)

 theorem U_deriv_pos (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {t : ℝ} (hts : t < v.s) (ht : ∀ q ∈ p.charges, t ≠ q.1) :
    0 < deriv (Primitive.U v.xi v.eta p.charges) t := by
  rw [←phase_real_re_eq_U_deriv v.xi v.eta p.charges t hv.eta_pos (radical_balance p v hv hRight) ht]
  exact phase_real_pos p v hv hRight hts ht

 theorem U_deriv_neg (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {t : ℝ} (hts : v.s < t) (ht : ∀ q ∈ p.charges, t ≠ q.1) :
    deriv (Primitive.U v.xi v.eta p.charges) t < 0 := by
  rw [←phase_real_re_eq_U_deriv v.xi v.eta p.charges t hv.eta_pos (radical_balance p v hv hRight) ht]
  exact phase_real_neg p v hv hRight hts ht

#print axioms U_deriv_pos
#print axioms U_deriv_neg
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe

