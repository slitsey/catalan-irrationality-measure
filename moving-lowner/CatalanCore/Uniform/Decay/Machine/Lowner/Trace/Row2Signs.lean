module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2BoundaryNorm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2NumeratorSigns
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.QuadraticSigns
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Monotone
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Complex Set

 theorem realY_square (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v) (t : ℝ) :
    realY v t ^ 2 = Numbers.n v.v t ^ 2-Numbers.E t := by
  rw [realY,mul_pow,mul_pow,Real.sq_sqrt hn.A_pos.le,Primitive.R_square]
  exact (characteristic_eval v hn t).symm

 theorem phase_real_pos (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {t : ℝ} (hts : t < v.s) (ht : ∀ q ∈ charges, t ≠ q.1) :
    0 < (phase v.xi v.eta charges (Primitive.w v.xi v.eta t:ℂ)).re := by
  have hy : realY v t < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hn.A_pos) (sub_neg.mpr hts))
    (Primitive.R_positive v.xi v.eta t hn.eta_pos)
  have hs := realY_square v hn t
  have he : Numbers.n v.v t^2-realY v t^2 ≠ 0 := by
    rw [show Numbers.n v.v t^2-realY v t^2=Numbers.E t by linarith]
    exact energy_ne_zero v ht
  have h := one_lt_quadratic_ratio (numerator_negative v hn hb t) hy he
  have hm := phase_norm_real v hn hb ht
  rw [show Numbers.E t = Numbers.n v.v t^2-realY v t^2 by linarith] at hm
  rw [←hm,Complex.norm_exp] at h
  have hp : 1 < Real.exp (phase v.xi v.eta charges (Primitive.w v.xi v.eta t:ℂ)).re := by
    nlinarith [Real.exp_pos (phase v.xi v.eta charges (Primitive.w v.xi v.eta t:ℂ)).re]
  exact Real.exp_lt_exp.mp (by simpa using hp)

 theorem phase_real_neg (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {t : ℝ} (hts : v.s < t) (ht : ∀ q ∈ charges, t ≠ q.1) :
    (phase v.xi v.eta charges (Primitive.w v.xi v.eta t:ℂ)).re < 0 := by
  have hy : 0 < realY v t := mul_pos
    (mul_pos (Real.sqrt_pos.mpr hn.A_pos) (sub_pos.mpr hts))
    (Primitive.R_positive v.xi v.eta t hn.eta_pos)
  have hs := realY_square v hn t
  have he : Numbers.n v.v t^2-realY v t^2 ≠ 0 := by
    rw [show Numbers.n v.v t^2-realY v t^2=Numbers.E t by linarith]
    exact energy_ne_zero v ht
  have h := quadratic_ratio_lt_one (numerator_negative v hn hb t) hy he
  have hm := phase_norm_real v hn hb ht
  rw [show Numbers.E t = Numbers.n v.v t^2-realY v t^2 by linarith] at hm
  rw [←hm,Complex.norm_exp] at h
  have hp : Real.exp (phase v.xi v.eta charges (Primitive.w v.xi v.eta t:ℂ)).re < 1 := by
    nlinarith [Real.exp_pos (phase v.xi v.eta charges (Primitive.w v.xi v.eta t:ℂ)).re]
  exact Real.exp_lt_exp.mp (by simpa using hp)

 theorem U_deriv_pos (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {t : ℝ} (hts : t < v.s) (ht : ∀ q ∈ charges, t ≠ q.1) :
    0 < deriv (Primitive.U v.xi v.eta charges) t := by
  rw [←phase_real_re_eq_U_deriv v.xi v.eta charges t hn.eta_pos (radical_balance v hn hb) ht]
  exact phase_real_pos v hn hb hts ht

 theorem U_deriv_neg (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {t : ℝ} (hts : v.s < t) (ht : ∀ q ∈ charges, t ≠ q.1) :
    deriv (Primitive.U v.xi v.eta charges) t < 0 := by
  rw [←phase_real_re_eq_U_deriv v.xi v.eta charges t hn.eta_pos (radical_balance v hn hb) ht]
  exact phase_real_neg v hn hb hts ht

#print axioms U_deriv_pos
#print axioms U_deriv_neg
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
