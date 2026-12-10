module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticRootMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootStrict

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem integer_weighted_correction_bound (S r b c d e E : ℕ)
    (hS : 0<S) (hr : 0<r) (hE : 0<E)
    (hc : E*(b*r^3+c*r^2+d*r+e)≤S*r^4) :
    ((b : ℝ)/(S : ℝ))*(1/(r : ℝ))+((c : ℝ)/(S : ℝ))*(1/(r : ℝ))^2+
      ((d : ℝ)/(S : ℝ))*(1/(r : ℝ))^3+((e : ℝ)/(S : ℝ))*(1/(r : ℝ))^4≤1/(E : ℝ) := by
  have hs : (0 : ℝ)<(S : ℝ) := by exact_mod_cast hS
  have hrr : (0 : ℝ)<(r : ℝ) := by exact_mod_cast hr
  have he : (0 : ℝ)<(E : ℝ) := by exact_mod_cast hE
  have hh : (E : ℝ)*((b : ℝ)*(r : ℝ)^3+(c : ℝ)*(r : ℝ)^2+(d : ℝ)*(r : ℝ)+(e : ℝ))≤
      (S : ℝ)*(r : ℝ)^4 := by exact_mod_cast hc
  have heq : ((b : ℝ)/(S : ℝ))*(1/(r : ℝ))+((c : ℝ)/(S : ℝ))*(1/(r : ℝ))^2+
      ((d : ℝ)/(S : ℝ))*(1/(r : ℝ))^3+((e : ℝ)/(S : ℝ))*(1/(r : ℝ))^4 =
      ((b : ℝ)*(r : ℝ)^3+(c : ℝ)*(r : ℝ)^2+(d : ℝ)*(r : ℝ)+(e : ℝ))/((S : ℝ)*(r : ℝ)^4) := by
    field_simp
    <;> ring
  rw [heq]
  apply (div_le_iff₀ (mul_pos hs (pow_pos hrr _))).mpr
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ he).mpr
  simpa only [mul_comm] using hh

#print axioms integer_weighted_correction_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
