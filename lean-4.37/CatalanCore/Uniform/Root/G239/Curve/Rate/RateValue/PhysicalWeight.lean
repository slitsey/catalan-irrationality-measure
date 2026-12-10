module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityPath

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

noncomputable def physicalWeight (h : ℝ) (p : ℕ) (s : ℝ) : ℂ :=
  -Complex.I*(h:ℂ)*(p:ℂ)*(s:ℂ)^(p-1)*(1-(s:ℂ))^(p-1)

 theorem infinityPathDerivative_mul_power (h : ℝ) (p : ℕ) (hp : 0<p)
    (s : ℝ) (hs : s≠0) :
    infinityPathDerivative h p s*(s:ℂ)^(2*p)=physicalWeight h p s := by
  have hsc : (s:ℂ)≠0 := by exact_mod_cast hs
  have he : (s:ℂ)^(2*p)=(s:ℂ)^(p-1)*(s:ℂ)^(p-1)*(s:ℂ)^2 := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  simp only [infinityPathDerivative,physicalWeight,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,div_pow]
  rw [he]
  field_simp [hsc]
  <;> ring

 theorem physicalWeight_continuous (h : ℝ) (p : ℕ) : Continuous (physicalWeight h p) := by
  unfold physicalWeight
  fun_prop

 theorem physicalWeight_norm_bound (h : ℝ) (hh : 0≤h) (p : ℕ)
    (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) :
    ‖physicalWeight h p s‖≤h*p/(4:ℝ)^(p-1) := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0≤1-s := by linarith [hs.2]
  have hprod : s*(1-s)≤(1/4:ℝ) := by nlinarith [sq_nonneg (s-1/2)]
  have hp0 : (0:ℝ)≤p := Nat.cast_nonneg _
  have hpow := pow_le_pow_left₀ (mul_nonneg hs0 hs1) hprod (p-1)
  rw [physicalWeight,norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,Complex.norm_natCast,
    norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0]
  have hn : ‖(1:ℂ)-(s:ℂ)‖=1-s := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hs1]
  rw [hn,one_mul,mul_assoc (h*(p:ℝ)),← mul_pow]
  calc
    h*(p:ℝ)*(s*(1-s))^(p-1) ≤ h*(p:ℝ)*(1/4)^(p-1) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hh hp0)
    _ = _ := by rw [div_pow]; ring

#print axioms infinityPathDerivative_mul_power
#print axioms physicalWeight_norm_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


