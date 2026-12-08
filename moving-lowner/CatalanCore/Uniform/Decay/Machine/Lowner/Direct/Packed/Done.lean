module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Readout
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial
 noncomputable def residualPolynomial (P : Polynomial GaussianInt) (k tot : ℕ) : Polynomial GaussianInt :=
  P-monomial k ((2^tot:ℕ):GaussianInt)
 theorem encode_residual (w k tot : ℕ) (P : Polynomial GaussianInt) :
    encode w (residualPolynomial P k tot)=
      ((encode w P).1-((2^(tot+w*k):ℕ):ℤ),(encode w P).2) := by
  have hc : (monomial k ((2^tot:ℕ):GaussianInt)).eval ((2^w:ℕ):GaussianInt)=
      ((2^(tot+w*k):ℕ):GaussianInt) := by
    simp only [eval_monomial,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_add,pow_mul]
  simp only [encode,residualPolynomial,Polynomial.eval_sub,hc,Zsqrtd.re_sub,Zsqrtd.im_sub,
    Zsqrtd.re_natCast,Zsqrtd.im_natCast,sub_zero]
 theorem done_polynomial_mass (w d k tot bound : ℕ) (hw : 0<w) (P : Polynomial GaussianInt)
    (hdeg : (residualPolynomial P k tot).natDegree<2^d)
    (hcap : polynomialMass (residualPolynomial P k tot)<2^(w-1))
    (checked : done w d k tot bound (encode w P)=true) :
    polynomialMass (residualPolynomial P k tot)≤bound := by
  have hm := mass_polynomial w d hw (residualPolynomial P k tot) hdeg hcap
  have he := encode_residual w k tot P
  have her := congrArg Prod.fst he
  have hei := congrArg Prod.snd he
  change ((residualPolynomial P k tot).eval ((2^w:ℕ):GaussianInt)).re = _ at her
  change ((residualPolynomial P k tot).eval ((2^w:ℕ):GaussianInt)).im = _ at hei
  rw [her,hei] at hm
  have hb :
      mass w (2^(w-1)) d ((encode w P).1-2^(tot+w*k)+(offset w d:ℕ)).toNat+
      mass w (2^(w-1)) d ((encode w P).2+(offset w d:ℕ)).toNat≤bound := by
    simpa only [done,encode,Nat.ble_eq] using checked
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hm
  rw [←hm]
  exact hb
 theorem done_unit_circle (w d k tot bound : ℕ) (hw : 0<w) (P : Polynomial GaussianInt)
    (hdeg : (residualPolynomial P k tot).natDegree<2^d)
    (hcap : polynomialMass (residualPolynomial P k tot)<2^(w-1))
    (checked : done w d k tot bound (encode w P)=true) (u : ℂ) (hu : ‖u‖=1) :
    ‖(residualPolynomial P k tot).eval₂ GaussianInt.toComplex u/(2^tot:ℂ)/u^k‖≤
      (bound:ℝ)/(2^tot:ℝ) := by
  have hm := done_polynomial_mass w d k tot bound hw P hdeg hcap checked
  have he := gaussian_eval_mass_range (residualPolynomial P k tot) (2^d) hdeg u hu.le
  rw [←polynomialMass_range _ (2^d) hdeg] at he
  have hb : ‖(residualPolynomial P k tot).eval₂ GaussianInt.toComplex u‖≤(bound:ℝ) :=
    he.trans (by exact_mod_cast hm)
  have hd := div_le_div_of_nonneg_right hb (by positivity : (0:ℝ)≤2^tot)
  simpa [norm_div,norm_pow,hu] using hd
#print axioms encode_residual
#print axioms done_polynomial_mass
#print axioms done_unit_circle
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
