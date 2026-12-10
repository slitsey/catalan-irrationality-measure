module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Representation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceIntegral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set MeasureTheory Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

/-- The existing rounded Laurent integrator also works with an arbitrary positive outer scale. -/
theorem rounded_integral_error (bases : Powers) (width : ℕ) (p : Poly)
    (P : Polynomial GaussianInt) (scale : ℕ) (hscale : 0 < scale)
    (henc : Encodes width p P) (hstate : p.stateCheck width = true)
    (hden : p.denominator.value bases = 2^p.denominator.a*scale)
    (f : ℝ → ℂ)
    (hcoord : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      (s : ℂ) = 1/2+(z+z⁻¹)/4 → f s = polynomialValue bases p P z) :
    |((Arithmetic.integralRounded width p).1 : ℝ)/(scale : ℝ)-
      (∫ s in (0 : ℝ)..1, f s).re| ≤ (2^p.readDepth : ℕ)/(scale : ℝ) := by
  have hs : 2 < width ∧ 2*p.pole < 2^p.readDepth ∧ p.cap < 2^(width-2) :=
    of_decide_eq_true hstate
  have hdeg : P.natDegree < 2^p.readDepth := henc.degree_le.trans_lt hs.2.1
  have hcap : polynomialMass P < 2^(width-2) := henc.mass_le.trans_lt hs.2.2
  have hS : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hSC : (scale : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hscale)
  have hD : (2^p.denominator.a : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hInt := Packed.integral_of_coordinate_polynomial P (2^p.readDepth)
    p.denominator.a p.pole hdeg 0 1 (by norm_num)
    (fun s => (scale : ℂ)*f s) (by
      intro s hss z hz he
      have he' : (s : ℂ) = 1/2+(z+z⁻¹)/4 := by simpa using he
      rw [hcoord s (by simpa using hss) z hz he']
      unfold polynomialValue
      rw [hden]
      push_cast
      field_simp [hSC,hD] <;> ring)
  have hInt' : (scale : ℂ)*(∫ s in (0 : ℝ)..1, f s) =
      Packed.polynomialIntegral P (2^p.readDepth) p.denominator.a p.pole 1 := by
    simpa only [Rat.cast_zero,Rat.cast_one,zero_add,intervalIntegral.integral_const_mul] using hInt
  have hreal : (Packed.polynomialIntegral P (2^p.readDepth) p.denominator.a p.pole 1).re =
      (scale : ℝ)*(∫ s in (0 : ℝ)..1, f s).re := by
    rw [← hInt']
    simp
  have herr := (WeightedProof.kernel_weighted_error P width p.readDepth p.pole
    p.denominator.a 0 1 1 (by omega) (Nat.zero_le _) (by norm_num) hdeg hcap).1
  rw [← henc.numerator_eq] at herr
  have hcomp := (PieceProof.polynomialIntegral_components P (2^p.readDepth)
    p.denominator.a p.pole (1 : ℚ)).1
  have hr := (Rat.cast_le (K := ℝ)).mpr herr
  simp only [pow_zero,div_one,Rat.cast_abs,Rat.cast_sub,Rat.cast_intCast,
    Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] at hr
  norm_num at hcomp
  rw [Rat.cast_sum] at hr
  rw [← hcomp,hreal] at hr
  have heq : ((Arithmetic.integralRounded width p).1 : ℝ)/(scale : ℝ)-
      (∫ s in (0 : ℝ)..1, f s).re =
      (((Arithmetic.integralRounded width p).1 : ℝ)-
        (scale : ℝ)*(∫ s in (0 : ℝ)..1, f s).re)/(scale : ℝ) := by field_simp <;> ring
  rw [heq,abs_div,abs_of_pos hS]
  have hr' : |((Arithmetic.integralRounded width p).1 : ℝ)-
      (scale : ℝ)*(∫ s in (0 : ℝ)..1, f s).re| ≤ ((2^p.readDepth : ℕ) : ℝ) := by
    simpa only [Arithmetic.integralRounded,Nat.cast_pow,Nat.cast_ofNat] using hr
  exact div_le_div_of_nonneg_right hr' hS.le

#print axioms rounded_integral_error
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
