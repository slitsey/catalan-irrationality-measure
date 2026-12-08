module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Runtime
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.CompileSound
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.HelpInput

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

 theorem ScaledCircuit.multiply_value (a b : ScaledCircuit) (z : ℂ) :
    (a.multiply b).value z = a.value z*b.value z := by
  simp only [ScaledCircuit.multiply, ScaledCircuit.value, Circuit.evaluate, Nat.cast_mul]
  exact (div_mul_div_comm (a.numerator.evaluate GaussianInt.toComplex z) (a.scale : ℂ)
    (b.numerator.evaluate GaussianInt.toComplex z) (b.scale : ℂ)).symm

 theorem ScaledCircuit.negate_value (a : ScaledCircuit) (z : ℂ) :
    a.negate.value z = -a.value z := by
  simp [ScaledCircuit.negate, ScaledCircuit.value, Circuit.evaluate, neg_div]

private theorem clearCommonScale (D d : ℕ) (hD : 0<D) (hd : 0<d) (hdiv : d ∣ D) (u : ℂ) :
    (((D/d : ℕ) : ℂ)*u)/(D:ℂ)=u/(d:ℂ) := by
  have hD0 : (D:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have he : ((D/d : ℕ) : ℂ)*(d:ℂ)=(D:ℂ) := by exact_mod_cast Nat.div_mul_cancel hdiv
  apply (div_eq_div_iff hD0 hd0).mpr
  calc
    ((D/d : ℕ) : ℂ)*u*(d:ℂ)=u*(((D/d : ℕ) : ℂ)*(d:ℂ)) := by ring
    _=u*(D:ℂ) := by rw [he]

 theorem ScaledCircuit.add_positive (a b : ScaledCircuit) (ha : 0 < a.scale) (hb : 0 < b.scale) :
    0 < (a.add b).scale := by
  dsimp only [ScaledCircuit.add]
  split
  · exact ha
  · exact Nat.lcm_pos ha hb

 theorem ScaledCircuit.add_value (a b : ScaledCircuit) (z : ℂ)
    (ha : 0 < a.scale) (hb : 0 < b.scale) :
    (a.add b).value z = a.value z+b.value z := by
  dsimp only [ScaledCircuit.add]
  split
  · rename_i h
    simp only [ScaledCircuit.value,Circuit.evaluate,h]
    exact add_div _ _ _
  · simp only [ScaledCircuit.value,Circuit.evaluate,map_natCast]
    rw [add_div,clearCommonScale _ _ (Nat.lcm_pos ha hb) ha (Nat.dvd_lcm_left _ _),
      clearCommonScale _ _ (Nat.lcm_pos ha hb) hb (Nat.dvd_lcm_right _ _)]

 theorem ScaledCircuit.subtract_value (a b : ScaledCircuit) (z : ℂ)
    (ha : 0 < a.scale) (hb : 0 < b.scale) :
    (a.subtract b).value z = a.value z-b.value z := by
  rw [ScaledCircuit.subtract, ScaledCircuit.add_value a b.negate z ha hb, ScaledCircuit.negate_value]
  exact (sub_eq_add_neg _ _).symm

 theorem ScaledCircuit.upper_bound (a : ScaledCircuit) (z : ℂ)
    (ha : 0 < a.scale) (hz : ‖z‖ ≤ 1) :
    ‖a.value z‖ ≤ (a.upper : ℝ) := by
  have h := circuitMass_bound a.numerator z hz
  simp only [ScaledCircuit.value, norm_div, Complex.norm_natCast, ScaledCircuit.upper,
    Rat.cast_div, Rat.cast_natCast]
  exact div_le_div_of_nonneg_right h (by positivity)

 theorem ScaledCircuit.coarseUpper_bound (a : ScaledCircuit) (z : ℂ)
    (ha : 0 < a.scale) (hz : ‖z‖ ≤ 1) :
    ‖a.value z‖ ≤ (a.coarseUpper : ℝ) := by
  have h := a.upper_bound z ha hz
  have hc : (circuitMass a.numerator : ℝ) ≤ (a.numerator.cap : ℝ) := by
    rw [circuitMass_exact]
    exact_mod_cast a.numerator.mass_le
  have hu : (a.upper : ℝ) ≤ (a.coarseUpper : ℝ) := by
    simp only [ScaledCircuit.upper, ScaledCircuit.coarseUpper, Rat.cast_div, Rat.cast_natCast]
    exact div_le_div_of_nonneg_right hc (by positivity)
  exact h.trans hu
 theorem ScaledCircuit.lower_bound (a : ScaledCircuit) (z : ℂ)
    (ha : 0 < a.scale) (hz : ‖z‖ ≤ 1) :
    (a.lower : ℝ) ≤ ‖a.value z‖ := by
  have h := circuitLower_bound a.numerator z hz
  simp only [ScaledCircuit.value, norm_div, Complex.norm_natCast, ScaledCircuit.lower,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact div_le_div_of_nonneg_right h (by positivity)

 theorem parameterDenominator_positive (t₀ h : ℚ) : 0 < parameterDenominator t₀ h :=
  Nat.lcm_pos t₀.den_pos h.den_pos

 theorem parameterCircuit_value (t₀ h : ℚ) (z : ℂ) :
    (parameterNumerator t₀ h).evaluate GaussianInt.toComplex z /
      (parameterDenominator t₀ h : ℂ) = (t₀ : ℂ)+(h : ℂ)*z := by
  let D := Nat.lcm t₀.den h.den
  have hD : 0<D := Nat.lcm_pos t₀.den_pos h.den_pos
  simp only [parameterNumerator,parameterDenominator,Circuit.evaluate,map_intCast]
  push_cast
  change ((t₀.num:ℂ)*((D/t₀.den : ℕ):ℂ)+(h.num:ℂ)*((D/h.den : ℕ):ℂ)*z)/(D:ℂ)=_
  calc
    _=(((D/t₀.den : ℕ):ℂ)*(t₀.num:ℂ))/(D:ℂ)+
      ((((D/h.den : ℕ):ℂ)*(h.num:ℂ))/(D:ℂ))*z := by ring
    _=(t₀.num:ℂ)/t₀.den+((h.num:ℂ)/h.den)*z := by
      rw [clearCommonScale _ _ hD t₀.den_pos (Nat.dvd_lcm_left _ _),
        clearCommonScale _ _ hD h.den_pos (Nat.dvd_lcm_right _ _)]
    _=(t₀:ℂ)+(h:ℂ)*z := by rw [←Rat.cast_def t₀,←Rat.cast_def h]

 theorem preparedCircuit_positive (p : PreparedPolynomial) (t y : Circuit) (td yd : ℕ)
    (hp : 0 < p.denominator) (ht : 0 < td) (hy : 0 < yd) :
    0 < (preparedCircuit p t y td yd).scale := by
  exact Nat.mul_pos (Nat.mul_pos hp (Nat.pow_pos ht)) (Nat.pow_pos hy)

end CatalanCore.Uniform.Decay.Machine.Fast.Packing


