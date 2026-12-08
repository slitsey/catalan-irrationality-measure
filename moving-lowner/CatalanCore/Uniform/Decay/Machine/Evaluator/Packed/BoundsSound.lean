module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.PreparedValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

/-- Soundness of the packed program, before adapting the shared Piece interface. -/
theorem boundsProgram_sound {n : ℕ} (A : CurveIntegral n) (xd : Fin n → ℚ)
    (t₀ h : ℚ) (B : ℕ) (Y G : List (ℤ × ℤ)) (q : ℤ × ℤ) (β : PieceBounds)
    (hβ : boundsProgram (prepareIntegral A xd) t₀ h B Y G q = some β)
    (τ : ℝ) (hτ : |τ| ≤ 1) :
    let x : Fin n → ℝ := fun k => xd k
    let t := (t₀ : ℝ)+(h : ℝ)*τ
    let Φ := (inputCircuit B Y).value (τ : ℂ)
    let gv := (inputCircuit B G).value (τ : ℂ)
    let qv : ℂ := ((q.1 : ℂ)+(q.2 : ℂ)*Complex.I)/2^B
    ‖Φ‖ ≤ β.W ∧ ‖gv‖ ≤ β.WG ∧
      ‖1-qv*polyVal (derivY A.P) x t Φ‖ ≤ 1/16 ∧
      ‖polyVal A.P x t Φ‖ ≤ β.residual ∧
      ‖polyVal A.num x t Φ-gv*polyVal A.den x t Φ‖ ≤ β.error ∧
      β.denominator ≤ ‖polyVal A.den x t Φ‖ := by
  let z : ℂ := τ
  let tn := parameterNumerator t₀ h
  let td := parameterDenominator t₀ h
  let y := inputCircuit B Y
  let g := inputCircuit B G
  let q' : ScaledCircuit := ⟨.constant ⟨q.1,q.2⟩,2^B⟩
  let one : ScaledCircuit := ⟨.constant 1,1⟩
  let r := preparedCircuit (specializePolynomial xd A.P) tn y.numerator td y.scale
  let s := preparedCircuit (specializePolynomial xd (derivY A.P)) tn y.numerator td y.scale
  let nn := preparedCircuit (specializePolynomial xd A.num) tn y.numerator td y.scale
  let dn := preparedCircuit (specializePolynomial xd A.den) tn y.numerator td y.scale
  let k := one.subtract (q'.multiply s)
  let e := nn.subtract (g.multiply dn)
  have hz : ‖z‖ ≤ 1 := by simpa [z] using hτ
  have hy : 0 < y.scale := by dsimp [y,inputCircuit]; positivity
  have hg : 0 < g.scale := by dsimp [g,inputCircuit]; positivity
  have hq : 0 < q'.scale := by dsimp [q']; positivity
  have hOne : 0 < one.scale := by decide
  have hr : 0 < r.scale := preparedCircuit_specialized_positive xd A.P t₀ h B Y
  have hs : 0 < s.scale := preparedCircuit_specialized_positive xd (derivY A.P) t₀ h B Y
  have hn : 0 < nn.scale := preparedCircuit_specialized_positive xd A.num t₀ h B Y
  have hd : 0 < dn.scale := preparedCircuit_specialized_positive xd A.den t₀ h B Y
  have hqs : 0 < (q'.multiply s).scale := Nat.mul_pos hq hs
  have hgd : 0 < (g.multiply dn).scale := Nat.mul_pos hg hd
  have hkScale : 0 < k.scale := ScaledCircuit.add_positive _ _ hOne hqs
  have heScale : 0 < e.scale := ScaledCircuit.add_positive _ _ hn hgd
  have hrVal := preparedCircuit_specialized_value xd A.P t₀ h B Y τ
  have hsVal := preparedCircuit_specialized_value xd (derivY A.P) t₀ h B Y τ
  have hnVal := preparedCircuit_specialized_value xd A.num t₀ h B Y τ
  have hdVal := preparedCircuit_specialized_value xd A.den t₀ h B Y τ
  change r.value z = _ at hrVal
  change s.value z = _ at hsVal
  change nn.value z = _ at hnVal
  change dn.value z = _ at hdVal
  have hqVal : q'.value z = ((q.1 : ℂ)+(q.2 : ℂ)*Complex.I)/2^B := by
    simp [q',ScaledCircuit.value,Circuit.evaluate,GaussianInt.toComplex_def]
  have hOneVal : one.value z = 1 := by simp [one,ScaledCircuit.value,Circuit.evaluate]
  have hkVal : k.value z = 1-(((q.1 : ℂ)+(q.2 : ℂ)*Complex.I)/2^B)*
      polyVal (derivY A.P) (fun i => (xd i : ℝ)) ((t₀ : ℝ)+(h : ℝ)*τ) (y.value z) := by
    rw [ScaledCircuit.subtract_value one (q'.multiply s) z hOne hqs,
      ScaledCircuit.multiply_value, hOneVal, hqVal, hsVal]
  have heVal : e.value z =
      polyVal A.num (fun i => (xd i : ℝ)) ((t₀ : ℝ)+(h : ℝ)*τ) (y.value z) -
      g.value z * polyVal A.den (fun i => (xd i : ℝ)) ((t₀ : ℝ)+(h : ℝ)*τ) (y.value z) := by
    rw [ScaledCircuit.subtract_value nn (g.multiply dn) z hn hgd,
      ScaledCircuit.multiply_value, hnVal, hdVal]
  change (if k.upper < 1/16 then some ⟨y.coarseUpper,g.coarseUpper,r.upper,e.upper,dn.lower⟩ else none) = some β at hβ
  by_cases hk : k.upper < 1/16
  · rw [if_pos hk] at hβ
    cases Option.some.inj hβ
    refine ⟨y.coarseUpper_bound z hy hz, g.coarseUpper_bound z hg hz, ?_, ?_, ?_, ?_⟩
    · have hb := k.upper_bound z hkScale hz
      rw [hkVal] at hb
      have hkr : (k.upper : ℝ) < 1/16 := by
        have hcast : (k.upper : ℝ) < ((1/16 : ℚ) : ℝ) := Rat.cast_lt.mpr hk
        norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hcast
        exact hcast
      exact hb.trans hkr.le
    · simpa only [hrVal] using r.upper_bound z hr hz
    · simpa only [heVal] using e.upper_bound z heScale hz
    · simpa only [hdVal] using dn.lower_bound z hd hz
  · simp only [if_neg hk, reduceCtorEq] at hβ

#print axioms boundsProgram_sound

end CatalanCore.Uniform.Decay.Machine.Fast.Packing


