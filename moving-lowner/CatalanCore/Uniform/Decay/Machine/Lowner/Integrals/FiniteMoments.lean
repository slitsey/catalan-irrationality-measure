module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteDescriptor

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
open Complex Set Polynomial

def endpointMultiplicity (b : Bool) : ℕ := if b then 1 else 0
noncomputable def momentExponent (g : FiniteFactors) (k j : ℕ) : ℕ :=
  (2*k-1)+2*k*j-(2*k*endpointMultiplicity g.atPole+k*endpointMultiplicity g.atRoot)

 theorem momentExponent_add (g : FiniteFactors) (k j : ℕ) (hk : 0<k) (hj : 0<j) :
    g.momentExponent k j+2*k*endpointMultiplicity g.atPole+k*endpointMultiplicity g.atRoot=(2*k-1)+2*k*j := by
  have hjk : 2*k≤2*k*j := by nlinarith
  have hh : 2*k*endpointMultiplicity g.atPole+k*endpointMultiplicity g.atRoot≤(2*k-1)+2*k*j := by
    cases hp : g.atPole <;> cases hr : g.atRoot <;> simp [endpointMultiplicity,hp,hr] <;> omega
  unfold momentExponent
  have he := Nat.sub_add_cancel hh
  omega

noncomputable def momentNumerator (g : FiniteFactors) (k j : ℕ) (c : ℂ) (K : Polynomial ℂ) : Polynomial ℂ :=
  C (c*(2*k : ℕ)*(2*k+1 : ℕ)*((g.q : ℂ)-upperTip g.ξ g.η)^(j+1))*
  (1-X)^(g.momentExponent k j)*(endpointPolynomial (2*k))^j*K.comp (g.pathPolynomial (2*k))

 theorem momentNumerator_eval (g : FiniteFactors) (k j : ℕ) (c : ℂ) (K : Polynomial ℂ) (t : ℝ) :
    (g.momentNumerator k j c K).eval (t : ℂ)=
    c*(2*k : ℕ)*(2*k+1 : ℕ)*((g.q : ℂ)-upperTip g.ξ g.η)^(j+1)*
      (1-(t : ℂ))^(g.momentExponent k j)*(endpointFactor (2*k) t)^j*K.eval (g.path (2*k) t) := by
  simp [momentNumerator,endpointPolynomial_eval,pathPolynomial_eval]

 theorem moment_distance (g : FiniteFactors) (m : ℕ) (t : ℝ) :
    (g.q : ℂ)-g.path m t=((g.q : ℂ)-upperTip g.ξ g.η)*(1-(t : ℂ))^m*endpointFactor m t := by
  simp only [path,endpointFactor,betaTime]
  push_cast
  ring

/-- The exact cancellation of endpoint factors before coefficient encoding. -/
theorem moment_cancellation (g : FiniteFactors) (k j : ℕ) (hk : 0<k) (hj : 0<j)
    (c : ℂ) (K : Polynomial ℂ) (t : ℝ) :
    (g.momentNumerator k j c K).eval (t : ℂ)*(t : ℂ)*
        (1-(t : ℂ))^(2*k*endpointMultiplicity g.atPole)*(1-(t : ℂ))^(k*endpointMultiplicity g.atRoot) =
      c*((g.q : ℂ)-g.path (2*k) t)^j*K.eval (g.path (2*k) t)*
        ((2*k : ℕ)*(2*k+1 : ℕ)*(t : ℂ)*(1-(t : ℂ))^(2*k-1)*((g.q : ℂ)-upperTip g.ξ g.η)) := by
  have hp : (1-(t : ℂ))^(g.momentExponent k j)*(1-(t : ℂ))^(2*k*endpointMultiplicity g.atPole)*
      (1-(t : ℂ))^(k*endpointMultiplicity g.atRoot)=
      (1-(t : ℂ))^(2*k-1)*((1-(t : ℂ))^(2*k))^j := by
    rw [←pow_add,←pow_add,←pow_mul,momentExponent_add g k j hk hj,pow_add]
  rw [momentNumerator_eval,moment_distance]
  simp only [mul_pow,pow_succ]
  linear_combination (c*(2*k : ℕ)*(2*k+1 : ℕ)*((g.q : ℂ)-upperTip g.ξ g.η)^j*
    ((g.q : ℂ)-upperTip g.ξ g.η)*(t : ℂ)*(endpointFactor (2*k) t)^j*K.eval (g.path (2*k) t))*hp

/-- The original pole and radical factors are exposed here solely to state the
pullback identity; these endpoint-zero factors never enter coefficient boxes. -/
noncomputable def rawDenominator (g : FiniteFactors) (k : ℕ) (t : ℝ) : ℂ :=
  g.denominator (2*k) t*(1-(t : ℂ))^(2*k*endpointMultiplicity g.atPole)
noncomputable def rawRadical (g : FiniteFactors) (k : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)*(1-(t : ℂ))^(k*endpointMultiplicity g.atRoot)*g.radical (2*k) t

theorem moment_kernel (g : FiniteFactors) (h : g.Valid) (k j : ℕ) (hk : 0<k) (hj : 0<j)
    (c : ℂ) (K : Polynomial ℂ) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    (g.momentNumerator k j c K).eval (t : ℂ)/(g.denominator (2*k) t*g.radical (2*k) t)=
      c*((g.q : ℂ)-g.path (2*k) t)^j*K.eval (g.path (2*k) t)*
        ((2*k : ℕ)*(2*k+1 : ℕ)*(t : ℂ)*(1-(t : ℂ))^(2*k-1)*((g.q : ℂ)-upperTip g.ξ g.η))/
        (g.rawDenominator k t*g.rawRadical k t) := by
  have hm : 0<2*k := by omega
  have hD := h.denominator_ne (2*k) hm (Ioo_subset_Icc_self ht)
  have hY := h.radical_ne (2*k) hm (Ioo_subset_Icc_self ht)
  have ht0 : (t : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
  have ht1 : 1-(t : ℂ)≠0 := by exact_mod_cast (ne_of_gt (show 0<1-t by linarith [ht.2]))
  apply (div_eq_div_iff (mul_ne_zero hD hY) _).mpr
  · have he := moment_cancellation g k j hk hj c K t
    unfold rawDenominator rawRadical
    linear_combination (g.denominator (2*k) t*g.radical (2*k) t)*he
  · exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ ht1))
      (mul_ne_zero (mul_ne_zero ht0 (pow_ne_zero _ ht1)) hY)

#print axioms moment_kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
