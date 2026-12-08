module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteMoments

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set ComplexOrder

 theorem sqrt_real_nonneg (a : ℝ) (ha : 0≤a) : Complex.sqrt (a : ℂ)=(Real.sqrt a : ℂ) := by
  simpa only [Complex.ofReal_re] using Complex.sqrt_of_nonneg (show (0 : ℂ)≤(a : ℂ) by exact_mod_cast ha)
 theorem sqrt_real_scale (a : ℝ) (ha : 0≤a) (z : ℂ) :
    Complex.sqrt ((a : ℂ)*z)=(Real.sqrt a : ℂ)*Complex.sqrt z := by
  change ((a : ℂ)*z)^(2⁻¹ : ℂ)=(Real.sqrt a : ℂ)*z^(2⁻¹ : ℂ)
  rw [Complex.ofReal_mul_cpow ha]
  rw [show (a : ℂ)^(2⁻¹ : ℂ)=(Real.sqrt a : ℂ) from sqrt_real_nonneg a ha]
 theorem sqrt_real_square_scale (a : ℝ) (ha : 0≤a) (z : ℂ) :
    Complex.sqrt ((a : ℂ)^2*z)=(a : ℂ)*Complex.sqrt z := by
  simpa only [Complex.ofReal_pow,Real.sqrt_sq ha] using sqrt_real_scale (a^2) (sq_nonneg a) z

namespace FiniteFactors
 theorem path_tip_sqrt (g : FiniteFactors) (m : ℕ) (hm : 0<m) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    Complex.sqrt (g.path m t-upperTip g.ξ g.η)=
      (t : ℂ)*Complex.sqrt (betaTipFactor m t : ℂ)*Complex.sqrt ((g.q : ℂ)-upperTip g.ξ g.η) := by
  have he : g.path m t-upperTip g.ξ g.η=
      (t : ℂ)^2*((betaTipFactor m t : ℂ)*((g.q : ℂ)-upperTip g.ξ g.η)) := by
    simp only [path,betaTime_factor,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [he,sqrt_real_square_scale t ht.1,sqrt_real_scale _ (betaTipFactor_pos m hm ht).le]
  rw [sqrt_real_nonneg _ (betaTipFactor_pos m hm ht).le]
  ring

 theorem path_endpoint_sqrt (g : FiniteFactors) (k : ℕ) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    Complex.sqrt (g.path (2*k) t-(g.q : ℂ))=
      ((1-t)^k : ℝ)*Complex.sqrt (endpointFactor (2*k) t)*
        Complex.sqrt (upperTip g.ξ g.η-(g.q : ℂ)) := by
  have hu : 0≤1-t := by linarith [ht.2]
  have hf : 0≤1+(2*k : ℕ)*t := by have hn:=mul_nonneg (Nat.cast_nonneg (2*k)) ht.1; linarith
  have he : g.path (2*k) t-(g.q : ℂ)=
      (((1-t)^k : ℝ) : ℂ)^2*((1+(2*k : ℕ)*t : ℝ)* (upperTip g.ξ g.η-(g.q : ℂ))) := by
    simp only [path,betaTime,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast]
    rw [←pow_mul,Nat.mul_comm k 2]
    ring
  rw [he,sqrt_real_square_scale _ (pow_nonneg hu _),sqrt_real_scale _ hf]
  rw [show Complex.sqrt (endpointFactor (2*k) t)=(Real.sqrt (1+(2*k : ℕ)*t) : ℂ) from sqrt_real_nonneg _ hf]
  ring

noncomputable def fullRoots (g : FiniteFactors) : List ℝ := if g.atRoot then g.q::g.roots else g.roots
noncomputable def fullPoles (g : FiniteFactors) : List ℝ := if g.atPole then g.q::g.poles else g.poles

 theorem rawRadical_eq (g : FiniteFactors) (k : ℕ) (hk : 0<k) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    g.rawRadical k t=Complex.sqrt (g.A : ℂ)*liftedRadical g.ξ g.η (g.path (2*k) t)*
      realRootProduct g.fullRoots (g.path (2*k) t) := by
  have hm : 0<2*k := by omega
  cases hr : g.atRoot
  · simp only [rawRadical,radical,endpointMultiplicity,hr,Bool.false_eq_true,ite_false,mul_zero,pow_zero,
      mul_one,fullRoots,liftedRadical]
    rw [path_tip_sqrt g (2*k) hm ht]
    ring
  · simp only [rawRadical,radical,endpointMultiplicity,hr,ite_true,mul_one,fullRoots,
      realRootProduct,List.map_cons,List.prod_cons,liftedRadical]
    rw [path_tip_sqrt g (2*k) hm ht,path_endpoint_sqrt g k ht]
    push_cast
    ring

 theorem rawDenominator_eq (g : FiniteFactors) (k : ℕ) (t : ℝ) :
    g.rawDenominator k t=2*linearProduct g.fullPoles (g.path (2*k) t) := by
  cases hp : g.atPole
  · simp [rawDenominator,denominator,fullPoles,endpointMultiplicity,hp]
  · simp only [rawDenominator,denominator,fullPoles,endpointMultiplicity,hp,ite_true,
      mul_one,linearProduct,List.map_cons,List.prod_cons]
    have he := moment_distance g (2*k) t
    linear_combination (2*(g.poles.map fun r : ℝ=>g.path (2*k) t-(r : ℂ)).prod)*he

#print axioms rawRadical_eq
#print axioms rawDenominator_eq
end FiniteFactors
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
