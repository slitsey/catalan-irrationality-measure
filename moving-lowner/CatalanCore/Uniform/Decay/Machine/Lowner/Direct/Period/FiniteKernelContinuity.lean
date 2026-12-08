module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.FiniteContinuity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteMoments
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Integrals Set

theorem moving_linearProduct_continuous {T : Type*} [TopologicalSpace T]
    (poles : List (T → ℝ)) (z : T → ℂ) (hz : Continuous z)
    (hp : ∀ p∈poles,Continuous p) :
    Continuous (fun x => FiniteFactors.linearProduct (poles.map (fun p => p x)) (z x)) := by
  induction poles with
  | nil => simpa [FiniteFactors.linearProduct] using (continuous_const : Continuous (fun _ : T => (1:ℂ)))
  | cons p ps ih =>
    have hc : Continuous (fun x => z x-(p x:ℂ)) := by
      have hpc := hp p (by simp)
      fun_prop
    have ht := ih (fun p h => hp p (by simp [h]))
    simpa only [List.map_cons,FiniteFactors.linearProduct,List.prod_cons] using hc.fun_mul ht

theorem finite_denominator_parameter_continuous {T : Type*} [TopologicalSpace T]
    (g : T → FiniteFactors) (poles : List (T → ℝ)) (atPole : Bool)
    (hξ : Continuous (fun x => (g x).ξ)) (hη : Continuous (fun x => (g x).η))
    (hq : Continuous (fun x => (g x).q)) (hp : ∀ p∈poles,Continuous p)
    (hpoles : ∀ x,(g x).poles=poles.map (fun p => p x))
    (hflag : ∀ x,(g x).atPole=atPole) (m : ℕ) (s : ℝ) :
    Continuous (fun x => (g x).denominator m s) := by
  have hup : Continuous (fun x => upperTip (g x).ξ (g x).η) := by unfold upperTip; fun_prop
  have hpath : Continuous (fun x => (g x).path m s) := by
    unfold FiniteFactors.path
    exact hup.fun_add (continuous_const.fun_mul ((Complex.continuous_ofReal.comp hq).sub hup))
  have hprod := moving_linearProduct_continuous poles _ hpath hp
  have hif : Continuous (fun x => if atPole then upperTip (g x).ξ (g x).η-(g x).q else 1) := by
    cases atPole <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact continuous_const
    · exact hup.sub (Complex.continuous_ofReal.comp hq)
  have hc := (((continuous_const : Continuous (fun _ : T => (2:ℂ))).fun_mul hif).fun_mul
    (continuous_const : Continuous (fun _ : T => if atPole then FiniteFactors.endpointFactor m s else 1))).fun_mul hprod
  simpa only [FiniteFactors.denominator,hflag,hpoles] using hc

theorem finite_numerator_parameter_continuous {T : Type*} [TopologicalSpace T]
    (g : T → FiniteFactors) (K : T → Polynomial ℂ) (k j exponent : ℕ) (c : ℂ) (s : ℝ)
    (hξ : Continuous (fun x => (g x).ξ)) (hη : Continuous (fun x => (g x).η))
    (hq : Continuous (fun x => (g x).q))
    (hK : Continuous (fun x => (K x).eval ((g x).path (2*k) s)))
    (hexponent : ∀ x,(g x).momentExponent k j=exponent) :
    Continuous (fun x => ((g x).momentNumerator k j c (K x)).eval (s:ℂ)) := by
  simp only [FiniteFactors.momentNumerator_eval,hexponent]
  unfold upperTip
  fun_prop

#print axioms moving_linearProduct_continuous
#print axioms finite_denominator_parameter_continuous
#print axioms finite_numerator_parameter_continuous
end CatalanCore.Uniform.Decay.Machine.Direct
