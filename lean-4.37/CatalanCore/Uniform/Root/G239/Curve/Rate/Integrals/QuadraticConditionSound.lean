module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticRootNumeric
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.Correction

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem quadratic_condition_of_models {bases : Powers} {width scale r k refined errorDen : ℕ}
    (p0 p1 p2 p3 p4 : Jet) (f0 f1 f2 f3 f4 : (Fin 8 → ℝ) → ℂ → ℂ)
    (hcheck : quadraticRootCondition scale r k refined errorDen [p0,p1,p2,p3,p4]=true)
    (h0 : p0.Realizes 8 bases width scale f0) (h1 : p1.Realizes 8 bases width scale f1)
    (h2 : p2.Realizes 8 bases width scale f2) (h3 : p3.Realizes 8 bases width scale f3)
    (h4 : p4.Realizes 8 bases width scale f4)
    (η : Fin 8 → ℝ) (hη : ∀ i,|η i|≤1) (z : ℂ) (hz : ‖z‖=1)
    (A B C D E J : ℂ) (he0 : f0 η z=J*A) (he1 : f1 η z=1-J*B)
    (he2 : f2 η z=J*C) (he3 : f3 η z=J*D) (he4 : f4 η z=J*E) :
    B≠0 ∧ ‖A/B‖<(1/2 : ℝ)*(1/(r : ℝ)) ∧
      2*‖C‖*(1/(r : ℝ))+3*‖D‖*(1/(r : ℝ))^2+4*‖E‖*(1/(r : ℝ))^3≤(1/2 : ℝ)*‖B‖ ∧
      ‖A/B‖<(1/2 : ℝ)*(1/(refined : ℝ)) ∧
      ∀ u : ℂ,‖u‖≤1/(refined : ℝ) →
        J*A+(J*B)*u+(J*C)*u^2+(J*D)*u^3+(J*E)*u^4=0 → ‖u+J*A‖≤1/(errorDen : ℝ) := by
  simp only [quadraticRootCondition,List.getD_cons_zero,List.getD_cons_succ,decide_eq_true_eq] at hcheck
  obtain ⟨hS,hr,hk,href,herr,hb,ha,hder,har,hce⟩ := hcheck
  have hp0 := jetTotalBound_sound h0 η hη z hz
  have hp1 := jetTotalBound_sound h1 η hη z hz
  have hp2 := jetTotalBound_sound h2 η hη z hz
  have hp3 := jetTotalBound_sound h3 η hη z hz
  have hp4 := jetTotalBound_sound h4 η hη z hz
  rw [he0] at hp0
  rw [he1] at hp1
  rw [he2] at hp2
  rw [he3] at hp3
  rw [he4] at hp4
  have hn := newton_bounds_of_integer_certificate scale r k _ _ _ _ _ hS hr hk hb ha hder
    A B C D E J hp0 hp1 hp2 hp3 hp4
  have hstrict := residual_strict_of_integer_certificate scale r k _ _ hS hr hk hb ha A B J hp0 hp1
  have hsmall := residual_strict_of_integer_certificate scale refined k _ _ hS href hk hb har A B J hp0 hp1
  refine ⟨hn.1,hstrict,hn.2.2,hsmall,?_⟩
  intro u hu hroot
  have hzroot : J*A+(1-(1-J*B))*u+(J*C)*u^2+(J*D)*u^3+(J*E)*u^4=0 := by
    linear_combination hroot
  have he := corrected_root_error (by positivity : (0 : ℝ)≤1/(refined : ℝ)) hu
    hp1 hp2 hp3 hp4 hzroot
  exact he.trans (integer_weighted_correction_bound scale refined _ _ _ _ errorDen hS href herr hce)

#print axioms quadratic_condition_of_models
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
