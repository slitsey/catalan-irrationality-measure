module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootModelNorms
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootNumericSound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem rootCheck_newton_of_models {bases : Powers} {width scale : ℕ} {d : Normalized}
    {params : ParameterJets} {input : RootInput}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (ha2 : bases.a=2)
    (hcheck : rootCheck bases width scale d params input=true)
    (fs : List ((Fin 8 → ℝ) → ℂ → ℂ))
    (hm : List.Forall₂ (fun p f => Nonempty (p.Realizes 8 bases width scale f))
      (rootJets bases width scale d params input) fs)
    (η : Fin 8 → ℝ) (hη : ∀ i, |η i|≤1) (z : ℂ) (hz : ‖z‖=1)
    (A B C D E J : ℂ)
    (he0 : rootFunctionTerm fs 0 η z=J*A)
    (he1 : rootFunctionTerm fs 1 η z=1-J*B)
    (he2 : rootFunctionTerm fs 2 η z=J*C)
    (he3 : rootFunctionTerm fs 3 η z=J*D)
    (he4 : rootFunctionTerm fs 4 η z=J*E) :
    B≠0 ∧ ‖A/B‖≤(1/2:ℝ)*(1/(input.radiusDenominator:ℝ)) ∧
      2*‖C‖*(1/(input.radiusDenominator:ℝ))+3*‖D‖*(1/(input.radiusDenominator:ℝ))^2+
        4*‖E‖*(1/(input.radiusDenominator:ℝ))^3≤(1/2:ℝ)*‖B‖ := by
  obtain ⟨_,_,_,_,_,_,_,hS,hr,hk,hbnd,hares,hder⟩ := rootCheck_conditions hcheck
  obtain ⟨h0,h1,h2,h3,h4⟩ := rootCheck_model_norms ha hb hc hd ha2 hcheck fs hm η hη z hz
  rw [he0] at h0
  rw [he1] at h1
  rw [he2] at h2
  rw [he3] at h3
  rw [he4] at h4
  exact newton_bounds_of_integer_certificate scale input.radiusDenominator input.inverseDenominator
    _ _ _ _ _ hS hr hk hbnd hares hder A B C D E J h0 h1 h2 h3 h4

#print axioms rootCheck_newton_of_models
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
