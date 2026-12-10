module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticConditionSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootModelNorms
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem quadratic_condition_of_list_models {bases : Powers} {width scale r k refined errorDen : ℕ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (ha2 : bases.a=2) (hs : 0<scale) (o : Operations Jet) (cs : List Jet) (U V : Jet)
    (fs : List ((Fin 8 → ℝ) → ℂ → ℂ))
    (hcheck : quadraticRootCondition scale r k refined errorDen (quadraticRootTerms o cs U V)=true)
    (hm : List.Forall₂ (fun p f => Nonempty (p.Realizes 8 bases width scale f))
      (quadraticRootTerms o cs U V) fs)
    (η : Fin 8 → ℝ) (hη : ∀ i,|η i|≤1) (z : ℂ) (hz : ‖z‖=1)
    (A B C D E J : ℂ)
    (he0 : rootFunctionTerm fs 0 η z=J*A) (he1 : rootFunctionTerm fs 1 η z=1-J*B)
    (he2 : rootFunctionTerm fs 2 η z=J*C) (he3 : rootFunctionTerm fs 3 η z=J*D)
    (he4 : rootFunctionTerm fs 4 η z=J*E) :
    B≠0 ∧ ‖A/B‖<(1/2 : ℝ)*(1/(r : ℝ)) ∧
      2*‖C‖*(1/(r : ℝ))+3*‖D‖*(1/(r : ℝ))^2+4*‖E‖*(1/(r : ℝ))^3≤(1/2 : ℝ)*‖B‖ ∧
      ‖A/B‖<(1/2 : ℝ)*(1/(refined : ℝ)) ∧
      ∀ u : ℂ,‖u‖≤1/(refined : ℝ) →
        J*A+(J*B)*u+(J*C)*u^2+(J*D)*u^3+(J*E)*u^4=0 → ‖u+J*A‖≤1/(errorDen : ℝ) := by
  let H := jetOperations_relates 8 bases width scale ha hb hc hd ha2 hs
  let zero := Jet.constant 8 bases scale (Poly.constant (0,0))
  let ts := quadraticRootTerms o cs U V
  have hzero : Nonempty (zero.Realizes 8 bases width scale (fun _ _ => 0)) :=
    ⟨Jet.Realizes.constant 8 (realizes_zero bases width) (Powers.value_pos bases _ ha hb hc hd) hs⟩
  have hmodel (i : ℕ) : Nonempty ((ts.getD i zero).Realizes 8 bases width scale (rootFunctionTerm fs i)) :=
    H.getD hm hzero i
  obtain ⟨m0⟩ := hmodel 0
  obtain ⟨m1⟩ := hmodel 1
  obtain ⟨m2⟩ := hmodel 2
  obtain ⟨m3⟩ := hmodel 3
  obtain ⟨m4⟩ := hmodel 4
  have hlist : quadraticRootCondition scale r k refined errorDen
      [ts.getD 0 zero,ts.getD 1 zero,ts.getD 2 zero,ts.getD 3 zero,ts.getD 4 zero]=true := by
    simpa only [ts,quadraticRootTerms,List.getD_cons_zero,List.getD_cons_succ] using hcheck
  exact quadratic_condition_of_models _ _ _ _ _ _ _ _ _ _ hlist m0 m1 m2 m3 m4
    η hη z hz A B C D E J he0 he1 he2 he3 he4

#print axioms quadratic_condition_of_list_models
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
