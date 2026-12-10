module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheckFacts
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ArithmeticMeaning

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def rootFunctionTerm (fs : List ((Fin 8 → ℝ) → ℂ → ℂ)) (i : ℕ) :
    (Fin 8 → ℝ) → ℂ → ℂ := fs.getD i (fun _ _ => 0)

theorem rootCheck_model_norms {bases : Powers} {width scale : ℕ} {d : Normalized}
    {params : ParameterJets} {input : RootInput}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (ha2 : bases.a=2)
    (hcheck : rootCheck bases width scale d params input=true)
    (fs : List ((Fin 8 → ℝ) → ℂ → ℂ))
    (hm : List.Forall₂ (fun p f => Nonempty (p.Realizes 8 bases width scale f))
      (rootJets bases width scale d params input) fs)
    (η : Fin 8 → ℝ) (hη : ∀ i, |η i|≤1) (z : ℂ) (hz : ‖z‖=1) :
    let ts := rootJets bases width scale d params input
    let t := rootTerm bases scale ts
    ‖rootFunctionTerm fs 0 η z‖≤((t 0).fineBound bases width scale:ℝ)/(scale:ℝ) ∧
    ‖rootFunctionTerm fs 1 η z‖≤((t 1).fineBound bases width scale:ℝ)/(scale:ℝ) ∧
    ‖rootFunctionTerm fs 2 η z‖≤((t 2).coarseBound bases width scale:ℝ)/(scale:ℝ) ∧
    ‖rootFunctionTerm fs 3 η z‖≤((t 3).coarseBound bases width scale:ℝ)/(scale:ℝ) ∧
    ‖rootFunctionTerm fs 4 η z‖≤((t 4).coarseBound bases width scale:ℝ)/(scale:ℝ) := by
  obtain ⟨_,_,h0,h1,h2,h3,h4,hS,_⟩ := rootCheck_conditions hcheck
  let H := jetOperations_relates 8 bases width scale ha hb hc hd ha2 hS
  have hzero : Nonempty ((Jet.constant 8 bases scale (Poly.constant (0,0))).Realizes
      8 bases width scale (fun _ _ => 0)) :=
    ⟨Jet.Realizes.constant 8 (realizes_zero bases width)
      (Powers.value_pos bases _ ha hb hc hd) hS⟩
  have hmodel (i : ℕ) : Nonempty ((rootTerm bases scale
      (rootJets bases width scale d params input) i).Realizes 8 bases width scale (rootFunctionTerm fs i)) :=
    H.getD hm hzero i
  obtain ⟨m0⟩ := hmodel 0
  obtain ⟨m1⟩ := hmodel 1
  obtain ⟨m2⟩ := hmodel 2
  obtain ⟨m3⟩ := hmodel 3
  obtain ⟨m4⟩ := hmodel 4
  exact ⟨m0.norm_le_fineBound ha hb hc hd hS h0 η hη z hz,
    m1.norm_le_fineBound ha hb hc hd hS h1 η hη z hz,
    m2.norm_le_coarseBound hS (Powers.value_pos bases _ ha hb hc hd) h2 η hη z hz,
    m3.norm_le_coarseBound hS (Powers.value_pos bases _ ha hb hc hd) h3 η hη z hz,
    m4.norm_le_coarseBound hS (Powers.value_pos bases _ ha hb hc hd) h4 η hη z hz⟩

#print axioms rootCheck_model_norms
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
