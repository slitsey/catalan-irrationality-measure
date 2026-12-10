module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetVariable
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetLinear

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

structure ParameterFunctions (n : ℕ) where
  v0 : (Fin n → ℝ) → ℂ → ℂ
  v1 : (Fin n → ℝ) → ℂ → ℂ
  v2 : (Fin n → ℝ) → ℂ → ℂ
  v3 : (Fin n → ℝ) → ℂ → ℂ
  w : (Fin n → ℝ) → ℂ → ℂ
  yw : (Fin n → ℝ) → ℂ → ℂ

noncomputable def constantValue (bases : Powers) (den : Powers) (a : ℤ×ℤ) : ℂ :=
  GaussianInt.toComplex (⟨a.1,a.2⟩:GaussianInt)/(den.value bases:ℂ)

noncomputable def parameterFunctions (bases : Powers) (coords : List ℤ) (delta : ℕ) : ParameterFunctions 8 :=
  let den : Powers := ⟨0,0,0,1⟩
  let r0 := constantValue bases den ((delta:ℕ),0)
  let r := constantValue bases den ((5*delta:ℕ),0)
  let ir := constantValue bases den (0,(5*delta:ℕ))
  let c := fun i => constantValue bases den (coords[i]!,0)
  let wc := constantValue bases den (coords[6]!,coords[7]!)
  let yc := constantValue bases den (coords[8]!,coords[9]!)
  ⟨(fun η _ => c 0+(η 0:ℂ)*r0),
    (fun η _ => c 1+(η 1:ℂ)*r),(fun η _ => c 2+(η 2:ℂ)*r),(fun η _ => c 3+(η 3:ℂ)*r),
    (fun η _ => (wc+(η 4:ℂ)*r)+(constantValue bases ⟨0,0,0,0⟩ (0,0)+(η 5:ℂ)*ir)),
    (fun η _ => (yc+(η 6:ℂ)*r)+(constantValue bases ⟨0,0,0,0⟩ (0,0)+(η 7:ℂ)*ir))⟩

noncomputable def constant_variable_model (n : ℕ) (bases : Powers) (width scale : ℕ)
    (a r : ℤ×ℤ) (den : Powers) (j : Fin n)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (hs : 0<scale) :
    (Jet.variable n bases scale (Poly.constant a den) (Poly.constant r den) j.val).Realizes n bases width scale
      (fun η _ => constantValue bases den a+(η j:ℂ)*constantValue bases den r) :=
  Jet.Realizes.variable (realizes_constant bases width a den) (realizes_constant bases width r den)
    (Powers.value_pos bases den ha hb hc hd) (Powers.value_pos bases den ha hb hc hd) hs j

theorem parameterJets_meaning (bases : Powers) (width scale : ℕ) (coords : List ℤ) (delta : ℕ)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (hs : 0<scale) :
    let p := parameterJets bases width scale coords delta
    let f := parameterFunctions bases coords delta
    Nonempty (p.v0.Realizes 8 bases width scale f.v0) ∧
    Nonempty (p.v1.Realizes 8 bases width scale f.v1) ∧
    Nonempty (p.v2.Realizes 8 bases width scale f.v2) ∧
    Nonempty (p.v3.Realizes 8 bases width scale f.v3) ∧
    Nonempty (p.w.Realizes 8 bases width scale f.w) ∧
    Nonempty (p.yw.Realizes 8 bases width scale f.yw) := by
  let den : Powers := ⟨0,0,0,1⟩
  have hv (i : Fin 8) (c r : ℤ×ℤ) := constant_variable_model 8 bases width scale c r den i ha hb hc hd hs
  have hi (i : Fin 8) := constant_variable_model 8 bases width scale (0,0) (0,(5*delta:ℕ)) ⟨0,0,0,0⟩ i ha hb hc hd hs
  -- Imaginary radii use the common scale denominator, while their zero centre has denominator one.
  have him (i : Fin 8) := Jet.Realizes.variable
    (realizes_constant bases width (0,0) ⟨0,0,0,0⟩)
    (realizes_constant bases width (0,(5*delta:ℕ)) den)
    (Powers.value_pos bases _ ha hb hc hd) (Powers.value_pos bases _ ha hb hc hd) hs i
  exact ⟨⟨hv 0 (coords[0]!,0) ((delta:ℕ),0)⟩,
    ⟨hv 1 (coords[1]!,0) ((5*delta:ℕ),0)⟩,⟨hv 2 (coords[2]!,0) ((5*delta:ℕ),0)⟩,
    ⟨hv 3 (coords[3]!,0) ((5*delta:ℕ),0)⟩,
    ⟨(hv 4 (coords[6]!,coords[7]!) ((5*delta:ℕ),0)).add ha hb hc hd (him 5)⟩,
    ⟨(hv 6 (coords[8]!,coords[9]!) ((5*delta:ℕ),0)).add ha hb hc hd (him 7)⟩⟩

#print axioms parameterJets_meaning
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
