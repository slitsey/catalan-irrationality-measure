module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ProgramRelation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.QuarticSource
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RepresentationHorner
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetConstant
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetProduct
public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetNormalize

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def functionOperations (bases : Powers) : Operations (ℂ → ℂ) where
  constant := fun a den _ => GaussianInt.toComplex (⟨a.1,a.2⟩:GaussianInt)/(den.value bases:ℂ)
  add := fun f g z => f z+g z
  neg := fun f z => -f z
  mul := fun f g z => f z*g z
  coordinate := fun z => (z+z⁻¹)/4
  normalize := id

noncomputable def parameterOperations (n : ℕ) (bases : Powers) : Operations ((Fin n → ℝ) → ℂ → ℂ) where
  constant := fun a den _ _ => GaussianInt.toComplex (⟨a.1,a.2⟩:GaussianInt)/(den.value bases:ℂ)
  add := fun f g η z => f η z+g η z
  neg := fun f η z => -f η z
  mul := fun f g η z => f η z*g η z
  coordinate := fun _ z => (z+z⁻¹)/4
  normalize := id

theorem polyOperations_relates (bases : Powers) (width : ℕ)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (ha2 : bases.a=2) :
    (polyOperations bases width).Relates (functionOperations bases) (Realizes bases width) where
  constant := fun a den => realizes_constant bases width a den
  add := fun hp hq => hp.add ha hb hc hd hq
  neg := fun hp => hp.neg
  mul := fun hp hq => hp.mul hq
  coordinate := realizes_halfCoordinate bases width ha2
  normalize := fun hp => hp

theorem jetOperations_relates (n : ℕ) (bases : Powers) (width scale : ℕ)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (ha2 : bases.a=2)
    (hs : 0<scale) :
    (Jet.operations n bases width scale).Relates (parameterOperations n bases)
      (fun p f => Nonempty (p.Realizes n bases width scale f)) where
  constant := by
    intro a den
    exact ⟨Jet.Realizes.constant n (realizes_constant bases width a den)
      (Powers.value_pos bases _ ha hb hc hd) hs⟩
  add := by
    rintro _ _ _ _ ⟨hp⟩ ⟨hq⟩
    exact ⟨hp.add ha hb hc hd hq⟩
  neg := by
    rintro _ _ ⟨hp⟩
    exact ⟨hp.neg⟩
  mul := by
    rintro _ _ _ _ ⟨hp⟩ ⟨hq⟩
    exact ⟨hp.mul ha hb hc hd hs hq⟩
  coordinate := ⟨Jet.Realizes.constant n (realizes_halfCoordinate bases width ha2)
    (Powers.value_pos bases _ ha hb hc hd) hs⟩
  normalize := by
    rintro _ _ ⟨hp⟩
    exact ⟨hp.normalize ha hb hc hd hs⟩

#print axioms polyOperations_relates
#print axioms jetOperations_relates
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
