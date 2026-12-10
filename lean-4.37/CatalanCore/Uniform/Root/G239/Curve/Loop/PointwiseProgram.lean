module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarProgram
public import CatalanCore.Uniform.Root.G239.Curve.Loop.TaylorTermRelation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def pointwiseOperations {T : Type*} (bases : Powers) (coordinate : T → ℂ) : Operations (T → ℂ) where
  constant := fun a den _ => GaussianInt.toComplex (⟨a.1,a.2⟩:GaussianInt)/(den.value bases:ℂ)
  add := fun f g t => f t+g t
  neg := fun f t => -f t
  mul := fun f g t => f t*g t
  coordinate := coordinate
  normalize := id

def unitOperations : Operations Unit where
  constant := fun _ _ => ()
  add := fun _ _ => ()
  neg := fun _ => ()
  mul := fun _ _ => ()
  coordinate := ()
  normalize := id

noncomputable def constantNormalized {T : Type*} (d : NormalizedData ℂ) : NormalizedData (T → ℂ) :=
  ⟨fun _ => d.a1,fun _ => d.a2,fun _ => d.a3,fun _ => d.b1,fun _ => d.b2⟩

theorem pointwiseOperations_evaluate {T : Type*} (bases : Powers) (coordinate : T → ℂ) (t : T) :
    (pointwiseOperations bases coordinate).Relates (scalarOperations bases (coordinate t)) (fun f a => f t=a) where
  constant := fun _ _ => rfl
  add := fun h₁ h₂ => by simp only [pointwiseOperations,scalarOperations]; rw [h₁,h₂]
  neg := fun h₁ => by simp only [pointwiseOperations,scalarOperations]; rw [h₁]
  mul := fun h₁ h₂ => by simp only [pointwiseOperations,scalarOperations]; rw [h₁,h₂]
  coordinate := rfl
  normalize := fun h => h

theorem continuous_pointwiseOperations {T : Type*} [TopologicalSpace T] (bases : Powers)
    (coordinate : T → ℂ) (hc : Continuous coordinate) :
    (pointwiseOperations bases coordinate).Relates unitOperations (fun f _ => Continuous f) where
  constant := fun _ _ => continuous_const
  add := fun h₁ h₂ => h₁.add h₂
  neg := fun h₁ => h₁.neg
  mul := fun h₁ h₂ => h₁.mul h₂
  coordinate := hc
  normalize := fun h => h

#print axioms continuous_pointwiseOperations
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
