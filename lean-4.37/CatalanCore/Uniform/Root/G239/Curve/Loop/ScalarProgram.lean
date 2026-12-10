module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ArithmeticMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.NodeTaylor
public import CatalanCore.Uniform.Root.G239.Curve.Coefficients

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Root.G239.Curve

noncomputable def scalarOperations (bases : Powers) (x : ℂ) : Operations ℂ where
  constant := fun a den => GaussianInt.toComplex (⟨a.1,a.2⟩:GaussianInt)/(den.value bases:ℂ)
  add := (·+·)
  neg := Neg.neg
  mul := (·*·)
  coordinate := x
  normalize := id

theorem functionOperations_evaluate (bases : Powers) (z : ℂ) :
    (functionOperations bases).Relates (scalarOperations bases ((z+z⁻¹)/4)) (fun f c => f z=c) where
  constant := fun _ _ => rfl
  add := fun h₁ h₂ => by simp only [functionOperations,scalarOperations]; rw [h₁,h₂]
  neg := fun h₁ => by simp only [functionOperations,scalarOperations]; rw [h₁]
  mul := fun h₁ h₂ => by simp only [functionOperations,scalarOperations]; rw [h₁,h₂]
  coordinate := rfl
  normalize := fun h => h

theorem parameterOperations_evaluate (n : ℕ) (bases : Powers) (η : Fin n → ℝ) (z : ℂ) :
    (parameterOperations n bases).Relates (scalarOperations bases ((z+z⁻¹)/4)) (fun f c => f η z=c) where
  constant := fun _ _ => rfl
  add := fun h₁ h₂ => by simp only [parameterOperations,scalarOperations]; rw [h₁,h₂]
  neg := fun h₁ => by simp only [parameterOperations,scalarOperations]; rw [h₁]
  mul := fun h₁ h₂ => by simp only [parameterOperations,scalarOperations]; rw [h₁,h₂]
  coordinate := rfl
  normalize := fun h => h

theorem scalar_horner (bases : Powers) (x t : ℂ) (cs : List ℂ) :
    Program.horner (scalarOperations bases x) t cs=(hornerPolynomial cs).eval t := by
  induction cs with
  | nil => simp [Program.horner,scalarOperations,Operations.integer,Powers.value,GaussianInt.toComplex_def',hornerPolynomial]
  | cons c cs ih => simpa only [Program.horner,scalarOperations,hornerPolynomial,eval_add,eval_C,eval_mul,eval_X] using congrArg (fun a => c+t*a) ih

theorem scalar_nodeTaylor (bases : Powers) (x t w : ℂ) (cs : List ℂ) :
    Program.nodeTaylor (scalarOperations bases x) t w cs=Loop.nodeTaylor t w cs := by
  induction cs with
  | nil => simp [Program.nodeTaylor,scalarOperations,Operations.integer,Powers.value,GaussianInt.toComplex_def',Loop.nodeTaylor]
  | cons c cs ih =>
    simp only [Program.nodeTaylor,Loop.nodeTaylor]
    rw [ih]
    rfl

noncomputable def algebraicNormalized (P : CatalanMeasure.Parametric.Parameters) : NormalizedData ℂ :=
  ⟨AlgebraicData.a1 P,AlgebraicData.a2 P,AlgebraicData.a3 P,AlgebraicData.b1 P,AlgebraicData.b2 P⟩

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
