module
public import CatalanCore.Uniform.Root.ClassDRow15
public import CatalanCore.Uniform.Content.Machine.OrderOneReduction
public import CatalanMeasure.CellCert.RawInts
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity
-- C-RUNREST-ADMIT forecast: R2 measured14s and1.8GB perinstance.

-- Expected value came first from Row15Expected1.lean; exact record comparison MATCH.
def classDRow15QuarterKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-126168178273507]).headD 0)
    ((raw_ints% [36156103708725]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow15Quarter_kernel :
    classIntegrateC (translatedType.conductor (classDRow15Design (1/4)))
      (translatedType.template (classDRow15Design (1/4)).compile)
      (translatedType.window (classDRow15Design (1/4)))=some classDRow15QuarterKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow15Design (1/4)) ⟨(13/147)/(1+13/147),[(1,(1/5)/(1+13/147))]⟩
    (classDRow15_covers (1/4) (by exact Or.inl rfl)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


#print axioms classDRow15Quarter_kernel
/-- Equal standalone sibling result; no new large literals. -/
def classDRow15ThreeQuartersKernelValue : ClosedExpr := classDRow15QuarterKernelValue

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow15ThreeQuarters_kernel :
    classIntegrateC (translatedType.conductor (classDRow15Design (3/4)))
      (translatedType.template (classDRow15Design (3/4)).compile)
      (translatedType.window (classDRow15Design (3/4)))=some classDRow15ThreeQuartersKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow15Design (3/4)) ⟨(13/147)/(1+13/147),[(1,(1/5)/(1+13/147))]⟩
    (classDRow15_covers (3/4) (by exact Or.inr rfl)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


#print axioms classDRow15ThreeQuarters_kernel
end CatalanCore.Uniform.ClassD
