module
public import CatalanCore.Uniform.Root.ClassDRow16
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

-- Expected value came first from Row16Expected1.lean; exact record comparison MATCH.
def classDRow16KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-26046263697533957]).headD 0)
    ((raw_ints% [9077059067076000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow16_kernel :
    classIntegrateC (translatedType.conductor classDRow16Design)
      (translatedType.template classDRow16Design.compile)
      (translatedType.window classDRow16Design)=some classDRow16KernelValue := by
  apply classIntegrateC_of_orderOne_sorted classDRow16Design ⟨159/1504,[(1,23653/177472)]⟩
    (classDRow16_covers) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem classDRow16_m01  (N0 : ℕ) (center : ℝ) 

    {Decay rho mu lo hi : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow16Design) N0 center
        (translatedDesignM01Polynomial classDRow16Design classDRow16_covers N0))
      (armScale classDRow16Design) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow16Design) N0 center
        (translatedDesignM01Polynomial classDRow16Design classDRow16_covers N0))
      (armScale classDRow16Design) mu lo hi) :
    TranslatedM01Conclusion classDRow16Design (translatedType.window classDRow16Design) N0 center
      (translatedDesignM01Polynomial classDRow16Design classDRow16_covers N0)
      (translatedType.rootValue classDRow16Design classDRow16KernelValue).eval Decay rho mu lo hi := by
  exact classDRow16_kernel_to_m01 N0 center classDRow16KernelValue
    classDRow16_kernel hDecay hNV

#print axioms classDRow16_kernel
#print axioms classDRow16_m01
end CatalanCore.Uniform.ClassD
