module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row17.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row17.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row17.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 13) : packedNumericTest (RowCases.Row17.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (Lowner.Banded.Root.Row17.leaves.get j) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row17.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row17.leaves.get j))
    (RowCases.Row17.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.V (.param 1)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.V (.const (-50/503))) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.V (.param 3)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.V (.const (649/503))) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.reW (.param 2)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.imW (.param 3)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.imW (.param 1)) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row17.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.Phase true=true
    exact FastLeafChecks.Row17.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row17.kernelCache Lowner.Banded.Root.Row17.geometry
      (.L) Lowner.Banded.Root.Row17.boxLo Lowner.Banded.Root.Row17.boxHi RowCases.Row17.LevelRaw false=true
    exact FastLeafChecks.Row17.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row17Values
