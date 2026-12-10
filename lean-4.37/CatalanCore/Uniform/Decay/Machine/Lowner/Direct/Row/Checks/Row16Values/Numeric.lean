module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row16Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row16.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row16.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row16.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 13) : packedNumericTest (RowCases.Row16.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (Lowner.Banded.Root.Row16.leaves.get j) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row16.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row16.leaves.get j))
    (RowCases.Row16.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.V (.param 1)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.V (.const (-23653/158710))) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.V (.param 3)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.V (.const (1663/1345))) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.reW (.param 2)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.imW (.param 3)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.imW (.param 1)) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row16.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.Phase true=true
    exact FastLeafChecks.Row16.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row16.kernelCache Lowner.Banded.Root.Row16.geometry
      (.L) Lowner.Banded.Root.Row16.boxLo Lowner.Banded.Root.Row16.boxHi RowCases.Row16.LevelRaw false=true
    exact FastLeafChecks.Row16.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row16Values
