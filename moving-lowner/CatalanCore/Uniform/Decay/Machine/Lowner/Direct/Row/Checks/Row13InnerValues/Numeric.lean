module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerValues.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row13Inner.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row13Inner.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row13Inner.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerValues
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row13Inner.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (Lowner.Banded.Root.Row13Inner.leaves.get j) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row13Inner.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row13Inner.leaves.get j))
    (RowCases.Row13Inner.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.V (.const (-1/7))) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.V (.const (-5/116))) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.V (.const (8/7))) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row13Inner.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.Phase true=true
    exact FastLeafChecks.Row13Inner.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row13Inner.kernelCache Lowner.Banded.Root.Row13Inner.geometry
      (.L) Lowner.Banded.Root.Row13Inner.boxLo Lowner.Banded.Root.Row13Inner.boxHi RowCases.Row13Inner.LevelRaw false=true
    exact FastLeafChecks.Row13Inner.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13InnerValues
