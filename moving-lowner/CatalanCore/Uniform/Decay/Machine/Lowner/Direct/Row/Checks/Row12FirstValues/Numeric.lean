module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstValues.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row12First.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row12First.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row12First.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12FirstValues
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row12First.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (Lowner.Banded.Root.Row12First.leaves.get j) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row12First.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row12First.leaves.get j))
    (RowCases.Row12First.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.V (.const (-1/7))) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.V (.const (-1/25))) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.V (.const (8/7))) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row12First.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.Phase true=true
    exact FastLeafChecks.Row12First.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row12First.kernelCache Lowner.Banded.Root.Row12First.geometry
      (.L) Lowner.Banded.Root.Row12First.boxLo Lowner.Banded.Root.Row12First.boxHi RowCases.Row12First.LevelRaw false=true
    exact FastLeafChecks.Row12First.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row12FirstValues
