module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row5Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row5.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row5.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row5.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row5Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row5.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (Lowner.Banded.Root.Row5.leaves.get j) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row5.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row5.leaves.get j))
    (RowCases.Row5.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.V (.const (-15/118))) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.V (.const (-2/63))) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.V (.const (101/87))) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row5.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.Phase true=true
    exact FastLeafChecks.Row5.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row5.kernelCache Lowner.Banded.Root.Row5.geometry
      (.L) Lowner.Banded.Root.Row5.boxLo Lowner.Banded.Root.Row5.boxHi RowCases.Row5.LevelRaw false=true
    exact FastLeafChecks.Row5.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row5Values
