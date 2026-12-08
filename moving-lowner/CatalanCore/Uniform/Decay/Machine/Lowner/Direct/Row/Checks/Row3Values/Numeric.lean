module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row3Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row3.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row3.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row3.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row3Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row3.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (Lowner.Banded.Root.Row3.leaves.get j) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row3.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row3.leaves.get j))
    (RowCases.Row3.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.V (.const (-15/118))) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.V (.const (-15/236))) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.V (.const (101/87))) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row3.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.Phase true=true
    exact FastLeafChecks.Row3.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row3.kernelCache Lowner.Banded.Root.Row3.geometry
      (.L) Lowner.Banded.Root.Row3.boxLo Lowner.Banded.Root.Row3.boxHi RowCases.Row3.LevelRaw false=true
    exact FastLeafChecks.Row3.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row3Values
