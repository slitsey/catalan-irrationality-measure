module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row4.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row4.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row4.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row4.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (Lowner.Banded.Root.Row4.leaves.get j) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row4.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row4.leaves.get j))
    (RowCases.Row4.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.V (.const (-15/118))) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.V (.const (-2/63))) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.V (.const (101/87))) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row4.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.Phase true=true
    exact FastLeafChecks.Row4.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row4.kernelCache Lowner.Banded.Root.Row4.geometry
      (.L) Lowner.Banded.Root.Row4.boxLo Lowner.Banded.Root.Row4.boxHi RowCases.Row4.LevelRaw false=true
    exact FastLeafChecks.Row4.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row4Values
