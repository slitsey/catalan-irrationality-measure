module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row6Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row6.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row6.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row6.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row6Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row6.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (Lowner.Banded.Root.Row6.leaves.get j) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row6.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row6.leaves.get j))
    (RowCases.Row6.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.V (.const (-13/96))) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.V (.const (-13/238))) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.V (.const (39/32))) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row6.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.Phase true=true
    exact FastLeafChecks.Row6.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row6.kernelCache Lowner.Banded.Root.Row6.geometry
      (.L) Lowner.Banded.Root.Row6.boxLo Lowner.Banded.Root.Row6.boxHi RowCases.Row6.LevelRaw false=true
    exact FastLeafChecks.Row6.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row6Values
