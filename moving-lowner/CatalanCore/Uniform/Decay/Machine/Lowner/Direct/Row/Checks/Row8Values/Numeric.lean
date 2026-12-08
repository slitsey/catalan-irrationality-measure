module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row8.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row8.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row8.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 13) : packedNumericTest (RowCases.Row8.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (Lowner.Banded.Root.Row8.leaves.get j) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row8.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row8.leaves.get j))
    (RowCases.Row8.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.V (.param 1)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.V (.const (-9/43))) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.V (.param 3)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.V (.const (95/82))) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.reW (.param 2)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.imW (.param 3)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.imW (.param 1)) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row8.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.Phase true=true
    exact FastLeafChecks.Row8.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row8.kernelCache Lowner.Banded.Root.Row8.geometry
      (.L) Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi RowCases.Row8.LevelRaw false=true
    exact FastLeafChecks.Row8.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8Values
