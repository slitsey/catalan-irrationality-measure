module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row7Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row7.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row7.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row7.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row7Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row7.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (Lowner.Banded.Root.Row7.leaves.get j) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row7.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row7.leaves.get j))
    (RowCases.Row7.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.V (.const (-36/251))) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.V (.const (-6/119))) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.V (.const (32/27))) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row7.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.Phase true=true
    exact FastLeafChecks.Row7.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row7.kernelCache Lowner.Banded.Root.Row7.geometry
      (.L) Lowner.Banded.Root.Row7.boxLo Lowner.Banded.Root.Row7.boxHi RowCases.Row7.LevelRaw false=true
    exact FastLeafChecks.Row7.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row7Values
