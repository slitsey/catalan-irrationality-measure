module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row14.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row14.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row14.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row14.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (Lowner.Banded.Root.Row14.leaves.get j) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row14.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row14.leaves.get j))
    (RowCases.Row14.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.V (.const (-4/27))) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.V (.const (-7/211))) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.V (.const (241/213))) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row14.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.Phase true=true
    exact FastLeafChecks.Row14.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row14.kernelCache Lowner.Banded.Root.Row14.geometry
      (.L) Lowner.Banded.Root.Row14.boxLo Lowner.Banded.Root.Row14.boxHi RowCases.Row14.LevelRaw false=true
    exact FastLeafChecks.Row14.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14Values
