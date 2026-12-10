module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row10Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row10.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row10.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row10.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 14) : packedNumericTest (RowCases.Row10.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (Lowner.Banded.Root.Row10.leaves.get j) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row10.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row10.leaves.get j))
    (RowCases.Row10.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.V (.const (-16/113))) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.V (.const (-5/98))) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.V (.const (9/8))) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row10.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.Phase true=true
    exact FastLeafChecks.Row10.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row10.kernelCache Lowner.Banded.Root.Row10.geometry
      (.L) Lowner.Banded.Root.Row10.boxLo Lowner.Banded.Root.Row10.boxHi RowCases.Row10.LevelRaw false=true
    exact FastLeafChecks.Row10.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row10Values
