module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row9Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row9.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row9.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row9.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row9Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 13) : packedNumericTest (RowCases.Row9.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (Lowner.Banded.Root.Row9.leaves.get j) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row9.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row9.leaves.get j))
    (RowCases.Row9.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.V (.param 1)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.V (.const (-12/253))) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.V (.param 3)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.V (.const (44/39))) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.reW (.param 2)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.imW (.param 3)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.imW (.param 1)) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row9.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.Phase true=true
    exact FastLeafChecks.Row9.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row9.kernelCache Lowner.Banded.Root.Row9.geometry
      (.L) Lowner.Banded.Root.Row9.boxLo Lowner.Banded.Root.Row9.boxHi RowCases.Row9.LevelRaw false=true
    exact FastLeafChecks.Row9.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row9Values
