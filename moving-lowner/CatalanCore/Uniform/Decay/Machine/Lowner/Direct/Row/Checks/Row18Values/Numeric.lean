module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row18Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.VProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.VProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.HeightProbeLeft
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.HeightProbeRight
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row18.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row18.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row18.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 13) : packedNumericTest (RowCases.Row18.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (Lowner.Banded.Root.Row18.leaves.get j) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row18.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row18.leaves.get j))
    (RowCases.Row18.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.V (.const (-27200/407543))) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.V (.param 4)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.VProbeLeft false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.VProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.V (.param 5)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.VProbeRight false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.VProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.V (.const (3703/3209))) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.imW (.param 4)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.HeightProbeLeft true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.HeightProbeLeft.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.imW (.param 5)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.HeightProbeRight true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.HeightProbeRight.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row18.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.Phase true=true
    exact FastLeafChecks.Row18.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row18.kernelCache Lowner.Banded.Root.Row18.geometry
      (.L) Lowner.Banded.Root.Row18.boxLo Lowner.Banded.Root.Row18.boxHi RowCases.Row18.LevelRaw false=true
    exact FastLeafChecks.Row18.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row18Values
