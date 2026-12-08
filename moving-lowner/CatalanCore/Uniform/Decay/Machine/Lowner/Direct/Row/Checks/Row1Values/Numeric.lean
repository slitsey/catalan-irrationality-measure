module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row1.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row1.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row1.VHead2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row1.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row1.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row1.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row1.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row1.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row1.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row1.LevelRaw
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FiniteReceipt
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1Values
open Lowner Lowner.Numbers.Box SolveAux
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 10) : packedNumericTest (RowCases.Row1.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (Lowner.Banded.Root.Row1.leaves.get j) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row1.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row1.leaves.get j))
    (RowCases.Row1.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row1.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.V (.const (-12/91))) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row1.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.V (.const (-13/180))) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.VHead2 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row1.VHead2.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row1.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row1.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.V (.const (107/80))) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row1.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row1.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row1.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.Phase true=true
    exact FastLeafChecks.Row1.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row1.kernelCache Lowner.Banded.Root.Row1.geometry
      (.L) Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi RowCases.Row1.LevelRaw false=true
    exact FastLeafChecks.Row1.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1Values
