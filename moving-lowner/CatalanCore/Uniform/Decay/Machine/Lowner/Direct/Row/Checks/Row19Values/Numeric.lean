module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Values.Guards
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row19.VJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row19.VHead1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row19.VZero
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row19.VOne
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row19.VE
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row19.ProbeW
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Row19.HeightJ
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row19.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Row19.LevelRaw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Values
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem numeric_checked (j : Fin 9) : packedNumericTest (RowCases.Row19.integrals j)
    (KernelCache.fastFactors 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (Lowner.Banded.Root.Row19.leaves.get j) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi)
    (leafImaginary (Lowner.Banded.Root.Row19.leaves.get j)) (leafNegate (Lowner.Banded.Root.Row19.leaves.get j))
    (RowCases.Row19.intervals j)=true := by
  fin_cases j
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.V (.param 2)) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.VJ false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row19.VJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.V (.const (-8/167))) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.VHead1 false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row19.VHead1.checked
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.V (.const 0)) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.VZero false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row19.VZero.checked
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.V (.const 1)) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.VOne false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row19.VOne.checked
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.V (.const (113/100))) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.VE false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row19.VE.checked
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.reW (.param 4)) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.ProbeW false=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row19.ProbeW.checked
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.imW (.param 2)) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.HeightJ true=true
    exact finiteFastReceipt _ _ _ _ _ _ _ _ (Eq.refl true) LeafChecks.Row19.HeightJ.checked
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.imPhaseInf) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.Phase true=true
    exact FastLeafChecks.Row19.Phase.checked
  · change fastCertificateLeafCheck 100 RowCases.Row19.kernelCache Lowner.Banded.Root.Row19.geometry
      (.L) Lowner.Banded.Root.Row19.boxLo Lowner.Banded.Root.Row19.boxHi RowCases.Row19.LevelRaw false=true
    exact FastLeafChecks.Row19.LevelRaw.checked
#print axioms numeric_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19Values
