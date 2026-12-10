module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.CompactTransport

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LogNorm
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensPrimitive
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootInfinity
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def referencePotential (C : Curve CatalanCore.GNV.g239) (k : Fin 4) (z : ℂ) : ℝ :=
  (C.g k z).re +
    (![AlgebraicData.a1 CatalanCore.GNV.g239*Real.log ‖z+Complex.I‖-
        (21/232:ℝ)*Real.log ‖z+Beta.sqUpper z‖+(15/232:ℝ)*Real.log ‖z-1‖-
        AlgebraicData.a3 CatalanCore.GNV.g239*Real.log ‖z‖,
      AlgebraicData.beta CatalanCore.GNV.g239*Real.log ‖z+Complex.I‖+
        (21/232:ℝ)*Real.log ‖z+Beta.sqUpper z‖+(15/232:ℝ)*Real.log ‖z-1‖-
        AlgebraicData.a3 CatalanCore.GNV.g239*Real.log ‖z‖,
      0,Real.log ‖z+Complex.I‖] : Fin 4 → ℝ) k

noncomputable def referenceInfinityOffset : Fin 4 → ℝ :=
  ![-(21/232:ℝ)*Real.log 2,(21/232:ℝ)*Real.log 2,0,0]

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

