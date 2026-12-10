module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.RootTimeBounds
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.UnitData
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Arithmetic Unit

theorem unit_normalized_rep : NormalizedRep CatalanCore.GNV.g239 unitBases 1024 unitNormalized := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    apply (curveRealizes_constant _ _ _ _).congr <;>
    intro s hs <;>
    norm_num [unitNormalized,unitBases,Powers.value,GaussianInt.toComplex_def',
      AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2,
      CatalanCore.GNV.g239]

theorem unit_path_rep : PathRep unitBases 1024 unitPath := by
  refine ⟨?_,?_,?_⟩ <;>
    apply (curveRealizes_constant _ _ _ _).congr <;>
    intro s hs <;>
    norm_num [unitPath,Powers.value,GaussianInt.toComplex_def']

theorem unit_scale_eq : unitScale = nodeListScale.toNat := by rfl

theorem g239_a3_bound : ‖(AlgebraicData.a3 CatalanCore.GNV.g239 : ℂ)‖ ≤ 3/2 := by
  norm_num [AlgebraicData.a3,CatalanCore.GNV.g239]

theorem g239_beta_bound : ‖(AlgebraicData.beta CatalanCore.GNV.g239 : ℂ)‖ ≤ 5/4 := by
  norm_num [AlgebraicData.beta,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
#print axioms unit_normalized_rep
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
