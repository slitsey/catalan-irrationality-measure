module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootModels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootContinuity
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.GNV

noncomputable def heightPathCoefficients (active : Bool) (d : AlgebraicData g239) (s : ℝ) : List ℂ :=
  let o := scalarOperations unitBases ((s-1/2 : ℝ) : ℂ)
  let cs := Program.sourceCoefficients o (algebraicNormalized g239) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  if active then quadraticTransformed o cs (-2) (1/2) d.w d.yw else quadraticRegular o cs (-2) (1/2) d.w

theorem height_root_functions_coordinate (active : Bool) (t : NodeParameter)
    (η : Fin 8 → ℝ) (z : ℂ) (s : ℝ) (hcoord : (z+z⁻¹)/4=((s-1/2 : ℝ) : ℂ))
    (hv0 : heightParameterFunctions.v0 η z=((familyData t).v 0 : ℂ))
    (hv1 : heightParameterFunctions.v1 η z=((familyData t).v 1 : ℂ))
    (hv2 : heightParameterFunctions.v2 η z=((familyData t).v 2 : ℂ))
    (hv3 : heightParameterFunctions.v3 η z=((familyData t).v 3 : ℂ))
    (hw : heightParameterFunctions.w η z=(familyData t).w)
    (hy : heightParameterFunctions.yw η z=(familyData t).yw) :
    List.Forall₂ (fun f c => f η z=c) (heightRootFunctions active)
      (heightPathCoefficients active (familyData t) s) := by
  have H := parameterOperations_evaluate 8 unitBases η z
  rw [hcoord] at H
  have hsource := H.sourceCoefficients (d:=normalizedFunctions) (e:=algebraicNormalized g239)
    (a0:=heightParameterFunctions.v0) (a1:=heightParameterFunctions.v1)
    (a2:=heightParameterFunctions.v2) (a3:=heightParameterFunctions.v3)
    (b0:=((familyData t).v 0 : ℂ)) (b1:=((familyData t).v 1 : ℂ))
    (b2:=((familyData t).v 2 : ℂ)) (b3:=((familyData t).v 3 : ℂ))
    rfl rfl rfl rfl rfl hv0 hv1 hv2 hv3
  cases active
  · have ht := quadraticRegular_relates H
      (a:=fun (_ : Fin 8 → ℝ) (_ : ℂ) => (-2 : ℂ))
      (b:=fun (_ : Fin 8 → ℝ) (_ : ℂ) => (1/2 : ℂ))
      (w:=heightParameterFunctions.w) (a':=(-2 : ℂ)) (b':=(1/2 : ℂ))
      (w':=(familyData t).w) (cs:=heightSourceFunctions)
      (ds:=Program.sourceCoefficients (scalarOperations unitBases ((s-1/2 : ℝ) : ℂ))
        (algebraicNormalized g239) ((familyData t).v 0) ((familyData t).v 1)
        ((familyData t).v 2) ((familyData t).v 3))
      rfl rfl hw hsource
    simpa only [heightRootFunctions,heightRegularFunctions,heightPathCoefficients,
      Bool.false_eq_true,ite_false] using ht
  · have ht := quadraticTransformed_relates H
      (a:=fun (_ : Fin 8 → ℝ) (_ : ℂ) => (-2 : ℂ))
      (b:=fun (_ : Fin 8 → ℝ) (_ : ℂ) => (1/2 : ℂ))
      (w:=heightParameterFunctions.w) (yw:=heightParameterFunctions.yw)
      (a':=(-2 : ℂ)) (b':=(1/2 : ℂ)) (w':=(familyData t).w) (yw':=(familyData t).yw)
      (cs:=heightSourceFunctions)
      (ds:=Program.sourceCoefficients (scalarOperations unitBases ((s-1/2 : ℝ) : ℂ))
        (algebraicNormalized g239) ((familyData t).v 0) ((familyData t).v 1)
        ((familyData t).v 2) ((familyData t).v 3)) rfl rfl hw hy hsource
    simpa only [heightRootFunctions,heightTransformedFunctions,heightPathCoefficients,
      ite_true] using ht

#print axioms height_root_functions_coordinate
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
