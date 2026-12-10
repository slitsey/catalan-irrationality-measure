module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyCoordinates
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyBox

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def affineLoopCentre (i : Fin 8) : ℝ :=
  ((nodeListCentre[(loopIndex i).val]! : ℤ) : ℝ)/(nodeListScale : ℝ)

noncomputable def affineLoopSlope : Fin 8 → ℝ :=
  ![1,affineFamilySlope 0,affineFamilySlope 1,affineFamilySlope 2,
    affineFamilySlope 5,affineFamilySlope 6,affineFamilySlope 7,affineFamilySlope 8]

theorem exists_affine_loop_coordinates (t : NodeParameter) :
    ∃ η : Fin 8 → ℝ,(∀ i,|η i|≤1) ∧
      ∀ i,familyCoordinate t i=affineLoopCentre i+
        affineLoopSlope i*((nodeListDelta : ℝ)/(nodeListScale : ℝ))*η 0+
        (if i=0 then 0 else η i/10000000000000) := by
  obtain ⟨θ,ξ,hθ,hξ,ht,hv⟩ := exists_affine_family_coordinates t
  let η : Fin 8 → ℝ := ![θ,ξ 0,ξ 1,ξ 2,ξ 5,ξ 6,ξ 7,ξ 8]
  refine ⟨η,?_,?_⟩
  · intro i
    fin_cases i <;> simp only [η,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
    all_goals first | exact hθ | exact hξ 0 | exact hξ 1 | exact hξ 2 | exact hξ 5 | exact hξ 6 | exact hξ 7 | exact hξ 8
  · have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    have h5 := hv 5
    have h6 := hv 6
    have h7 := hv 7
    have h8 := hv 8
    simp only [KrawczykCert.realCentre,nodeIntegerCertificate,Rat.cast_div,Rat.cast_intCast] at h0 h1 h2 h5 h6 h7 h8
    simp only [nodeParameterMiddle,Rat.cast_div,Rat.cast_intCast] at ht
    simp [List.getElem!_eq_getElem?_getD] at ht h0 h1 h2 h5 h6 h7 h8
    intro i
    fin_cases i <;> simp [familyCoordinate,loopIndex,affineLoopCentre,affineLoopSlope,η]
    all_goals first | linarith [ht] | exact h0 | exact h1 | exact h2 | exact h5 | exact h6 | exact h7 | exact h8

#print axioms exists_affine_loop_coordinates
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
