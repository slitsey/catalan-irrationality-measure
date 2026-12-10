module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyMeaning

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open AffinePolynomial
open CatalanCore.Uniform.Decay.CurveSign

theorem affine_zip_ofFn {α β : Type*} (n : ℕ) (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g)=List.ofFn (fun i => (f i,g i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.zip_cons_cons,ih]

theorem affineFamilyCoordinates_meaning (t : NodeParameter) :
    (affineCoordinatePolynomials nodeListScale nodeListDelta nodeListCentre affineFamilySlopeIntegers).map
      (fun p => value p (affineFamilyParameter t)/((nodeListScale*nodeListScale : ℤ) : ℝ)) =
        List.ofFn (Fin.cons t.val (affineFamilyPredictor t)) := by
  have hs : (nodeListScale : ℝ)≠0 := by exact_mod_cast ne_of_gt affineFamilyCheck_spec.1
  have hd : (nodeListDelta : ℝ)≠0 := by exact_mod_cast ne_of_gt affineFamilyCheck_spec.2.1
  rw [affine_normalized_coordinates _ _ _ _ _ (ne_of_gt affineFamilyCheck_spec.1)]
  have hec := IntegerSystem.ofFn_getElemBang nodeListCentre (show nodeListCentre.length=10 from rfl)
  have hel := IntegerSystem.ofFn_getElemBang affineFamilySlopeIntegers (show affineFamilySlopeIntegers.length=9 from rfl)
  rw [←hec,←hel,←List.ofFn_cons,affine_zip_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Function.comp_def,Fin.cons_zero,Fin.val_zero]
    simp only [affineFamilyParameter,nodeParameterMiddle,Rat.cast_div,Rat.cast_intCast]
    field_simp [hs,hd]
    <;> ring
  · simp only [Function.comp_def,Fin.cons_succ,Fin.val_succ]
    simp only [affineFamilyPredictor,affineFamilySlope,affineFamilyParameter,
      KrawczykCert.realCentre,nodeIntegerCertificate,Rat.cast_div,Rat.cast_intCast]
    field_simp [hs,hd]
    <;> ring

#print axioms affineFamilyCoordinates_meaning
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
