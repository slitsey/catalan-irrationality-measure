module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyResidual

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.CurveSign

theorem family_affine_enclosure (t : NodeParameter) (i : Fin 9) :
    |nodeFamily t i-nodeIntegerCertificate.realCentre i-
      affineFamilySlope i*(t.val-(nodeParameterMiddle : ℝ))|≤1/10000000000000 := by
  have hf := (Classical.choose_spec exists_node_family).2 t
  have hx : nodeFamily t∈nodeIntegerCertificate.carrier := hf.1
  have hz : nodeAlgebraicValue t.val (nodeFamily t)=0 := (hf.2.1 _ hx).mpr rfl
  have hn := affine_error_bound_of_rows nodeIntegerCertificate
    (by norm_num [nodeIntegerCertificate]) (by norm_num [nodeIntegerCertificate])
    (fun j => (nodeCertificate_rows j).2.1) (nodeCertificate_rows (0 : Fin 9)).1 (fun _ => rfl)
    (nodeAlgebraicValue t.val) (nodeAlgebraicDerivative t.val)
    (fun x _ => (nodeAlgebraic_hasFDerivAt t.val x).hasFDerivWithinAt)
    (fun x hx => nodeJacobian_contains t.val x t.property hx)
    hx (affineFamilyPredictor_mem t) hz (affineFamilyResidual_bound t)
  have hn' : ‖nodeFamily t-affineFamilyPredictor t‖≤1/10000000000000 := by
    convert hn using 1 <;> norm_num [nodeIntegerCertificate]
  have hi := (norm_le_pi_norm (nodeFamily t-affineFamilyPredictor t) i).trans hn'
  simpa only [Real.norm_eq_abs,Pi.sub_apply,affineFamilyPredictor,sub_add_eq_sub_sub] using hi

#print axioms family_affine_enclosure
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
