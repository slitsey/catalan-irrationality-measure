module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineCoordinateMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineContraction

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open AffinePolynomial
open CatalanCore.Uniform.Decay.CurveSign
open scoped BigOperators

theorem affineFamilyRawValues (t : NodeParameter) :
    nodeRawEquations.map (fun p => ListPolynomial.value p
      (List.ofFn (Fin.cons t.val (affineFamilyPredictor t)))) =
      List.ofFn (nodeAlgebraicValue t.val (affineFamilyPredictor t)) := by
  have hlen : nodeRawEquations.length=9 := rfl
  rw [←IntegerSystem.ofFn_getElemBang nodeRawEquations hlen,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change ListPolynomial.value nodeRawEquations[i.val]! _ =
    IntegerPolynomial.value (ListPolynomial.toPolynomial 10 nodeRawEquations[i.val]!) _
  apply ListPolynomial.value_toPolynomial
  intro term hterm
  have hi : i.val<nodeRawEquations.length := by simpa only [hlen] using i.isLt
  have hm : nodeRawEquations[i.val]!∈nodeRawEquations := by
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  exact (affineFamilyCheck_spec.2.2.2.2.1 _ hm term hterm).1

theorem affineFamilyResidual_bound (t : NodeParameter) :
    ‖affineMatrixMap (nodeIntegerCertificate.preconditioner.map (Rat.castHom ℝ))
      (nodeAlgebraicValue t.val (affineFamilyPredictor t))‖≤9/(10*10000000000000 : ℝ) := by
  have hsI := affineFamilyCheck_spec.1
  have hs : (nodeListScale : ℝ)≠0 := by exact_mod_cast ne_of_gt hsI
  let coords := affineCoordinatePolynomials nodeListScale nodeListDelta nodeListCentre affineFamilySlopeIntegers
  let table := coords.map (fun p => powers p 12 [1])
  let denPowers := integerPowers (nodeListScale*nodeListScale) 12 1
  let vals := nodeRawEquations.map (substitute 11 table denPowers)
  have hcl : coords.length=10 := rfl
  have hv : ∀ p∈nodeRawEquations,∀ term∈p,term.2.length=coords.length ∧ term.2.sum≤11 := by
    simpa only [hcl] using affineFamilyCheck_spec.2.2.2.2.1
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ)≤9/(10*10000000000000))).mpr
  intro i
  let row := nodeListPreconditioner[i.val]!
  have hi : i.val<nodeListPreconditioner.length := by change i.val<9; exact i.isLt
  have hrow : row∈nodeListPreconditioner := by
    dsimp [row]
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have hrl : row.length=9 := affineFamilyCheck_spec.2.2.2.1 row hrow
  let p := linearCombination row vals
  have hpm : p∈affineResiduals nodeListScale nodeListDelta nodeListCentre affineFamilySlopeIntegers
      11 nodeRawEquations nodeListPreconditioner := by
    exact List.mem_map.mpr ⟨row,hrow,rfl⟩
  have hc := affineFamilyCheck_spec.2.2.2.2.2 p hpm
  have hb := affine_residual_mass_bound nodeListScale 11 10000000000000 p hsI (by norm_num)
    (affineFamilyParameter_bound t) hc
  have he : value p (affineFamilyParameter t)=
      ((nodeListScale*nodeListScale : ℤ) : ℝ)^11 *
      ListPolynomial.linearValue row (List.ofFn (nodeAlgebraicValue t.val (affineFamilyPredictor t))) := by
    have hh := affine_substituted_row_meaning 11 (nodeListScale*nodeListScale) coords nodeRawEquations row
      (affineFamilyParameter t) (mul_ne_zero (ne_of_gt hsI) (ne_of_gt hsI)) hv
    change value p (affineFamilyParameter t)=_ at hh
    rw [affineFamilyCoordinates_meaning,affineFamilyRawValues] at hh
    exact hh
  have hy : affineMatrixMap (nodeIntegerCertificate.preconditioner.map (Rat.castHom ℝ))
      (nodeAlgebraicValue t.val (affineFamilyPredictor t)) i =
      ListPolynomial.linearValue row (List.ofFn (nodeAlgebraicValue t.val (affineFamilyPredictor t)))/(nodeListScale : ℝ) := by
    rw [affine_linearValue_ofFn 9 row _ hrl,Finset.sum_div,affineMatrixMap_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [nodeIntegerCertificate,Matrix.map_apply,Matrix.of_apply,Rat.coe_castHom,
      Rat.cast_div,Rat.cast_intCast,row]
    ring
  rw [Real.norm_eq_abs,hy]
  convert hb using 1
  congr 1
  rw [he]
  push_cast
  field_simp [hs]
  <;> ring

#print axioms affineFamilyResidual_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
