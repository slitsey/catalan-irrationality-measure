module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.EndpointCode
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.OldBand
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.CurveSign
namespace EndpointCode
variable {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n} (c : EndpointCode D leaves J)
noncomputable def actual (_c : EndpointCode D leaves J) (N : Numbers D) (x : Fin n → ℝ) : Fin (leaves.length+1) → ℝ :=
  valuesWithPi (actualValues leaves N.toNumbersAlgebra x) Real.pi⁻¹
 theorem rawV_value (N : Numbers D) (x : Fin n → ℝ) (hf : c.Fits N x) (i : Fin c.pointCount) :
    (c.rawV i).value x (c.actual N x)=N.toNumbersAlgebra.V ((c.points i).q.eval x) := by
  change valuesWithPi _ _ (c.points i).V.castSucc=_
  rw [valuesWithPi_castSucc]
  rw [actualValues_eq _ _ _ _ (c.points i).V_query]
  rcases hf.pointV i with he|⟨hs,hq⟩
  · exact congrArg N.toNumbersAlgebra.V he
  · exact old_V_constant N hs hq
 theorem rawReW_value (N : Numbers D) (x : Fin n → ℝ) (i : Fin c.pointCount)
    (hp : (c.points i).reW.isSome=true) :
    (c.rawReW i).value x (c.actual N x)=N.toNumbersAlgebra.U ((c.points i).q.eval x) := by
  cases he : (c.points i).reW with
  | none => simp [he] at hp
  | some j =>
    simp only [rawReW,he,Expr.value,actual,valuesWithPi_castSucc]
    exact actualValues_eq _ _ _ _ ((c.points i).reW_query j he)
 theorem rawImW_value (N : Numbers D) (x : Fin n → ℝ) (i : Fin c.pointCount)
    (hp : (c.points i).imW.isSome=true) :
    (c.rawImW i).value x (c.actual N x)=(rawPhase N.data N.toNumbersAlgebra.potential ((c.points i).q.eval x)).im := by
  cases he : (c.points i).imW with
  | none => simp [he] at hp
  | some j =>
    simp only [rawImW,he,Expr.value,actual,valuesWithPi_castSucc]
    exact actualValues_eq _ _ _ _ ((c.points i).imW_query j he)
 theorem classification_sound (N : Numbers D) (x : Fin n → ℝ) (hf : c.Fits N x)
    (hs : ∀ g∈c.classificationGuards,g.Holds x (c.actual N x)) (i : Fin c.pointCount) :
    (c.left i=true ↔ (c.points i).q.eval x<N.J) ∧
    (c.bankLeft i=true ↔ (c.points i).q.eval x<N.bankCut) := by
  have hg : ∀ g∈c.pointGuards i,g.Holds x (c.actual N x) := by
    intro g hg
    exact hs g (List.mem_flatMap.mpr ⟨i,by simp,hg⟩)
  have hL := hg (c.leftGuard i) (by simp [pointGuards])
  have hB := hg (if c.bankLeft i then ⟨.add (scalarExpr c.bankCut) (.neg (scalarExpr (c.points i).q)),.positive⟩
    else ⟨.add (scalarExpr (c.points i).q) (.neg (scalarExpr c.bankCut)),.nonnegative⟩) (by simp [pointGuards])
  constructor
  · by_cases he : Signs.expressionEq (c.points i).q J=true
    · have hq := Signs.expressionEq_sound he
      cases hb : c.left i
      · simp only [hb,Bool.false_eq_true,hq,←hf.junction,lt_self_iff_false]
      · have hz : (0:ℝ)<0 := by simpa [leftGuard,he,hb,Guard.Holds,Relation.Holds,Expr.value] using hL
        exact (lt_irrefl _ hz).elim
    · simp only [leftGuard,he,ite_false] at hL
      cases hb : c.left i
      · simp only [hb,Bool.false_eq_true,ite_false,Guard.Holds,Relation.Holds,Expr.value,scalarExpr_value] at hL
        simp only [hb,Bool.false_eq_true,false_iff,hf.junction]
        linarith
      · simp only [hb,Bool.false_eq_true,ite_false,ite_true,Guard.Holds,Relation.Holds,Expr.value,scalarExpr_value] at hL
        simp only [hb,true_iff,hf.junction]
        linarith
  · cases hb : c.bankLeft i
    · simp only [hb,Bool.false_eq_true,ite_false,Guard.Holds,Relation.Holds,Expr.value,scalarExpr_value] at hB
      simp only [hb,Bool.false_eq_true,false_iff,hf.bankCut]
      linarith
    · simp only [hb,ite_true,Guard.Holds,Relation.Holds,Expr.value,scalarExpr_value] at hB
      simp only [hb,true_iff,hf.bankCut]
      linarith
 theorem physicalV_value (N : Numbers D) (x : Fin n → ℝ) (hf : c.Fits N x)
    (i : Fin c.pointCount) (hl : c.left i=true ↔ (c.points i).q.eval x<N.J) :
    (c.physicalV i).value x (c.actual N x)=N.physicalV ((c.points i).q.eval x) := by
  have hJ : (c.points c.junction).q.eval x=N.J := by rw [c.junction_point,hf.junction]
  simp only [Numbers.physicalV,←hl]
  cases hb : c.left i <;> simp only [physicalV,hb,Bool.false_eq_true,ite_false,ite_true,Expr.value,c.rawV_value N x hf,hJ]
  norm_num
 theorem physicalU_value (N : Numbers D) (x : Fin n → ℝ)
    (i : Fin c.pointCount) (hl : c.left i=true ↔ (c.points i).q.eval x<N.J)
    (hp : (c.points i).reW.isSome=true) :
    (c.physicalU i).value x (c.actual N x)=N.physicalU ((c.points i).q.eval x) := by
  simp only [Numbers.physicalU,←hl]
  cases hb : c.left i <;> simp only [physicalU,hb,Bool.false_eq_true,ite_false,ite_true,Expr.value,c.rawReW_value N x i hp]
 theorem primitivePhase_value (N : Numbers D) (x : Fin n → ℝ)
    (i : Fin c.pointCount) (hl : c.bankLeft i=true ↔ (c.points i).q.eval x<N.bankCut)
    (hp : (c.points i).imW.isSome=true) :
    (c.primitivePhase i).value x (c.actual N x)=N.phasePrimitive ((c.points i).q.eval x) := by
  simp only [Numbers.phasePrimitive,←hl]
  cases hb : c.bankLeft i <;>
    simp only [primitivePhase,hb,Bool.false_eq_true,ite_false,ite_true,Expr.value,
      show c.actual N x (Fin.last leaves.length)=Real.pi⁻¹ from by simp [actual],c.rawImW_value N x i hp,div_eq_mul_inv]
 theorem helper_fold (N : Numbers D) (q : ℝ) :
    N.physicalV (max N.J q)-N.physicalV (min N.J q)=N.toNumbersAlgebra.V q-N.toNumbersAlgebra.V N.J := by
  by_cases hq : q<N.J
  · rw [max_eq_left hq.le,min_eq_right hq.le]
    simp only [Numbers.physicalV,lt_self_iff_false,ite_false,if_pos hq]
    ring
  · rw [max_eq_right (le_of_not_gt hq),min_eq_left (le_of_not_gt hq)]
    simp only [Numbers.physicalV,lt_self_iff_false,ite_false,if_neg hq]
 theorem expression_value (N : Numbers D) (x : Fin n → ℝ) (hf : c.Fits N x)
    (hs : ∀ g∈c.classificationGuards,g.Holds x (c.actual N x)) :
    c.expression.value x (c.actual N x)=N.certifiedEndpointValue := by
  have hclass := c.classification_sound N x hf hs
  have hJ : (c.points c.junction).q.eval x=N.J := by rw [c.junction_point,hf.junction]
  have hheads : (∑ i : Fin c.headCount,2*(N.toNumbersAlgebra.V ((c.points (c.heads i)).q.eval x)-N.toNumbersAlgebra.V N.J))=
      Banded.endpointDeficit D N.physicalV N.J := by
    calc
      _ = ∑ h : Helper D,2*(N.toNumbersAlgebra.V ((c.points (c.heads (c.helperIndex h))).q.eval x)-N.toNumbersAlgebra.V N.J) :=
        (c.helperIndex.sum_comp _).symm
      _ = _ := by
        unfold Banded.endpointDeficit
        apply Finset.sum_congr rfl
        intro h hh
        rw [hf.heads h,helper_fold]
  have hV : ∀ i,(c.physicalV i).value x (c.actual N x)=N.physicalV ((c.points i).q.eval x) :=
    fun i => c.physicalV_value N x hf i (hclass i).1
  have hU : ∀ i,(c.physicalU (c.bandLo i)).value x (c.actual N x)=N.physicalU ((c.points (c.bandLo i)).q.eval x) :=
    fun i => c.physicalU_value N x _ (hclass _).1 (c.bandRe_present i)
  have hPL : ∀ i,(c.primitivePhase (c.bandLo i)).value x (c.actual N x)=N.phasePrimitive ((c.points (c.bandLo i)).q.eval x) :=
    fun i => c.primitivePhase_value N x _ (hclass _).2 (c.bandLoIm_present i)
  have hPH : ∀ i,(c.primitivePhase (c.bandHi i)).value x (c.actual N x)=N.phasePrimitive ((c.points (c.bandHi i)).q.eval x) :=
    fun i => c.primitivePhase_value N x _ (hclass _).2 (c.bandHiIm_present i)
  rw [N.certifiedEndpointValue_eq,Numbers.endpointExpression,hf.bands]
  have hgap := (hf.gaps.map (fun B : Piece => B.w*(N.physicalV B.hi-N.physicalV B.lo))).sum_eq
  rw [hgap]
  rw [List.map_append,List.sum_append]
  have hold : ((if N.oldBand then
      [⟨N.old.1,N.old.2,1+2*nodeDensity N.data.e N.old.1,N.physicalU N.old.1⟩] else [] : List Energy.BandBlock).map
      (fun B => B.base*(N.physicalV B.hi-N.physicalV B.lo)-B.level*(N.phasePrimitive B.hi-N.phasePrimitive B.lo))).sum=0 := by
    cases hb : N.oldBand <;> simp [hb,old_physicalV_constant,old_physicalU_zero]
  rw [hold,zero_add]
  simp only [expression,Expr.value,exprSum_value,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    hV,hU,hPL,hPH,c.rawV_value N x hf,hJ,neg_mul,Rat.cast_neg,Rat.cast_ofNat,←sub_eq_add_neg]
  rw [hheads]
  rfl
end EndpointCode
#print axioms EndpointCode.expression_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box




