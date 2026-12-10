module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndpointGaps
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndpointSyntax
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open EndpointCode.FiniteGaps

theorem phaseGapCodes_values {n m : ℕ} (T : Phase.Table n) (f : AlgebraicFamily n)
    (lo hi : Fin n → ℚ) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    (phaseGapCodes T f).map (fun z : GapCode n m => z.value x v) =
      List.ofFn (fun i : Fin ((T.realBlocks f x).length-1) =>
        (⟨(weightCode (T.realPlan f lo hi x) (labelIndex (T.realBlocks f x) i) : ℝ),
          (between (T.realBlocks f x) i).1,(between (T.realBlocks f x) i).2⟩:Piece)) := by
  rw [phaseGapCodes,List.map_ofFn]
  symm
  rw [List.ofFn_congr (show (T.realBlocks f x).length-1=T.blocks.length-1 by rw [Phase.Table.realBlocks_length])]
  apply congrArg List.ofFn
  funext i
  simp only [GapCode.value,phaseGapCode,between]
  rw [T.realBlocks_get,T.realBlocks_get]
  simp only [Function.comp_def,GapCode.value,phaseGapCode,Phase.Table.ranges,List.get_eq_getElem,List.getElem_map,
    Phase.Table.realIndex,weightCode,labelIndex,Phase.Table.realPlan,Phase.Plan.reindex,Phase.Table.plan,
    Expr.value,Fin.val_cast] <;> first | rfl | (congr 2 <;> apply Fin.ext <;> rfl)

theorem gaps_sound {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (T : Phase.Table n) (f : AlgebraicFamily n) (c : EndpointCode D leaves J)
    (N : Numbers D) (lo hi : Fin n → ℚ) (x : Fin n → ℝ)
    (hx : InBox lo hi x)
    (hm : Phase.Matches f N.toNumbersAlgebra x) (ht : T.check f lo hi=true)
    (hc : gapsCheck T f c=true) (v : Fin (leaves.length+1) → ℝ) :
    N.gaps.Perm (List.ofFn (fun i : Fin c.gapCount =>
      (⟨(c.gapWeight i).value x v,(c.points (c.gapLo i)).q.eval x,
        (c.points (c.gapHi i)).q.eval x⟩:Piece))) := by
  have hp := table_gaps_permutation T f N lo hi hx hm ht
  rw [←phaseGapCodes_values T f lo hi x v,←gapsCheck_eq T f c hc] at hp
  simpa only [gapCodes,List.map_ofFn,Function.comp_def,GapCode.value] using hp
#print axioms phaseGapCodes_values
#print axioms gaps_sound
end CatalanCore.Uniform.Decay.Machine.Direct.EndpointSyntax
