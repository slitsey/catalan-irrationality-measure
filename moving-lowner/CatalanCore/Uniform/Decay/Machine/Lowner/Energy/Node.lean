module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Frozen
public import CatalanCore.Uniform.Decay.Machine.Lowner.Data
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class

private theorem pieces_append (A B : List Piece) :
    pieceMeasure (A++B) = pieceMeasure A + pieceMeasure B := by
  induction A with
  | nil => simp [pieceMeasure]
  | cons p ps ih => simp only [List.cons_append,pieceMeasure,ih,add_assoc]

private theorem pieces_scale (c : ℝ) (hc : 0 ≤ c) (ps : List Piece) :
    pieceMeasure (pscale c ps) = ENNReal.ofReal c • pieceMeasure ps := by
  induction ps with
  | nil => simp [pscale,pieceMeasure]
  | cons p ps ih =>
    simp only [pscale,List.map_cons,pieceMeasure,intervalPieceMeasure] at ih ⊢
    rw [ih,ENNReal.ofReal_mul hc,smul_add,smul_smul]

private theorem carrier_blocks (B : BlockCollection) (w : ℚ) (pt : ℕ → ℝ) :
    carrierPieces (frozenBlocks B w) pt = pscale (-(w : ℝ)) B.pieces := by
  unfold carrierPieces frozenBlocks pscale BlockCollection.pieces
  simp only [List.finRange,List.map_ofFn,Function.comp_apply]
  congr 1
  funext j
  simp only [Function.comp_apply,PeriodicBlock.piece,Endpoint.val,Rat.cast_div,Rat.cast_natCast]
  congr 1
  ring

private theorem carrier_append (A B : PiecewiseMeasure) (pt : ℕ → ℝ) :
    carrierPieces (A++B) pt = carrierPieces A pt ++ carrierPieces B pt := by
  simp [carrierPieces]

theorem frozenCarrier_eq_node (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    frozenCarrier (frozen D) pt = D.nodeMeasure := by
  unfold frozenCarrier frozen
  rw [carrier_append,carrier_append,carrier_blocks,carrier_blocks,carrier_blocks,
    pieces_append,pieces_append,pieces_scale _ (by norm_num),pieces_scale _ (by norm_num),
    pieces_scale _ (by norm_num)]
  norm_num only [Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,neg_neg,smul_one,
    ENNReal.ofReal_one,one_smul]
  unfold ClassDRationalDesign.nodeMeasure BlockGeom.rowPieces BlockGeom.colPieces
  rw [pieces_append,pieces_append]
  simp only [smul_add]
  have hh : (ENNReal.ofReal (1/2:ℝ)) + ENNReal.ofReal (1/2:ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have he (μ : Measure ℂ) : ENNReal.ofReal (1/2:ℝ) • μ + ENNReal.ofReal (1/2:ℝ) • μ = μ := by
    rw [← add_smul,hh,one_smul]
  conv_lhs => rw [← he (pieceMeasure D.blocks.common.pieces)]
  simp only [add_assoc,add_left_comm,add_comm]

#print axioms frozenCarrier_eq_node
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy

