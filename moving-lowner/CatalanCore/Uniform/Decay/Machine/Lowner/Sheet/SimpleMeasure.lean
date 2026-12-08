module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleChain
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ChainPieces
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.UpperArcBall
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Design
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.HeightPairData

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex MeasureTheory Metric
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
open scoped ComplexConjugate

 theorem intervalPiece_zero (a b : ℝ) : intervalPieceMeasure ⟨0,a,b⟩ = 0 := by
  simp [intervalPieceMeasure]

 theorem simple_chain_positive_measure (p : Simple.Parameters) (j : ℝ) :
    pieceMeasure (chainPieces (simpleVertices p j) simpleDensities) = pieceMeasure (Simple.sigmaPieces p j) := by
  norm_num [chainPieces,List.ofFn_succ,simpleVertices,simpleDensities,pieceMeasure,
    Simple.sigmaPieces,intervalPiece_zero]

 theorem simple_chain_negative_measure (p : Simple.Parameters) (j : ℝ) :
    pieceMeasure (chainPieces (simpleVertices p j) (fun i => -simpleDensities i)) = pieceMeasure (Simple.nodePieces p) := by
  norm_num [chainPieces,List.ofFn_succ,simpleVertices,simpleDensities,pieceMeasure,
    Simple.nodePieces,intervalPiece_zero]

noncomputable def simpleCharge (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) : Measure ℂ :=
  Energy.arcPair H.arc.gamma H.arc.a H.arc.b + pieceMeasure (Simple.sigmaPieces p j)

 theorem simpleCharge_ball (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) :
    ∃ b A : ℝ, BallMajA (simpleCharge p H) b A 1 := by
  obtain ⟨K,hK,hchord⟩ := H.chord
  obtain ⟨b,A,hb⟩ := upperArc_exists_ball H.arc.gamma_measurable H.arc.gamma_continuous hchord
  obtain ⟨c,B,hc⟩ := SolvesAux.list_piece_ball (Simple.sigmaPieces p j) (by
    intro q hq
    simp only [Simple.sigmaPieces,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl <;> norm_num)
  exact ⟨max b c,A+A+B,BallArcAux.add
    (BallArcAux.enlarge (arcPair_ballMajA hb) (le_max_left _ _) le_rfl)
    (BallArcAux.enlarge hc (le_max_right _ _) le_rfl)⟩

 theorem simpleCharge_symmetric (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) :
    (simpleCharge p H).map conj = simpleCharge p H := by
  rw [simpleCharge,Measure.map_add _ _ Complex.continuous_conj.measurable,arcPair_symmetric,pieceMeasure_symmetric]

 theorem simpleCharge_upper_support (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) :
    ∀ z ∈ (simpleCharge p H).support, 0 < z.im → z ∈ H.arc.gamma '' Icc H.arc.a H.arc.b := by
  have hmu := upperArc_support H.arc.gamma_measurable H.arc.gamma_continuous
  have hupper : ∀ z ∈ H.arc.gamma '' Icc H.arc.a H.arc.b, 0 ≤ z.im := by
    rintro z ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.1 with hlt | he
    · exact H.arc.nonnegative t ⟨hlt,ht.2⟩
    · have hta : t = H.arc.a := he.symm
      subst t
      change 0 ≤ (projection ξ η (H.arc.lift H.arc.a)).im
      rw [H.arc.start,Trace.projection_real_coordinate ξ η j H.eta_pos]
      simp
  have hlower : ((Energy.upperArc H.arc.gamma H.arc.a H.arc.b).map conj).support ⊆ {z : ℂ | z.im ≤ 0} := by
    apply Measure.support_subset_of_isClosed (isClosed_le Complex.continuous_im continuous_const)
    apply (ae_map_iff Complex.continuous_conj.measurable.aemeasurable
      (isClosed_le Complex.continuous_im continuous_const).measurableSet).mpr
    filter_upwards [(Energy.upperArc H.arc.gamma H.arc.a H.arc.b).support_mem_ae] with z hz
    change -z.im ≤ 0
    exact neg_nonpos.mpr (hupper z (hmu hz))
  have hreal : (pieceMeasure (Simple.sigmaPieces p j)).support ⊆ {z : ℂ | z.im ≤ 0} := by
    apply Measure.support_subset_of_isClosed (isClosed_le Complex.continuous_im continuous_const)
    exact (SolvesAux.list_piece_real _).mono (fun z hz => hz.le)
  intro z hz hi
  change z ∈ (Energy.upperArc H.arc.gamma H.arc.a H.arc.b +
    (Energy.upperArc H.arc.gamma H.arc.a H.arc.b).map conj + pieceMeasure (Simple.sigmaPieces p j)).support at hz
  rw [Measure.support_add,Measure.support_add] at hz
  rcases hz with (hz | hz) | hz
  · exact hmu hz
  · exact (not_lt_of_ge (hlower hz) hi).elim
  · exact (not_lt_of_ge (hreal hz) hi).elim

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleCharge_ball
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleCharge_symmetric
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleCharge_upper_support
