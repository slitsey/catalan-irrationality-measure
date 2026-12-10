module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Energy
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve.Design
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy

structure PhysicalData (p : Parameters) (D : ClassDRationalDesign) (v : Coordinates) (j : ℝ) where
  charge : Measure ℂ
  b : ℝ
  A : ℝ
  ball : BallMajA charge b A 1
  mass : charge.real univ=(D.blocks.totalMass:ℝ)
  symmetric : Measure.map (star : ℂ → ℂ) charge=charge
  supportSet : Set ℂ
  freeArc : FreeArcHypotheses (idealGap D charge (level p v)) j supportSet
  support : ∀ z ∈ charge.support, 0 < z.im → z ∈ supportSet
  zero : ∀ z ∈ supportSet, idealGap D charge (level p v) z=0
  boundary : ∀ t : ℝ, idealGap D charge (level p v) t ≤ 0
  arc : LiftArc v.xi v.eta p.charges j
  decomposition : charge=Energy.arcPair arc.gamma arc.a arc.b+
    pieceMeasure (sigmaPieces p j)
  arc_zero : ∀ᵐ z ∂Energy.arcPair arc.gamma arc.a arc.b, idealGap D charge (level p v) z=0
  real_trace : ∀ t : ℝ, j ≤ t → idealGap D charge (level p v) t = -2*potential p v t
  probe_max : ∀ t ∈ Icc (0:ℝ) 1, potential p v t ≤ potential p v v.s

 theorem support_lower (p : Parameters) {j : ℝ} (hj : j < -(p.g:ℝ)) :
    ∀ B ∈ sigmaPieces p j++nodePieces p, j ≤ B.lo ∧ j ≤ B.hi := by
  have hg : (0:ℝ) < p.g := by exact_mod_cast p.g_pos
  have hc : (0:ℝ) < p.c := by exact_mod_cast p.c_pos
  intro B hB
  simp only [sigmaPieces,nodePieces,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with (rfl|rfl)|(rfl|rfl)
  all_goals constructor <;> dsimp [Parameters.e] <;> push_cast <;> linarith

namespace PhysicalData
 theorem ideal_rate {p : Parameters} {D : ClassDRationalDesign} {v : Coordinates} {j : ℝ}
    (P : PhysicalData p D v j) (hd : DesignData p D) (hv : Shape p v)
    (hj : j < -(p.g:ℝ)) (hzero : potential p v j=0) :
    idealRate D P.charge (level p v) (deficit p v j)=simpleD0 p v := by
  obtain ⟨bn,An,hn⟩ := SolvesAux.nodes_ball D
  have hσ := BallArcAux.enlarge P.ball (le_max_left P.b bn) (le_max_left P.A An)
  have hκ := BallArcAux.enlarge hn (le_max_right P.b bn) (le_max_right P.A An)
  letI := Energy.finite_of_ball P.ball
  letI := Energy.finite_of_ball hn
  have hfield (z : ℂ) : idealGap D P.charge (level p v) z =
      2*Real.pi*|z.im|-2*potC P.charge z+2*potC D.nodeMeasure z-2*level p v := by
    unfold idealGap chargeField
    ring
  have hGc : Continuous (fun t : ℝ => idealGap D P.charge (level p v) t) :=
    (SolvesAux.idealGap_continuous _ _ P.ball _).comp Complex.continuous_ofReal
  have hGr : ∀ B ∈ sigmaPieces p j++nodePieces p, ∀ t ∈ uIcc B.lo B.hi,
      idealGap D P.charge (level p v) t = -2*potential p v t := by
    intro B hB t ht
    have hh := support_lower p hj B hB
    apply P.real_trace t
    rcases mem_uIcc.mp ht with ht|ht <;> linarith [hh.1,hh.2,ht.1,ht.2]
  have he := energy_from_charge p v hv j P.arc (δ := 0) hσ hκ P.mass
    (SolvesAux.nodes_mass D) (SolvesAux.nodes_real D) hfield hj.le hzero
    P.decomposition hd.nodes P.arc_zero hGc hGr
  rw [Energy.idealRate_scalar _ _ _ _ P.ball]
  simpa only [sub_zero,mul_zero] using he
end PhysicalData
#print axioms PhysicalData.ideal_rate
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple

