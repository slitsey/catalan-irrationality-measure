module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve.Design
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve.Arc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
open Set MeasureTheory Numbers
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy

noncomputable def L0 (v : Values) : ℝ := Primitive.L v.xi v.eta Energy.row2Charges

/-- Pointwise charge/support conclusions consumed from Sheet and Trace. -/
structure PhysicalData (s : ℚ) (hs : s=1/3 ∨ s=2/3) (v : Values) (j : ℝ) where
  σ : Measure ℂ
  b : ℝ
  A : ℝ
  ball : BallMajA σ b A 1
  mass : σ.real univ = ((Root.design s hs).blocks.totalMass:ℝ)
  symmetric : Measure.map (star : ℂ → ℂ) σ = σ
  K : Set ℂ
  freeArc : FreeArcHypotheses (idealGap (Root.design s hs) σ (L0 v)) j K
  support : ∀ z ∈ σ.support, 0 < z.im → z ∈ K
  zero : ∀ z ∈ K, idealGap (Root.design s hs) σ (L0 v) z = 0
  boundary : ∀ t : ℝ, idealGap (Root.design s hs) σ (L0 v) t ≤ 0
  arc : ArcData v j
  charge : σ = Energy.arcPair arc.γ arc.a arc.b + pieceMeasure (Energy.row2SigmaPieces j)
  arc_zero : ∀ᵐ z ∂Energy.arcPair arc.γ arc.a arc.b,
    idealGap (Root.design s hs) σ (L0 v) z = 0
  real_trace : ∀ t : ℝ, j ≤ t → idealGap (Root.design s hs) σ (L0 v) t = -2*Energy.row2U v t
  probe_max : ∀ t ∈ Icc (0:ℝ) 1, Energy.row2U v t ≤ Energy.row2U v v.s

private theorem support_lower {j : ℝ} (hj : j < -(g:ℝ)) :
    ∀ B ∈ Energy.row2SigmaPieces j ++ Energy.row2NodePieces, j ≤ B.lo ∧ j ≤ B.hi := by
  intro B hB
  simp only [Energy.row2SigmaPieces,Energy.row2NodePieces,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hB
  rcases hB with (rfl|rfl)|(rfl|rfl)
  all_goals constructor <;> norm_num [g,e,c] at * <;> linarith

namespace PhysicalData

theorem ideal_rate {s : ℚ} {hs : s=1/3 ∨ s=2/3} {v : Values} {j : ℝ}
    (P : PhysicalData s hs v j) (hv : AlgebraicN1 v) (hj : j < -(g:ℝ))
    (hUj : Energy.row2U v j=0) :
    idealRate (Root.design s hs) P.σ (L0 v) (Value.deficit v j) = Value.D0 v := by
  obtain ⟨bn,An,hn⟩ := SolvesAux.nodes_ball (Root.design s hs)
  have hσ := BallArcAux.enlarge P.ball (le_max_left P.b bn) (le_max_left P.A An)
  have hκ := BallArcAux.enlarge hn (le_max_right P.b bn) (le_max_right P.A An)
  letI := Energy.finite_of_ball P.ball
  letI := Energy.finite_of_ball hn
  have hfield (q : ℂ) : idealGap (Root.design s hs) P.σ (L0 v) q =
      2*Real.pi*|q.im|-2*potC P.σ q+2*potC (Root.design s hs).nodeMeasure q-2*L0 v := by
    unfold idealGap chargeField
    ring
  have hGc : Continuous (fun x : ℝ => idealGap (Root.design s hs) P.σ (L0 v) x) :=
    (SolvesAux.idealGap_continuous _ _ P.ball _).comp Complex.continuous_ofReal
  have hGr : ∀ B ∈ Energy.row2SigmaPieces j ++ Energy.row2NodePieces,
      ∀ x ∈ uIcc B.lo B.hi, idealGap (Root.design s hs) P.σ (L0 v) x = -2*Energy.row2U v x := by
    intro B hB x hx
    have h := support_lower hj B hB
    apply P.real_trace x
    rcases mem_uIcc.mp hx with hx|hx <;> linarith [h.1,h.2,hx.1,hx.2]
  have hm := Energy.row2_from_charge v hv (δ := 0) hσ hκ P.mass
    (SolvesAux.nodes_mass _) (SolvesAux.nodes_real _) hfield hj.le P.charge (design_nodes s hs)
    P.arc_zero hGc hGr P.arc.le P.arc.γ_measurable P.arc.γ_continuous P.arc.potential_continuous
    (P.arc.V_continuous hv) P.arc.projection_nonneg P.arc.γ_derivative P.arc.potential_derivative
    (P.arc.V_derivative hv) (P.arc.tip_W hv) P.arc.tip_V
    (by rw [P.arc.start_γ hv]; rfl) (P.arc.start_W hv hUj) (P.arc.start_V hv) rfl
  rw [Energy.idealRate_scalar _ _ _ _ P.ball]
  simpa only [Value.deficit,Value.D0,sub_zero,mul_zero] using hm
end PhysicalData
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
