module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.ValueProgram
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Row2.Value

def valueBoxes {p : Parameters} (b : RootBracket p) (r : CoordinateRanges) : Fin 3 → Ball :=
  ![sqrtBall r.xiLo r.xiHi,sqrtBall r.etaLo r.etaHi,rootBall b]

theorem midpoint_holds {lo hi : ℚ} {x : ℝ} (h : (lo:ℝ) ≤ x ∧ x ≤ hi) :
    (sqrtBall lo hi).Holds x := by
  unfold sqrtBall Ball.Holds
  push_cast
  apply abs_le.mpr
  constructor <;> linarith [h.1,h.2]

theorem valueBoxes_sound (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    {v : Coordinates} (hb : CoordinateBounds r v) (hs : (b.lo:ℝ) ≤ v.s ∧ v.s ≤ b.hi) :
    ∀ i, (valueBoxes b r i).Holds (ValueProgram.inputs v i) := by
  intro i
  fin_cases i
  · exact midpoint_holds hb.xi_box
  · exact midpoint_holds hb.eta_box
  · exact midpoint_holds hs

theorem value_sound (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    {v : Coordinates} (hb : CoordinateBounds r v) (hs : (b.lo:ℝ) ≤ v.s ∧ v.s ≤ b.hi)
    (e : ValueExpr 3) (he : e.Valid (valueBoxes b r)) :
    (e.enclose (valueBoxes b r)).Holds (e.eval (ValueProgram.inputs v)) :=
  ValueExpr.sound (valueBoxes_sound p b r hb hs) e he

noncomputable def simpleD0 (p : Parameters) (v : Coordinates) : ℝ :=
  -Primitive.V v.xi v.eta p.charges (-(p.g:ℝ))-
    2*Primitive.V v.xi v.eta p.charges 0+
    (Primitive.V v.xi v.eta p.charges 1+Primitive.V v.xi v.eta p.charges p.e)/2

theorem D0_eval (p : Parameters) (d : ValueData) (v : Coordinates) :
    (ValueProgram.D0 p d).eval (ValueProgram.inputs v)=simpleD0 p v := by
  simp [ValueProgram.D0,ValueExpr.eval,ValueExpr.lit,NumericExpr.eval,ValueProgram.V_eval,
    ValueProgram.point,ValueProgram.siteQ,simpleD0]
  <;> ring

#print axioms value_sound
#print axioms D0_eval
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
