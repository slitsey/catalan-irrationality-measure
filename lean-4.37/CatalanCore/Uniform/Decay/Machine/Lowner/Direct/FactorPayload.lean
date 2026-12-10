module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Readout
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem factor_ball_ext {p q : Ball} (hp : p.poly=q.poly) (hr : p.rad=q.rad) : p=q := by
  cases p; cases q; cases hp; cases hr; rfl

def factorPayloadBall (p : CoefficientData×ℚ) : Ball :=
  ⟨p.1.poly,max p.2 0,le_max_right _ _⟩

def ballFactorPayload (p : Ball) : CoefficientData×ℚ :=
  (p.readout.1,p.readout.2.rad)

def ballFactorPayloads (ps : List Ball) : List (CoefficientData×ℚ) := ps.map ballFactorPayload

theorem ballFactorPayload_nonneg (p : Ball) : 0≤(ballFactorPayload p).2 := p.readout.2.rad_nonneg

theorem ballFactorPayload_ball (p : Ball) : factorPayloadBall (ballFactorPayload p)=p.readout.2 := by
  apply factor_ball_ext
  · rfl
  · exact max_eq_left p.readout.2.rad_nonneg

theorem ballFactorPayload_encloses {a h : ℚ} {p : Ball} {f : ℝ → ℂ}
    (hp : Ball.Encloses a h p f) : Ball.Encloses a h (factorPayloadBall (ballFactorPayload p)) f := by
  rw [ballFactorPayload_ball]
  exact Ball.readout_encloses hp

/-- Individual factor enclosures and their function-level product identity.
The numeric checker may multiply all centre polynomials in one packed step. -/
def FactorProductEncloses (a h : ℚ) (ps : List Ball) (f : ℝ → ℂ) : Prop :=
  ∃fs : List (ℝ → ℂ),List.Forall₂ (Ball.Encloses a h) ps fs ∧
    ∀t,(fs.map (fun g => g t)).prod=f t

theorem factorPayloads_enclose {a h : ℚ} {ps : List Ball} {f : ℝ → ℂ}
    (hp : FactorProductEncloses a h ps f) :
    FactorProductEncloses a h ((ballFactorPayloads ps).map factorPayloadBall) f := by
  obtain ⟨fs,hfs,he⟩ := hp
  refine ⟨fs,?_,he⟩
  clear he
  induction hfs with
  | nil => exact .nil
  | cons h hs ih => exact .cons (ballFactorPayload_encloses h) ih

theorem factorPayloads_nonneg (ps : List Ball) : ∀p∈ballFactorPayloads ps,0≤p.2 := by
  intro p hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  exact ballFactorPayload_nonneg b

#print axioms ballFactorPayload_encloses
#print axioms factorPayloads_enclose
end CatalanCore.Uniform.Decay.Machine.Direct
