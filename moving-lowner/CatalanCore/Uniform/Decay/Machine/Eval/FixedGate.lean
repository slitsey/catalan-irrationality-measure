module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedLog
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedInv

@[expose] public section

/-!
# DF05 evaluator, ev-core: the first priced representative (contract gate, B = 224)

One value per declaration, odd scale `2^224 + 51`, each a `decide +kernel` on the Boolean
"the operation returns a ball of at most the stated radius". The Contains statements are not
re-computed: they follow from the soundness lemmas (the kernel check is the proof of the
radius; the lemma is the proof of containment).
-/

set_option maxRecDepth 100000
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 20

namespace CatalanCore.Uniform.Decay.Machine.Eval

open FBall

/-- The odd scale for 224 bits. -/
def gS : Nat := scaleOf 224

/-- `1/3`. -/
def gA : FBall := ofFrac gS 1 3

/-- `3/7`. -/
def gB : FBall := ofFrac gS 3 7

def mulOK : Bool := decide ((mul gS gA gB).rad ≤ 8)

theorem mulOK_true : mulOK = true := by
  
  decide +kernel

def invOK : Bool :=
  match inv? gS gB with
  | some r => decide (r.rad ≤ 16)
  | none => false

theorem invOK_true : invOK = true := by
  
  decide +kernel

def sqrtOK : Bool :=
  match sqrt? gS (ofInt gS 2) with
  | some r => decide (r.rad ≤ 16)
  | none => false

theorem sqrtOK_true : sqrtOK = true := by
  
  decide +kernel

/-- `log 2` with `k = 12` halvings and `N = 20` terms. -/
def logTwoOK : Bool :=
  match log? gS 12 20 (ofInt gS 2) with
  | some r => decide (r.rad ≤ 2 ^ 20)
  | none => false

theorem logTwoOK_true : logTwoOK = true := by
  
  decide +kernel

/-- `log (1 + i)`: a genuinely complex argument. -/
def logOnePlusIOK : Bool :=
  match log? gS 12 20 ⟨(gS : Int), (gS : Int), 1⟩ with
  | some r => decide (r.rad ≤ 2 ^ 20)
  | none => false

theorem logOnePlusIOK_true : logOnePlusIOK = true := by
  
  decide +kernel

theorem gS_pos : 0 < gS := scaleOf_pos 224

/-- A certified enclosure of `log 2` of radius at most `2^20 / 2^224` (about `10^-62`). -/
theorem log_two_enclosure : ∃ r : FBall, r.rad ≤ 2 ^ 20 ∧ r.Contains gS (Complex.log 2) := by
  have h2 := ofInt_sound gS_pos 2
  have hc : ((2 : Int) : ℂ) = 2 := by norm_num
  rw [hc] at h2
  cases h : log? gS 12 20 (ofInt gS 2) with
  | none => have := logTwoOK_true; simp [logTwoOK, h] at this
  | some r =>
    refine ⟨r, ?_, (log?_sound gS_pos h2 h).2⟩
    have := logTwoOK_true
    simpa [logTwoOK, h] using this

#print axioms FBall.add_sound
#print axioms FBall.sub_sound
#print axioms FBall.mul_sound
#print axioms FBall.pow_sound
#print axioms FBall.inv?_sound
#print axioms FBall.div?_sound
#print axioms FBall.offCut_sound
#print axioms FBall.ne0_sound
#print axioms FBall.sqrt?_sound
#print axioms FBall.log?_sound
#print axioms log_two_enclosure

end CatalanCore.Uniform.Decay.Machine.Eval
