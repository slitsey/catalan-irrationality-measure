module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PhaseChain
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Coordinates

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open NumbersAlgebra.PhaseChain

def pointCode (baseline : ℚ) (left : Bool) (k : ℤ) : ℚ :=
  baseline+(if left then 1 else -1)*(k : ℚ)/2
def bandCode (baseline : ℚ) (right : Bool) (k : ℤ) : ℚ :=
  baseline+(if right then -1 else 1)*(k : ℚ)

/-- A band instruction carries integer/parity proposals and rational density
baselines. Scalar coordinates and their geometric proofs are supplied separately. -/
inductive Event where
  | charge (multiplicity : ℕ) (pole : Bool)
  | ordinary
  | band (anchor : ℤ) (upward upper : Bool) (baseline : ℚ) (right : Bool)
      (leftBaseline rightBaseline : ℚ) (leftSide rightSide : Bool) (old selectedRight : Bool)
  deriving DecidableEq

def Event.isBand : Event → Bool
  | .band .. => true
  | _ => false

def Event.next (k : ℤ) : Event → ℤ
  | .charge m pole => k-(if pole then -(m : ℤ) else (m : ℤ))
  | .ordinary => k
  | .band a up top .. => 2*stripEnd (stripLower a up) top

def Event.check (k l : ℤ) : Event → Bool
  | .charge m pole => decide (l=k-(if pole then -(m : ℤ) else (m : ℤ)))
  | .ordinary => decide (l=k)
  | .band a up top A right AL AR sL sR old selected =>
      let lower := stripLower a up
      decide (k=2*a ∧ l=2*stripEnd lower top ∧
        0≤bandCode A right lower ∧ 0≤bandCode A right (lower+1) ∧
        0≤pointCode AL sL k ∧ 0≤pointCode AR sR l ∧
        (old=true → if selected then 0≤lower else lower<0))

structure Plan (length : ℕ) where
  events : Fin length → Event
  labels : Fin (length+1) → ℤ
  baselines : Fin (length+1) → ℚ
  left : Fin (length+1) → Bool
  taylorBoxes : List Row2.Value.Ball

def Plan.check {s : ℕ} (p : Plan s) : Bool :=
  decide (p.labels 0 = -2 ∧ p.labels (Fin.last s)=2) &&
    (List.finRange (s+1)).all (fun i => decide (0≤pointCode (p.baselines i) (p.left i) (p.labels i))) &&
    (List.finRange s).all (fun i => (p.events i).check (p.labels i.castSucc) (p.labels i.succ)) &&
    Numbers.NamedPoints.negativeRayCheck p.taylorBoxes

theorem Plan.check_sound {s : ℕ} (p : Plan s) (hc : p.check=true) :
    (p.labels 0 = -2 ∧ p.labels (Fin.last s)=2) ∧
      (∀ i,0≤pointCode (p.baselines i) (p.left i) (p.labels i)) ∧
      (∀ i,(p.events i).check (p.labels i.castSucc) (p.labels i.succ)=true) ∧
      Numbers.NamedPoints.negativeRayCheck p.taylorBoxes=true := by
  simp only [Plan.check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h0,hg⟩,hs⟩,hN⟩ := hc
  refine ⟨of_decide_eq_true h0,?_,?_,hN⟩
  · intro i
    exact of_decide_eq_true (List.all_eq_true.mp hg i (List.mem_finRange i))
  · intro i
    exact List.all_eq_true.mp hs i (List.mem_finRange i)

#print axioms Plan.check_sound

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
