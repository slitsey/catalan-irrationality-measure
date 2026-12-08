module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Operations
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct

def Ball.exact (p : Laurent) : Ball := ⟨p,0,le_rfl⟩
def residualBall (v : Laurent) (D S : Ball) : Ball :=
  Ball.one.sub ((((Ball.exact v).mul (Ball.exact v)).mul (D.mul D)).mul S)
def residualCheck (v : Laurent) (D S : Ball) (delta : ℚ) : Bool :=
  decide (0 ≤ delta ∧ delta < 1 ∧ (residualBall v D S).bound ≤ delta)

theorem residualCheck_sound {a h : ℚ} {v : Laurent} {D S : Ball} {d s : ℝ → ℂ}
    (hd : Ball.Encloses a h D d) (hs : Ball.Encloses a h S s) {delta : ℚ}
    (checked : residualCheck v D S delta=true) :
    0 ≤ delta ∧ delta < 1 ∧ ∀ t ∈ Set.Icc (a : ℝ) ((a+h : ℚ) : ℝ),
      ∀ u : ℂ, ‖u‖=1 → (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4 →
      ‖1-(v.eval u)^2*(d t)^2*s t‖ ≤ (delta : ℝ) := by
  have hc := of_decide_eq_true checked
  refine ⟨hc.1,hc.2.1,?_⟩
  intro t ht u hu he
  have hv : (Ball.exact v).Contains u (v.eval u) := by
    simp [Ball.Contains,Ball.exact,Ball.eval]
  have hD := hd t ht u hu he
  have hS := hs t ht u hu he
  have h0 : Ball.one.Contains u 1 := by
    simp [Ball.Contains,Ball.one,Ball.eval,Laurent.one,Laurent.eval,Fast.Packing.Circuit.evaluate]
  have hp := Ball.mul_contains _ _ _ _ _ hu
    (Ball.mul_contains _ _ _ _ _ hu (Ball.mul_contains _ _ _ _ _ hu hv hv)
      (Ball.mul_contains _ _ _ _ _ hu hD hD)) hS
  have hn := Ball.neg_contains _ _ _ hp
  have hu0 : u≠0 := by intro hz; simpa [hz] using hu
  have hh := Ball.add_contains _ _ _ _ _ hu0 h0 hn
  have hb := Ball.norm_le_at _ _ _ hu hh
  change ‖1+ -(v.eval u*v.eval u*(d t*d t)*s t)‖ ≤ ((residualBall v D S).bound : ℝ) at hb
  have heq : 1+ -(v.eval u*v.eval u*(d t*d t)*s t)=1-(v.eval u)^2*(d t)^2*s t := by ring
  rw [heq] at hb
  exact hb.trans (Rat.cast_le.mpr hc.2.2)

#print axioms residualCheck_sound
end CatalanCore.Uniform.Decay.Machine.Direct
