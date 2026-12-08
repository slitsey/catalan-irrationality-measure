module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Arithmetic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.BetaFlatten
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Arithmetic
open Lowner.Integrals
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

def oneMinus (A : Arithmetic) (t : Ball) : Ball := A.sub (A.rational 1) t

def betaTime (A : Arithmetic) (m : ℕ) (t : Ball) : Ball :=
  A.sub (A.rational 1) (A.mul (A.pow (A.oneMinus t) m)
    (A.add (A.rational 1) (A.mul (A.rational m) t)))

def betaTip (A : Arithmetic) (t : Ball) : ℕ → Ball
  | 0 => A.rational 0
  | m+1 => A.add (A.betaTip t m) (A.mul (A.rational (m+1)) (A.pow (A.oneMinus t) m))

theorem Sound.oneMinus {A : Arithmetic} (H : A.Sound) {a h : ℚ} {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) :
    Ball.Encloses a h (A.oneMinus t) (fun s => 1-(s : ℂ)) := by
  simpa only [Arithmetic.oneMinus,Rat.cast_one] using H.sub (H.rational a h 1) ht

theorem Sound.betaTime {A : Arithmetic} (H : A.Sound) {a h : ℚ} {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (A.betaTime m t) (fun s => (Lowner.Integrals.betaTime m s : ℂ)) := by
  have hm : Ball.Encloses a h (A.rational m) (fun _ => (m : ℂ)) := by
    simpa only [Rat.cast_natCast] using H.rational a h (m : ℚ)
  have hh := H.sub (H.rational a h 1)
    (H.mul a h _ _ _ _ (H.pow (H.oneMinus ht) m)
      (H.add a h _ _ _ _ (H.rational a h 1) (H.mul a h _ _ _ _ hm ht)))
  exact encloses_congr hh (fun s => by simp [Lowner.Integrals.betaTime])

theorem Sound.betaTip {A : Arithmetic} (H : A.Sound) {a h : ℚ} {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (A.betaTip t m) (fun s => (betaTipFactor m s : ℂ)) := by
  induction m with
  | zero => simpa only [Arithmetic.betaTip,betaTipFactor,Complex.ofReal_zero,Rat.cast_zero] using H.rational a h 0
  | succ m ih =>
    have hm : Ball.Encloses a h (A.rational (m+1)) (fun _ => ((m+1 : ℕ) : ℂ)) := by
      simpa only [Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Nat.cast_add,Nat.cast_one] using H.rational a h ((m : ℚ)+1)
    exact encloses_congr (H.add a h _ _ _ _ ih (H.mul a h _ _ _ _ hm (H.pow (H.oneMinus ht) m)))
      (fun s => by simp [betaTipFactor])

#print axioms Sound.betaTime
#print axioms Sound.betaTip
end CatalanCore.Uniform.Decay.Machine.Direct.Arithmetic
