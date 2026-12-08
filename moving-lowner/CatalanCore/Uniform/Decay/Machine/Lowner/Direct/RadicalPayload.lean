module
public import Mathlib.Analysis.Complex.SqrtDeriv
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FactorPayload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct

/-- The SAME factor witnesses provide both S and the actual principal-root
radical. This is the premise consumed by the numeric root/sign check. -/
def RadicalProductEncloses (a h : ℚ) (ps : List Ball) (S R : ℝ → ℂ) : Prop :=
  ∃fs : List (ℝ → ℂ),List.Forall₂ (Ball.Encloses a h) ps fs ∧
    (∀t,(fs.map (fun g => g t)).prod=S t) ∧
    (∀t,((fs.map (fun g => g t)).map Complex.sqrt).prod=R t)

theorem factorPayloads_forall₂ {a h : ℚ} {ps : List Ball} {fs : List (ℝ → ℂ)}
    (hp : List.Forall₂ (Ball.Encloses a h) ps fs) :
    List.Forall₂ (Ball.Encloses a h) ((ballFactorPayloads ps).map factorPayloadBall) fs := by
  induction hp with
  | nil => exact .nil
  | cons h hs ih => exact .cons (ballFactorPayload_encloses h) ih

theorem factorPayloads_radical_enclose {a h : ℚ} {ps : List Ball} {S R : ℝ → ℂ}
    (hp : RadicalProductEncloses a h ps S R) :
    RadicalProductEncloses a h ((ballFactorPayloads ps).map factorPayloadBall) S R := by
  obtain ⟨fs,hfs,hS,hR⟩ := hp
  exact ⟨fs,factorPayloads_forall₂ hfs,hS,hR⟩

theorem RadicalProductEncloses.product {a h : ℚ} {ps : List Ball} {S R : ℝ → ℂ}
    (hp : RadicalProductEncloses a h ps S R) : FactorProductEncloses a h ps S := by
  obtain ⟨fs,hfs,hS,hR⟩ := hp
  exact ⟨fs,hfs,hS⟩

#print axioms factorPayloads_radical_enclose
end CatalanCore.Uniform.Decay.Machine.Direct
