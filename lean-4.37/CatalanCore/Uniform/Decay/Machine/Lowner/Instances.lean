module
public import CatalanCore.Decay.Confluent.Gas
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Decay.WeakGas CatalanCore.Decay.Confluent

theorem interaction_canonical {P I : Type*} [Fintype P] [Fintype I] [d : DecidableEq I]
    (q : P → I → ℝ) (z : P → I → ℂ) :
    interaction q z = @interaction P I _ _ (Classical.decEq I) q z :=
  congrArg (fun e : DecidableEq I => @interaction P I _ _ e q z) (Subsingleton.elim d _)

theorem partitionZConf_canonical {κ P : Type} [Fintype κ] [d : DecidableEq κ]
    {X : κ → Type*} [Fintype P] [∀ k, MeasurableSpace (X k)]
    (ε : ℝ) (m : ∀ k,Measure (X k)) (φ : P → ∀ k,X k → ℂ) (c : P → κ → ℝ)
    (W Wa : ∀ k,X k → ℝ) (N : κ → ℕ) (Λ Λc : ∀ k,Finset (X k)) :
    partitionZConf ε m φ c W Wa N Λ Λc =
      @partitionZConf κ _ (Classical.decEq κ) X P _ _ ε m φ c W Wa N Λ Λc :=
  congrArg (fun e : DecidableEq κ => @partitionZConf κ _ e X P _ _ ε m φ c W Wa N Λ Λc)
    (Subsingleton.elim d _)

end CatalanCore.Uniform.Decay.Machine.Lowner
