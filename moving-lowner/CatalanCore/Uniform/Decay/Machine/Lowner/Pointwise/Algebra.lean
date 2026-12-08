module

public import CatalanCore.Uniform.Decay.Class.ClassDB1
import all CatalanCore.Uniform.Decay.Class.ClassDB1

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open CatalanLambda.Decay (cexpr)
open scoped BigOperators
theorem cauchy_pair_log {k : ℕ} (z : Fin k → ℂ)
    (x : ℕ → ℂ) (hx : Function.Injective x) (R C S : Finset ℕ)
    (hR : S ⊆ R) (hC : S ⊆ C) (s t : Fin k → ℕ)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hsR : Finset.univ.image s = R \ S) (htC : Finset.univ.image t = C \ S)
    (hZ : Function.Injective (Sum.elim z (fun q : S => x q)))
    (hclear : ∀ i : Fin k, ∀ a ∈ R ∪ C, z i ≠ x a) :
    Real.log ‖cexpr z (x ∘ s)‖ + Real.log ‖cexpr z (x ∘ t)‖ =
      Real.log (absVand x R) + Real.log (absVand x C) +
        Real.log (interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
          (fun _ => Sum.elim z (fun q : S => x q))) -
        (∑ i, ((∑ a ∈ R, Real.log ‖z i - x a‖) + ∑ a ∈ C, Real.log ‖z i - x a‖)) -
        ∑ j ∈ S, (Real.log (nodeDerivAbs x R j) + Real.log (nodeDerivAbs x C j)) :=
  CatalanCore.Uniform.Decay.Class.log_cexpr_pair_with_probes z x hx R C S hR hC s t hs ht hsR htC hZ hclear

theorem cauchy_rescale_log_le {k n : ℕ} (hn : 0 < n) (z w : Fin k → ℂ)
    (hz : Function.Injective z) (hw : Function.Injective w) (hclear : ∀ i j, z i ≠ w j) :
    Real.log ‖cexpr z w‖ ≤
      Real.log ‖cexpr (fun j => z j / (n : ℂ)) (fun j => w j / (n : ℂ))‖ :=
  CatalanCore.Uniform.Decay.Class.log_cexpr_rescale_le hn z w hz hw hclear

theorem cauchy_norm_pos {k : ℕ} (z w : Fin k → ℂ)
    (hz : Function.Injective z) (hw : Function.Injective w) (h : ∀ i j, z i ≠ w j) :
    0 < ‖cexpr z w‖ :=
  CatalanCore.Uniform.Decay.Class.norm_cexpr_pos z w hz hw h

theorem unit_interaction_positive {I : Type*} [Fintype I] [DecidableEq I] (z : I → ℂ)
    (hz : Function.Injective z) :
    0 < interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => z) :=
  CatalanCore.Uniform.Decay.Class.unit_interaction_pos z hz

theorem cauchy_zero_of_collision {k : ℕ} (z w : Fin k → ℂ) {i j : Fin k}
    (hne : i ≠ j) (h : z i = z j) : cexpr z w = 0 :=
  CatalanCore.Uniform.Decay.Class.cexpr_eq_zero_of_collision z w hne h

#print axioms cauchy_pair_log
#print axioms cauchy_rescale_log_le
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

