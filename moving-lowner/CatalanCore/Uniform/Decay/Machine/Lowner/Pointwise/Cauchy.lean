module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Algebra

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open CatalanLambda.Decay (cexpr)
open scoped BigOperators

/-- Exact Cauchy/probe factorization with separately supplied node-field bounds.
It applies to arbitrary mixed contour/atom configurations, without a left-half-plane envelope. -/
theorem cauchy_pair_of_log_bounds {k : ℕ} (z : Fin k → ℂ) (x : ℕ → ℂ)
    (hx : Function.Injective x) (R C S : Finset ℕ) (hR : S ⊆ R) (hC : S ⊆ C)
    (s t : Fin k → ℕ) (hs : Function.Injective s) (ht : Function.Injective t)
    (hsR : Finset.univ.image s = R\S) (htC : Finset.univ.image t = C\S)
    (hZ : Function.Injective (Sum.elim z (fun q : S => x q)))
    (hclear : ∀ j : Fin k, ∀ a ∈ R∪C,z j ≠ x a)
    (A : ℝ) (F E : Fin k → ℝ) (G H : ℕ → ℝ)
    (hv : Real.log (absVand x R)+Real.log (absVand x C) ≤ A)
    (hf : ∀ j, -(∑ a ∈ R,Real.log ‖z j-x a‖)-(∑ a ∈ C,Real.log ‖z j-x a‖) ≤ F j+E j)
    (hp : ∀ a ∈ S,-Real.log (nodeDerivAbs x R a)-Real.log (nodeDerivAbs x C a) ≤ G a+H a) :
    ‖cexpr z (x∘s)‖*‖cexpr z (x∘t)‖ ≤
      Real.exp (A+(∑ j,E j)+(∑ a ∈ S,H a))*
        interaction (fun (_:Unit) (_:Fin k⊕S) => (1:ℝ))
          (fun _ => Sum.elim z (fun q:S => x q)) *
        (∏ j,Real.exp (F j))*(∏ a ∈ S,Real.exp (G a)) := by
  classical
  have hz : Function.Injective z := by
    intro i j he
    exact Sum.inl.inj (hZ (show Sum.elim z (fun q:S => x q) (Sum.inl i)=
      Sum.elim z (fun q:S => x q) (Sum.inl j) from he))
  have hspos := cauchy_norm_pos z (x∘s) hz (hx.comp hs) (fun i j =>
    hclear i _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp
      (hsR ▸ Finset.mem_image_of_mem s (Finset.mem_univ j))).1))
  have htpos := cauchy_norm_pos z (x∘t) hz (hx.comp ht) (fun i j =>
    hclear i _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp
      (htC ▸ Finset.mem_image_of_mem t (Finset.mem_univ j))).1))
  have hQpos := unit_interaction_positive _ hZ
  have hid := cauchy_pair_log z x hx R C S hR hC s t hs ht hsR htC hZ hclear
  have hfs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j)
  have hps := Finset.sum_le_sum (s := S) hp
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_add_distrib] at hfs hps
  have hh : Real.log ‖cexpr z (x∘s)‖+Real.log ‖cexpr z (x∘t)‖ ≤
      A+(∑ j,E j)+(∑ a ∈ S,H a)+
        Real.log (interaction (fun (_:Unit) (_:Fin k⊕S) => (1:ℝ))
          (fun _ => Sum.elim z (fun q:S => x q)))+(∑ j,F j)+(∑ a ∈ S,G a) := by
    simp only [Finset.sum_add_distrib] at hid
    linarith
  have he := Real.exp_le_exp.mpr hh
  simpa only [Real.exp_add,Real.exp_log hspos,Real.exp_log htpos,
    Real.exp_log hQpos,Real.exp_sum] using he

#print axioms cauchy_pair_of_log_bounds
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
