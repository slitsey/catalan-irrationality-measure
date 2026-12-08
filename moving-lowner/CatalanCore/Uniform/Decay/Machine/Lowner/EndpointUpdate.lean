module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointEP
public import Mathlib.Logic.Equiv.Option
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter CatalanCore.Decay.WeakGas CatalanCore.Uniform.Decay.Class
open scoped ENNReal

theorem interaction_update_option {I : Type} [Fintype I] [DecidableEq I]
    (q : I → ℂ) (i : I) (z : ℂ) :
    interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => Function.update q i z) =
      interaction (fun (_ : Unit) (_ : Option {j : I // j≠i}) => (1 : ℝ))
        (fun _ a => a.elim z (fun j => q j)) := by
  classical
  let e := Equiv.optionSubtypeNe i
  rw [← unit_interaction_equiv e (Function.update q i z)]
  congr 1
  funext p a
  cases a with
  | none => simp [e, Function.comp_def]
  | some j => simp [e, Function.comp_def, Function.update_of_ne j.2]

theorem atom_interaction_update (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (K : ℕ) (b : ℂ) {R : ℝ} (hR : 0≤R) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ K*n →
      ∀ q : I → ℂ, ∀ i : I, ∀ a : Site, ‖a.1‖ ≤ R → a.1.im=0 →
      a.2.1 < (helperCosets D++probeCosets D).length →
      ENNReal.ofReal ((ep D).fugMod 0 a*Real.exp (-(n : ℝ)*(ep D).gasA ρ 0 a) *
        interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => Function.update q i a.1)) ≤
      ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2)) * ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (interaction (fun (_ : Unit) (_ : I) => (1 : ℝ))
          (fun _ => Function.update q i (b+(t : ℂ)*Complex.I)) *
          Real.exp (-(n : ℝ)*(ep D).gasV pt 0 (b+(t : ℂ)*Complex.I,0,0))) := by
  filter_upwards [atom_interaction_endpoint D pt ρ K b hR hε] with n hn
  intro I hFI hDI hk q i a ha him hv
  have hc : Fintype.card {j : I // j≠i} ≤ K*n := (Fintype.card_subtype_le _).trans hk
  simp_rw [interaction_update_option]
  exact hn _ hc (fun j : {j : I // j≠i} => q j) a ha him hv

#print axioms atom_interaction_update
end CatalanCore.Uniform.Decay.Machine.Lowner
