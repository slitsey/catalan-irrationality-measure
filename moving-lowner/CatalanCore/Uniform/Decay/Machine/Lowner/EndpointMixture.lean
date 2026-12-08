module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture.Polynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture.Budget
import all CatalanCore.Uniform.Decay.Class.ClassDB1
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open EndpointMixture
open scoped ENNReal BigOperators Classical

/-- Bounded actual EP endpoint atoms have zero quadratic cost, including the
polynomial contour factor and arbitrary fixed atomic particles. -/
theorem endpoint_mixture_le_eventually (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (hΓ : AllowedContour D pt Γ) (ρ : ℝ) (K p Q : ℕ) {R : ℝ} (hR : 0≤R)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (μ : Measure Site) [SigmaFinite μ],
      Γ.measure.withDensity (fun s=>ENNReal.ofReal (Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s))) ≤ μ →
      ∀ k (S : Finset Site) (w : Site → ℝ), (∀ x,0≤w x) → k+S.card≤K*n →
      ∀ B : Finset Site,B.card≤Q →
      (∀ a∈B,a.1.im=0 ∧ ‖a.1‖≤R ∧ a.2.1<(helperCosets D++probeCosets D).length) →
      let F : (Fin k → Site) → ℝ≥0∞ := fun u=>
        ENNReal.ofReal (unitGasTerm Prod.fst (fun _=>1) w S u)*
          ∏ j,ENNReal.ofReal ((1+‖(u j).1‖)^p)
      (∫⁻ u,F u ∂Measure.pi (fun _ : Fin k=>μ+∑ a∈B,ENNReal.ofReal (Pointwise.atomWeight D ρ n 0 a) • Measure.dirac a)) ≤
        ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2))*∫⁻ u,F u ∂Measure.pi (fun _ : Fin k=>μ) := by
  classical
  letI : DecidableEq Site := Classical.decEq Site
  let L : ℝ := (1+R)^p
  have hL : 1≤L := one_le_pow₀ (by linarith)
  filter_upwards [kernel_atom_replacement D pt Γ hΓ ρ K hR (allowance_pos hε Q),
    mixture_budget K Q hL hε] with n hn hbudget
  intro μ hμSF hμ k S w hw hk B hB hsites
  let F := gas k p w S
  let wa : Site → ℝ≥0∞ := fun a=>ENNReal.ofReal (Pointwise.atomWeight D ρ n 0 a)
  let C : ℝ≥0∞ := ENNReal.ofReal (L*Real.exp (allowance ε Q*(n:ℝ)^2))
  have hd := allowance_pos hε Q
  have hC1 : 1≤C := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have he : 1≤Real.exp (allowance ε Q*(n:ℝ)^2) := Real.one_le_exp_iff.mpr (by positivity)
    nlinarith
  have hcollision : ∀ q i j a,i≠j → a∈B → q i=a → q j=a → F q=0 := by
    intro q i j a hij ha hi hj
    unfold F gas kernel unitGasTerm
    apply mul_eq_zero_of_left
    apply ENNReal.ofReal_eq_zero.mpr
    apply le_of_eq
    apply mul_eq_zero_of_right
    rw [unit_interaction_all_pairs]
    refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl j)) ?_
    rw [if_neg (show Sum.inl j≠(Sum.inl i : Fin k⊕S) from fun h=>hij (Sum.inl_injective h).symm)]
    simp only [Function.comp_apply,Sum.elim_inl,hi,hj,sub_self,norm_zero]
  have hpoint : ∀ a∈B,∀ i q,wa a*F (Function.update q i a)≤
      C*∫⁻ x,F (Function.update q i x) ∂μ := by
    intro a ha i q
    have hs := hsites a ha
    have hb := hn μ hμ k S w hw hk q i a hs.2.1 hs.1 hs.2.2
    have hh := replacement_with_product μ (kernel k w S) (measurable_kernel k w S)
      (polynomialWeight p) (polynomialWeight_measurable p) (polynomialWeight_one_le p)
      (wa a) (ENNReal.ofReal (Real.exp (allowance ε Q*(n:ℝ)^2))) (ENNReal.ofReal L)
      q i a (polynomialWeight_bound p hR a hs.2.1) hb
    simpa only [F,gas,C,ENNReal.ofReal_mul (show 0≤L by linarith)] using hh
  have hmix := lintegral_atom_mixture_le μ k B wa (fun a ha=>ENNReal.ofReal_ne_top)
    C hC1 ENNReal.ofReal_ne_top F (measurable_gas k p w S) hcollision hpoint
  have hcount : ((B.card+1:ℕ):ℝ≥0∞)^k≤((Q+1:ℕ):ℝ≥0∞)^k := by
    apply pow_le_pow_left₀ bot_le
    exact_mod_cast Nat.add_le_add_right hB 1
  have hcost : ((B.card+1:ℕ):ℝ≥0∞)^k*C^B.card≤ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2)) :=
    (mul_le_mul hcount le_rfl bot_le bot_le).trans (hbudget k B.card (by omega) hB)
  change (∫⁻ u,F u ∂Measure.pi (fun _ : Fin k=>μ+∑ a∈B,wa a • Measure.dirac a))≤_
  exact hmix.trans (mul_le_mul hcost le_rfl bot_le bot_le)

#print axioms endpoint_mixture_le_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner




