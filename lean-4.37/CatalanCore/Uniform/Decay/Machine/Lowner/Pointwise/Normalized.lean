module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Cauchy
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.ErrorSum
public import CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy.Continuum
public import CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy.Probe

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open CatalanLambda.Decay (cexpr)
open NodeEnergy
open scoped BigOperators Classical

noncomputable def configInteraction (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    (n : ℕ) {k : ℕ} (S : Finset ℕ) (q : Fin k → ArcLabel D) : ℝ :=
  interaction (fun (_:Unit) (_:Fin k⊕S) => (1:ℝ))
    (fun _ => Sum.elim (scaledConfig D γ x n ∘ q) (fun a:S => (a:ℂ)/(n:ℂ)))

noncomputable def bareFields (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (n : ℕ) {k : ℕ} (S : Finset ℕ) (q : Fin k → ArcLabel D) : ℝ :=
  (∏ j,Real.exp (-2*(n:ℝ)*(frozen D).potential pt (scaledConfig D γ (pt 0) n (q j))))*
    ∏ a ∈ S,Real.exp (-2*(n:ℝ)*(frozen D).potential pt ((a:ℂ)/(n:ℂ)))

/-- The normalized Cauchy pair supplies the frozen-energy normalizer and the
interaction of this exact mixed configuration, with only polynomial far-point loss. -/
theorem normalized_configuration_bound (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) {ε : ℝ} (hε : 0<ε) :
    ∃ p : ℕ,∀ᶠ n : ℕ in atTop,∀ i : D.familyOf.ι,D.familyOf.Adm i →
      D.toClassDDesign.nativeScale i=n → ∀ S : Finset ℕ,S⊆D.toClassDDesign.common i →
      ∀ k : ℕ,∀ s t : Fin k → ℕ,Function.Injective s → Function.Injective t →
      Finset.univ.image s=D.toClassDDesign.rows i\S →
      Finset.univ.image t=D.toClassDDesign.cols i\S →
      ∀ q : Fin k → ArcLabel D,(∀ j,arcActive D (pt 0) n i.1 (q j)) →
      Function.Injective (Sum.elim (scaledConfig D γ (pt 0) n ∘ q) (fun a:S => (a:ℂ)/(n:ℂ))) →
      (∀ j : Fin k,∀ a ∈ D.toClassDDesign.rows i∪D.toClassDDesign.cols i,
        scaledConfig D γ (pt 0) n (q j)≠(a:ℂ)/(n:ℂ)) →
      ‖cexpr (scaledConfig D γ (pt 0) n ∘ q) (fun j => (s j:ℂ)/(n:ℂ))‖*
        ‖cexpr (scaledConfig D γ (pt 0) n ∘ q) (fun j => (t j:ℂ)/(n:ℂ))‖ ≤
      Real.exp (ε*(n:ℝ)^2)*Real.exp (-(n:ℝ)^2*(frozen D).energy pt)*
        configInteraction D γ (pt 0) n S q*bareFields D pt γ n S q*
        ∏ j,(1+‖scaledConfig D γ (pt 0) n (q j)‖)^p := by
  obtain ⟨Kv,hKv,hv⟩ := member_products_log_error D
  obtain ⟨Kf,hKf,hf⟩ := mixed_node_field_error D pt γ hΓ
  obtain ⟨Kp,hKp,hp⟩ := member_probe_potential_error D pt
  obtain ⟨H,hH,hcount⟩ := configuration_size_bound D
  let K := Kv+Kf+Kp
  have hK : 0≤K := by dsimp [K];positivity
  have hKv' : Kv≤K := by dsimp [K];linarith
  have hKf' : Kf≤K := by dsimp [K];linarith
  have hKp' : Kp≤K := by dsimp [K];linarith
  obtain ⟨p,herr⟩ := summed_error_eventually D γ (pt 0) K H hK hH hε
  refine ⟨p,?_⟩
  filter_upwards [hv,hf,hp,herr,eventually_gt_atTop 0] with n hvn hfn hpn hen hn i hi hs S hS k s t hsi hti hsR htC q hq hZ hclear
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hx : Function.Injective (fun j:ℕ => (j:ℂ)/(n:ℂ)) := by
    intro a b he
    exact_mod_cast (div_left_inj₀ hnC).mp he
  have hL : 0≤1+Real.log (n+1:ℝ) := by have := Real.log_nonneg (show (1:ℝ)≤n+1 by have := Nat.cast_nonneg (α:=ℝ) n;linarith);linarith
  have hz : Function.Injective (scaledConfig D γ (pt 0) n ∘ q) := by
    intro a b he
    exact Sum.inl.inj (hZ (show Sum.elim (scaledConfig D γ (pt 0) n ∘ q) (fun a:S => (a:ℂ)/(n:ℂ)) (Sum.inl a)=_ from he))
  have hcount' := hcount n hn i hs S hS k s hsi hsR
  have he := hen k S.card q hz hcount'
  have hv' : Real.log (absVand (fun j:ℕ => (j:ℂ)/(n:ℂ)) (D.rows i))+
      Real.log (absVand (fun j:ℕ => (j:ℂ)/(n:ℂ)) (D.cols i))≤
      -(n:ℝ)^2*(frozen D).energy pt+K*n*(1+Real.log (n+1:ℝ)) := by
    have hh := hvn i hi hs
    rw [Real.log_mul (absVand_pos hx _).ne' (absVand_pos hx _).ne'] at hh
    have hm := mul_le_mul_of_nonneg_right hKv' (show (0:ℝ)≤n*(1+Real.log (n+1:ℝ)) by positivity)
    have henergy := mul_le_mul_of_nonneg_left (frozen_energy_le_nodeEnergy D pt) (sq_nonneg (n:ℝ))
    rw [add_comm (1:ℝ) (n:ℝ)] at hh
    nlinarith
  have hf' (j : Fin k) : nodeField D i n (scaledConfig D γ (pt 0) n (q j))≤
      -2*(n:ℝ)*(frozen D).potential pt (scaledConfig D γ (pt 0) n (q j))+
      (K*potentialWindow n (scaledConfig D γ (pt 0) n (q j))+
      if NearLabel D (pt 0) n (q j) then K*n*(1+Real.log (n+1:ℝ)) else 0) := by
    have hh := hfn i hi hs (q j) (hq j)
    have hm := mul_le_mul_of_nonneg_right hKf'
      (zero_le_one.trans (potentialWindow_one_le n (scaledConfig D γ (pt 0) n (q j))))
    have hm' := mul_le_mul_of_nonneg_right hKf' (show (0:ℝ)≤n*(1+Real.log (n+1:ℝ)) by positivity)
    split_ifs at * <;> nlinarith
  have hp' (a : ℕ) (ha : a∈S) := (hpn i hi hs a (hS ha)).trans
    (show _≤-2*(n:ℝ)*(frozen D).potential pt ((a:ℂ)/(n:ℂ))+K*(1+Real.log (n+1:ℝ)) from
      by linarith [mul_le_mul_of_nonneg_right hKp' hL])
  have hh := cauchy_pair_of_log_bounds (scaledConfig D γ (pt 0) n ∘ q)
    (fun j:ℕ => (j:ℂ)/(n:ℂ)) hx (D.rows i) (D.cols i) S
    (fun a ha => Finset.mem_union_left _ (hS ha))
    (fun a ha => Finset.mem_union_left _ (hS ha)) s t hsi hti hsR htC hZ hclear
    _ (fun j => -2*(n:ℝ)*(frozen D).potential pt (scaledConfig D γ (pt 0) n (q j)))
    (fun j => K*potentialWindow n (scaledConfig D γ (pt 0) n (q j))+
      if NearLabel D (pt 0) n (q j) then K*n*(1+Real.log (n+1:ℝ)) else 0)
    (fun a => -2*(n:ℝ)*(frozen D).potential pt ((a:ℂ)/(n:ℂ)))
    (fun _ => K*(1+Real.log (n+1:ℝ))) hv' hf' hp'
  simp only [Finset.sum_const,Finset.sum_const_zero,nsmul_eq_mul] at hh
  have hQ : 0≤configInteraction D γ (pt 0) n S q := (unit_interaction_positive _ hZ).le
  have hF : 0≤bareFields D pt γ n S q := by unfold bareFields;positivity
  have hm := mul_le_mul_of_nonneg_right he
    (mul_nonneg (mul_nonneg (Real.exp_pos (-(n:ℝ)^2*(frozen D).energy pt)).le hQ) hF)
  apply hh.trans
  convert hm using 1 <;> simp only [Real.exp_add,bareFields,configInteraction] <;> ring

#print axioms normalized_configuration_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

