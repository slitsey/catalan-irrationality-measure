module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Normalized
import all CatalanCore.Uniform.Decay.Class.ClassDB1

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Set
open CatalanCore.Uniform.Decay.Class
open CatalanLambda.Decay (cexpr)
open scoped BigOperators Classical

 theorem active_continuum_site (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    (n r : ℕ) (hn : 0<n) (v : ℝ⊕ℝ) (hv : arcActive D x n r (Sum.inl v)) :
    (scaledConfig D γ x n (Sum.inl v),0,0)∈(reflectedContour γ).support := by
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  rcases v with t|t
  · simp only [scaledConfig,configHelper,Sum.elim_inl,mul_div_cancel_left₀ _ hnC]
    exact ⟨{γ:=γ,J:=Ioi 0,bank:=0},by simp [reflectedContour],t,hv,rfl⟩
  · simp only [scaledConfig,configHelper,Sum.elim_inl,Sum.elim_inr,mul_div_cancel_left₀ _ hnC]
    exact ⟨{γ:=fun t=>star (γ t),J:=Ioi 0,bank:=0},by simp [reflectedContour],t,hv,rfl⟩

 theorem active_helper_ne_nat (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (n r : ℕ) (hn : 0<n)
    (q : ArcLabel D) (hq : arcActive D (pt 0) n r q) (a : ℕ) :
    configHelper D γ (pt 0) n q≠(a:ℂ) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  rcases q with v|q
  · have hs := active_continuum_site D γ (pt 0) n r hn v hq
    obtain ⟨η,hη,hclear⟩ := NodeEnergy.allowed_contour_node_clearance D pt _ hΓ
      ((a:ℝ)/(n:ℝ)) (by positivity)
    intro he
    have hd := hclear _ hs ((a:ℝ)/(n:ℝ)) ⟨by positivity,le_rfl⟩
    have he' : scaledConfig D γ (pt 0) n (Sum.inl v)=(a:ℂ)/(n:ℂ) := by
      dsimp [scaledConfig]
      rw [he]
    rw [he'] at hd
    push_cast at hd
    simp only [sub_self,norm_zero] at hd
    linarith
  · exact helperPoint_ne_nat D ((n:ℝ)*pt 0) q a

 theorem scaled_configuration_injective (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    {n k : ℕ} (hn : 0<n) (S : Finset ℕ) (q : Fin k → ArcLabel D)
    (hz : Function.Injective (configHelper D γ x n ∘ q))
    (hclear : ∀ j (a : ℕ),configHelper D γ x n (q j)≠(a:ℂ)) :
    Function.Injective (Sum.elim (scaledConfig D γ x n ∘ q) (fun a:S => (a:ℂ)/(n:ℂ))) :=
  CatalanCore.Uniform.Decay.Class.scaled_positions_injective hn S _ hz hclear

 theorem cauchy_rescale_norm_le {n k : ℕ} (hn : 0<n) (z w : Fin k → ℂ)
    (hz : Function.Injective z) (hw : Function.Injective w) (hc : ∀ i j,z i≠w j) :
    ‖cexpr z w‖≤‖cexpr (fun j=>z j/(n:ℂ)) (fun j=>w j/(n:ℂ))‖ := by
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hz' : Function.Injective (fun j=>z j/(n:ℂ)) := fun i j he=>hz ((div_left_inj₀ hnC).mp he)
  have hw' : Function.Injective (fun j=>w j/(n:ℂ)) := fun i j he=>hw ((div_left_inj₀ hnC).mp he)
  have hc' : ∀ i j,z i/(n:ℂ)≠w j/(n:ℂ) := fun i j he=>hc i j ((div_left_inj₀ hnC).mp he)
  exact (Real.log_le_log_iff (cauchy_norm_pos z w hz hw hc)
    (cauchy_norm_pos _ _ hz' hw' hc')).mp (cauchy_rescale_log_le hn z w hz hw hc)

#print axioms active_helper_ne_nat
#print axioms scaled_configuration_injective
#print axioms cauchy_rescale_norm_le
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

