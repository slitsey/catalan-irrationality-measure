module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Metadata

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Filter Set
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators Classical

 theorem arcDensity_nonneg (D : ClassDRationalDesign) (γ : ℝ → ℂ) (n : ℕ)
    (q : ArcLabel D) : 0≤arcDensity D γ n q := by
  rcases q with (t|t)|q <;> simp only [arcDensity,Sum.elim_inl,Sum.elim_inr] <;> positivity

 theorem contour_arc_weight (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    (n r : ℕ) (hn : 0<n) (v : ℝ ⊕ ℝ) :
    ‖arcWeight D γ n r (Sum.inl v)‖ =
      contourWeight D n (configSite D γ x n (Sum.inl v))*arcDensity D γ n (Sum.inl v) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  rcases v with t|t <;>
    simp [arcWeight,contourWeight,configSite,scaledConfig,configHelper,arcDensity,
      mul_div_cancel_left₀ _ hnC,norm_mul,norm_neg,Complex.norm_natCast] <;> field_simp <;> ring

 theorem residue_source_weight_near (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (ρ : ℝ) (r n : ℕ) (hn : 0<n) (q : (GroupedResidueLabel D)) :
    ‖groupedResidueWeight D r q‖*Real.exp (-2*(n:ℝ)*(frozen D).potential pt
      (scaledConfig D γ (pt 0) n (Sum.inr q))) ≤
      (1+∑ j,‖((D.pole j).weight:ℂ)‖)*
      Real.exp (if NearLabel D (pt 0) n (Sum.inr q) then (n:ℝ)*|ρ| else 0)*
      configGasWeight D pt γ ρ n (Sum.inr q) := by
  let s := configSite D γ (pt 0) n (Sum.inr q)
  have hv := helper_site_valid D γ (pt 0) n q
  have hr := helper_site_real D γ (pt 0) n q
  have hcoef : ‖groupedResidueWeight D r q‖≤1+∑ j,‖((D.pole j).weight:ℂ)‖ := by
    have := groupedResidueWeight_bound D r q
    linarith
  have he : configGasWeight D pt γ ρ n (Sum.inr q)=
      Real.exp (-(n:ℝ)*(2*(frozen D).potential pt s.1+ρ*(ep D).probeInd 0 s)) := by
    rw [configGasWeight,atomWeight,fugMod_eq_one D 0 s hv,one_mul,gasA_eq D ρ pt 0 s hv hr]
  have hcost : (n:ℝ)*ρ*(ep D).probeInd 0 s≤
      if NearLabel D (pt 0) n (Sum.inr q) then (n:ℝ)*|ρ| else 0 := by
    by_cases hq : NearLabel D (pt 0) n (Sum.inr q)
    · rw [if_pos hq]
      have hI := probeInd_range D 0 s
      have hh : ρ*(ep D).probeInd 0 s≤|ρ| := by
        calc
          _ ≤ |ρ| *(ep D).probeInd 0 s := mul_le_mul_of_nonneg_right (le_abs_self ρ) hI.1
          _ ≤ |ρ| := by nlinarith [abs_nonneg ρ]
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    · rw [if_neg hq,show (ep D).probeInd 0 s=0 from helper_probe_zero D γ (pt 0) n hn q hq]
      simp
  have hex : Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1)≤
      Real.exp (if NearLabel D (pt 0) n (Sum.inr q) then (n:ℝ)*|ρ| else 0)*
      configGasWeight D pt γ ρ n (Sum.inr q) := by
    rw [he,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hc : 0≤1+∑ j,‖((D.pole j).weight:ℂ)‖ := by positivity
  calc
    _ ≤ (1+∑ j,‖((D.pole j).weight:ℂ)‖)*Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hex hc

/-- All actual arc weights, including the finitely many endpoint helpers, are
bounded by their gas fields with only a polynomial scale cost and a bounded-count
endpoint cost. The arc density is kept explicit for the measure conversion. -/
 theorem arc_source_weight (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ) :
    ∃ C : ℝ,1≤C ∧ ∃ p : ℕ,∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ q : ArcLabel D,
      arcActive D (pt 0) n r q →
      ‖arcWeight D γ n r q‖*Real.exp (-2*(n:ℝ)*(frozen D).potential pt
        (scaledConfig D γ (pt 0) n q)) ≤
        (C*(n:ℝ)^p)*arcDensity D γ n q*
        Real.exp (if NearLabel D (pt 0) n q then (n:ℝ)*|ρ| else 0)*
        configGasWeight D pt γ ρ n q := by
  obtain ⟨C,hC,p,h⟩ := contour_source_weight D pt (reflectedContour γ) hΓ
  let A := 1+C+(1+∑ j,‖((D.pole j).weight:ℂ)‖)
  have hsum : 0≤∑ j,‖((D.pole j).weight:ℂ)‖ := by positivity
  have hA : 1≤A := by dsimp [A];linarith
  have hCA : C≤A := by dsimp [A];linarith
  have hRA : 1+∑ j,‖((D.pole j).weight:ℂ)‖≤A := by dsimp [A];linarith
  refine ⟨A,hA,p,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hnpos r q hq
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hnpos
  have hpow : (1:ℝ)≤(n:ℝ)^p := one_le_pow₀ hn1
  have hscale : C*(n:ℝ)^p≤A*(n:ℝ)^p := mul_le_mul_of_nonneg_right hCA (by positivity)
  rcases q with (t|t)|q
  · have hs : configSite D γ (pt 0) n (Sum.inl (Sum.inl t))∈(reflectedContour γ).support := by
      have hnC : (n:ℂ)≠0 := by exact_mod_cast hnpos.ne'
      simp only [configSite,scaledConfig,configHelper,Sum.elim_inl,mul_div_cancel_left₀ _ hnC]
      exact ⟨{γ:=γ,J:=Ioi 0,bank:=0},by simp [reflectedContour],t,hq,rfl⟩
    have hh := hn 0 _ hs
    rw [contour_arc_weight D γ (pt 0) n r hnpos,if_neg (show ¬NearLabel D (pt 0) n (Sum.inl (Sum.inl t)) from not_false),Real.exp_zero,mul_one]
    change _≤_*_*Real.exp _
    have hm := mul_le_mul_of_nonneg_right hh (arcDensity_nonneg D γ n (Sum.inl (Sum.inl t)))
    change (contourWeight D n (configSite D γ (pt 0) n (Sum.inl (Sum.inl t)))*Real.exp (-2*(n:ℝ)*(frozen D).potential pt (scaledConfig D γ (pt 0) n (Sum.inl (Sum.inl t)))))*arcDensity D γ n (Sum.inl (Sum.inl t))≤_ at hm
    have hm' := mul_le_mul_of_nonneg_right hscale (mul_nonneg (arcDensity_nonneg D γ n (Sum.inl (Sum.inl t))) (Real.exp_pos (-(n:ℝ)*(ep D).gasV pt 0 (configSite D γ (pt 0) n (Sum.inl (Sum.inl t))))).le)
    nlinarith
  · have hs : configSite D γ (pt 0) n (Sum.inl (Sum.inr t))∈(reflectedContour γ).support := by
      have hnC : (n:ℂ)≠0 := by exact_mod_cast hnpos.ne'
      simp only [configSite,scaledConfig,configHelper,Sum.elim_inl,Sum.elim_inr,mul_div_cancel_left₀ _ hnC]
      exact ⟨{γ:=fun t=>star (γ t),J:=Ioi 0,bank:=0},by simp [reflectedContour],t,hq,rfl⟩
    have hh := hn 0 _ hs
    rw [contour_arc_weight D γ (pt 0) n r hnpos,if_neg (show ¬NearLabel D (pt 0) n (Sum.inl (Sum.inr t)) from not_false),Real.exp_zero,mul_one]
    change _≤_*_*Real.exp _
    have hm := mul_le_mul_of_nonneg_right hh (arcDensity_nonneg D γ n (Sum.inl (Sum.inr t)))
    change (contourWeight D n (configSite D γ (pt 0) n (Sum.inl (Sum.inr t)))*Real.exp (-2*(n:ℝ)*(frozen D).potential pt (scaledConfig D γ (pt 0) n (Sum.inl (Sum.inr t)))))*arcDensity D γ n (Sum.inl (Sum.inr t))≤_ at hm
    have hm' := mul_le_mul_of_nonneg_right hscale (mul_nonneg (arcDensity_nonneg D γ n (Sum.inl (Sum.inr t))) (Real.exp_pos (-(n:ℝ)*(ep D).gasV pt 0 (configSite D γ (pt 0) n (Sum.inl (Sum.inr t))))).le)
    nlinarith
  · have hh := residue_source_weight_near D pt γ ρ r n hnpos q
    have hscale' : 1+∑ j,‖((D.pole j).weight:ℂ)‖≤A*(n:ℝ)^p := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hscale'
      (mul_nonneg (Real.exp_pos (if NearLabel D (pt 0) n (Sum.inr q) then (n:ℝ)*|ρ| else 0)).le
        (configGasWeight_nonneg D pt γ ρ n (Sum.inr q)))
    simpa only [arcWeight,Sum.elim_inr,arcDensity,mul_one,mul_assoc] using hh.trans (by simpa only [mul_assoc] using hm)

#print axioms arc_source_weight
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise




