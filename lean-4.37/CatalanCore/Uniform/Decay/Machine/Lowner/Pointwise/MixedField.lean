module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.NearField
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.ArmField

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Set Filter
open CatalanCore.Uniform.Decay.Class
open NodeEnergy
open scoped BigOperators Classical

noncomputable def scaledConfig (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    (n : ℕ) (q : ArcLabel D) : ℂ := configHelper D γ x n q/(n:ℂ)

def NearLabel (D : ClassDRationalDesign) (x : ℝ) (n : ℕ) : ArcLabel D → Prop :=
  Sum.elim (fun _ => False) (fun q => -1<(helperPoint D ((n:ℝ)*x) q).re)

noncomputable def nodeField (D : ClassDRationalDesign) (i : D.familyOf.ι) (n : ℕ) (z : ℂ) : ℝ :=
  -(∑ j ∈ D.toClassDDesign.rows i,Real.log ‖z-(j:ℂ)/(n:ℂ)‖)-
    (∑ j ∈ D.toClassDDesign.cols i,Real.log ‖z-(j:ℂ)/(n:ℂ)‖)

/-- One node-field bound for every actual contour/residue label. The extra coarse
term is confined to a uniformly bounded set of endpoint helpers. -/
theorem mixed_node_field_error (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) :
    ∃ K : ℝ,0≤K ∧ ∀ᶠ n : ℕ in atTop,∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i=n →
      ∀ q : ArcLabel D,arcActive D (pt 0) n i.1 q →
      nodeField D i n (scaledConfig D γ (pt 0) n q) ≤
        -2*(n:ℝ)*(frozen D).potential pt (scaledConfig D γ (pt 0) n q)+
        K*potentialWindow n (scaledConfig D γ (pt 0) n q)+
        (if NearLabel D (pt 0) n q then K*n*(1+Real.log (n+1:ℝ)) else 0) := by
  classical
  obtain ⟨a,ha,hactive⟩ := active_helper_bound D (pt 0) hΓ.1
  obtain ⟨Kc,hKc,hcont⟩ := member_node_potential_error D pt (reflectedContour γ) hΓ
  obtain ⟨Ka,hKa,harm⟩ := arm_node_field_error D pt a 1 ha (by norm_num)
  obtain ⟨Kb,hKb,hnear⟩ := near_helper_node_field_error D pt
  let K := Kc+Ka+Kb
  have hK : 0≤K := by dsimp [K];positivity
  have hKc' : Kc≤K := by dsimp [K];linarith
  have hKa' : Ka≤K := by dsimp [K];linarith
  have hKb' : Kb≤K := by dsimp [K];linarith
  refine ⟨K,hK,?_⟩
  filter_upwards [hcont,harm,hnear,eventually_gt_atTop 0] with n hcn han hbn hn i hi hs q hq
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hlog : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)
  have hw (z : ℂ) : 0≤potentialWindow n z := zero_le_one.trans (potentialWindow_one_le n z)
  have hcpoint (z : ℂ) (hz : (z,0,0)∈(reflectedContour γ).support) :
      nodeField D i n z≤-2*(n:ℝ)*(frozen D).potential pt z+K*potentialWindow n z := by
    have hh := (abs_le.mp (hcn i hi hs (z,0,0) hz)).1
    have hm := mul_le_mul_of_nonneg_right hKc' (hw z)
    dsimp [nodeField] at *
    linarith
  rcases q with (t|t)|q
  · have he : scaledConfig D γ (pt 0) n (Sum.inl (Sum.inl t))=γ t := by
      dsimp [scaledConfig,configHelper]
      field_simp
    rw [if_neg (show ¬NearLabel D (pt 0) n (Sum.inl (Sum.inl t)) from not_false),add_zero,he]
    apply hcpoint
    refine ⟨{γ:=γ,J:=Ioi 0,bank:=0},by simp [reflectedContour],t,hq,rfl⟩
  · have he : scaledConfig D γ (pt 0) n (Sum.inl (Sum.inr t))=star (γ t) := by
      dsimp [scaledConfig,configHelper]
      field_simp
    rw [if_neg (show ¬NearLabel D (pt 0) n (Sum.inl (Sum.inr t)) from not_false),add_zero,he]
    apply hcpoint
    refine ⟨{γ:=fun t => star (γ t),J:=Ioi 0,bank:=0},by simp [reflectedContour],t,hq,rfl⟩
  · by_cases hbad : NearLabel D (pt 0) n (Sum.inr q)
    · rw [if_pos hbad]
      change -1<(helperPoint D ((n:ℝ)*pt 0) q).re at hbad
      simp only [scaledConfig,configHelper,Sum.elim_inr]
      have hh := hbn i hs ((n:ℝ)*pt 0) q hbad
      change nodeField D i n (helperPoint D ((n:ℝ)*pt 0) q/(n:ℂ))≤_ at hh
      have hm := mul_le_mul_of_nonneg_right hKb' (show (0:ℝ)≤n*(1+Real.log (n+1:ℝ)) by positivity)
      have hW := mul_nonneg hK (hw (helperPoint D ((n:ℝ)*pt 0) q/(n:ℂ)))
      change nodeField D i n (helperPoint D ((n:ℝ)*pt 0) q/(n:ℂ))≤_
      nlinarith
    · rw [if_neg hbad,add_zero]
      change ¬-1<(helperPoint D ((n:ℝ)*pt 0) q).re at hbad
      simp only [scaledConfig,configHelper,Sum.elim_inr]
      have him : (helperPoint D ((n:ℝ)*pt 0) q).im=0 := by simp [helperPoint]
      have hleft : (1:ℝ)≤-(helperPoint D ((n:ℝ)*pt 0) q).re := by linarith
      have hh := han i hi hs _ him hleft (hactive n i.1 hn hs q hq)
      change nodeField D i n (helperPoint D ((n:ℝ)*pt 0) q/(n:ℂ))≤_ at hh
      have hL : 1+Real.log (n+1:ℝ)≤potentialWindow n (helperPoint D ((n:ℝ)*pt 0) q/(n:ℂ)) := by
        dsimp [potentialWindow]
        have hz := Real.log_nonneg (show (1:ℝ)≤1+‖helperPoint D ((n:ℝ)*pt 0) q/(n:ℂ)‖ by linarith [norm_nonneg (helperPoint D ((n:ℝ)*pt 0) q/(n:ℂ))])
        linarith
      have hm := mul_le_mul hKa' hL (by positivity : 0≤1+Real.log (n+1:ℝ)) hK
      change nodeField D i n (helperPoint D ((n:ℝ)*pt 0) q/(n:ℂ))≤_
      linarith

/-- In an injective configuration, only a fixed number of helpers can incur the
coarse endpoint cost, independently of scale or deletion mode. -/
theorem near_labels_count (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) (n k : ℕ)
    (q : Fin k → ArcLabel D) (hq : Function.Injective (scaledConfig D γ x n ∘ q)) :
    (Finset.univ.filter (fun j => NearLabel D x n (q j))).card≤5*Fintype.card (Helper D) := by
  classical
  let B := Finset.univ.filter (fun j => NearLabel D x n (q j))
  let L : Finset (ArcLabel D) := (nearHelperLabels D).image Sum.inr
  have hqi : Function.Injective q := fun i j he => hq (congrArg (scaledConfig D γ x n) he)
  have hsub : B.image q⊆L := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have hn := (Finset.mem_filter.mp hj).2
    rcases he : q j with t|v
    · simpa [NearLabel,he] using hn
    · apply Finset.mem_image.mpr
      refine ⟨v,?_,rfl⟩
      exact nearHelperLabels_mem D ((n:ℝ)*x) v (by simpa [NearLabel,he] using hn)
  change B.card≤_
  calc
    _ = (B.image q).card := (Finset.card_image_of_injective B hqi).symm
    _ ≤ L.card := Finset.card_le_card hsub
    _ ≤ (nearHelperLabels D).card := Finset.card_image_le
    _ = _ := nearHelperLabels_card D

#print axioms mixed_node_field_error
#print axioms near_labels_count
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise





