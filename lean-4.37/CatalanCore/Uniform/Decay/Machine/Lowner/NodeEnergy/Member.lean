module

public import CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy.Potential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Frozen
public import CatalanCore.Uniform.Decay.Class.ClassDCarrier

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy
open Set Filter
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanLambda.Decay (elog)
open scoped BigOperators

/-- Each deleted node has only logarithmic cost, uniformly on a separated scaled region. -/
theorem interval_node_log_error (B η : ℝ) (hB : 0 ≤ B) (hη : 0 < η)
    (n : ℕ) (z : ℂ) (hclear : ∀ t ∈ Icc (0:ℝ) B, η ≤ ‖z-(t:ℂ)‖)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) B) :
    |Real.log ‖z-(t:ℂ)‖| ≤ (1+Real.log (1+B)+|Real.log η|)*potentialWindow n z := by
  have hlo := hclear t ht
  have hu : ‖z-(t:ℂ)‖ ≤ (1+B)*(1+‖z‖) := by
    have hn := norm_sub_le z (t:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] at hn
    nlinarith [ht.2,norm_nonneg z,mul_nonneg hB (norm_nonneg z)]
  have h1 := Real.log_le_log hη hlo
  have h2 := Real.log_le_log (hη.trans_le hlo) hu
  have hBLog := Real.log_nonneg (show (1:ℝ)≤1+B by linarith)
  have hzLog := Real.log_nonneg (show (1:ℝ)≤1+‖z‖ by linarith [norm_nonneg z])
  have hMLog : Real.log ((1+B)*(1+‖z‖)) = Real.log (1+B)+Real.log (1+‖z‖) :=
    Real.log_mul (by positivity) (by positivity)
  have hlog : |Real.log ‖z-(t:ℂ)‖| ≤ Real.log (1+B)+Real.log (1+‖z‖)+|Real.log η| := by
    rw [hMLog] at h2
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (Real.log η),le_abs_self (Real.log η)]
  have hW := potentialWindow_one_le n z
  have hS := le_mul_of_one_le_right (add_nonneg hBLog (abs_nonneg (Real.log η))) hW
  have hln := Real.log_nonneg (show (1:ℝ)≤n+1 by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  dsimp [potentialWindow] at *
  nlinarith

/-- The actual full or bounded-deleted member has the frozen potential on every
allowed contour, with an O(log(n+1)+log(1+norm(z))+1) error. -/
theorem member_node_potential_error (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i = n →
      ∀ s ∈ Γ.support,
      |(∑ j ∈ D.toClassDDesign.rows i, Real.log ‖s.1-(j:ℂ)/(n:ℂ)‖)+
        (∑ j ∈ D.toClassDDesign.cols i, Real.log ‖s.1-(j:ℂ)/(n:ℂ)‖)-
        2*(n:ℝ)*(frozen D).potential pt s.1| ≤ K*potentialWindow n s.1 := by
  obtain ⟨B,hB,hBc,hBr,hBq⟩ := D.exists_nodeBound
  obtain ⟨η,hη,hclear⟩ := allowed_contour_node_clearance D pt Γ hΓ B hB
  obtain ⟨K,hK,hfull⟩ := full_node_potential_error D.blocks B η hB hη hBc hBr hBq
  let A : ℝ := 1+Real.log (1+B)+|Real.log η|
  have hA : 0 ≤ A := by dsimp [A]; have := Real.log_nonneg (show (1:ℝ)≤1+B by linarith); positivity
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp D.depth_le
  refine ⟨K+2*D.depthBound*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (D.stride*r₀),eventually_gt_atTop 0] with n hn hn0 i hi hs s hsΓ
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hr : r₀ ≤ i.1 := by rw [← hs] at hn; exact Nat.le_of_mul_le_mul_left hn D.stride_pos
  have hd := (D.toClassDDesign.deleted_card_le i hi).trans (hr₀ i.1 hr)
  have hdR : ((D.toClassDDesign.deleted i).card:ℝ) ≤ D.depthBound := by exact_mod_cast hd
  have hg : D.geometry i.1 = D.blocks.geometry n :=
    (D.geometry_eq _).trans (congrArg D.blocks.geometry hs)
  let S := D.toClassDDesign.deleted i
  let R := (D.blocks.geometry n).rows
  let C := (D.blocks.geometry n).cols
  let g : ℕ → ℝ := fun j => Real.log ‖s.1-(j:ℂ)/(n:ℂ)‖
  have hR : D.toClassDDesign.rows i = R\S := by rw [D.toClassDDesign.rows_eq_sdiff,hg]
  have hC : D.toClassDDesign.cols i = C\S := by rw [D.toClassDDesign.cols_eq_sdiff,hg]
  have hS : S ⊆ (D.blocks.geometry n).C := by
    change (D.geometry i.1).C\D.toClassDDesign.common i ⊆ _
    rw [hg]
    exact Finset.sdiff_subset
  have hSR : S ⊆ R := fun j hj => Finset.mem_union_left _ (hS hj)
  have hSC : S ⊆ C := fun j hj => Finset.mem_union_left _ (hS hj)
  have hnode (j : ℕ) (hj : j ∈ S) : |g j| ≤ A*potentialWindow n s.1 := by
    have hjB := BlockGeom.node_lt_bound D.blocks.common n j hBc (hS hj)
    have ht : (j:ℝ)/(n:ℝ) ∈ Icc (0:ℝ) B :=
      ⟨div_nonneg (Nat.cast_nonneg _) hnR.le,(div_le_iff₀ hnR).mpr hjB⟩
    simpa only [A,g,Complex.ofReal_div,Complex.ofReal_natCast] using
      interval_node_log_error B η hB hη n s.1 (hclear s hsΓ) _ ht
  have hsum : |∑ j ∈ S,g j| ≤ D.depthBound*A*potentialWindow n s.1 := by
    have hh : |∑ j ∈ S,g j| ≤ (S.card:ℝ)*(A*potentialWindow n s.1) := by
      calc
        _ ≤ ∑ j ∈ S,|g j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ S,A*potentialWindow n s.1 := Finset.sum_le_sum hnode
        _ = _ := by simp
    have hm := mul_le_mul_of_nonneg_right hdR (mul_nonneg hA (zero_le_one.trans (potentialWindow_one_le n s.1)))
    nlinarith
  have hF : |(∑ j ∈ R,g j)+(∑ j ∈ C,g j)-2*(n:ℝ)*(frozen D).potential pt s.1| ≤
      K*potentialWindow n s.1 := by
    have hh := hfull n hn0 s.1 (hclear s hsΓ)
    have he : (∑ j ∈ R,g j)+(∑ j ∈ C,g j)-2*(n:ℝ)*(frozen D).potential pt s.1 =
        -((∑ j ∈ R,elog s.1 ((j:ℂ)/(n:ℂ)))+(∑ j ∈ C,elog s.1 ((j:ℂ)/(n:ℂ)))-
          2*(n:ℝ)*D.blocks.nodePot s.1) := by
      simp only [g,elog,Finset.sum_neg_distrib,frozen_potential,D.potC_nodeMeasure]
      ring
    rw [he,abs_neg]
    exact hh
  have he : (∑ j ∈ D.toClassDDesign.rows i,g j)+(∑ j ∈ D.toClassDDesign.cols i,g j)-
      2*(n:ℝ)*(frozen D).potential pt s.1 =
      ((∑ j ∈ R,g j)+(∑ j ∈ C,g j)-2*(n:ℝ)*(frozen D).potential pt s.1)-2*∑ j ∈ S,g j := by
    rw [hR,hC]
    have hrSum := Finset.sum_sdiff hSR (f := g)
    have hcSum := Finset.sum_sdiff hSC (f := g)
    linarith
  change |(∑ j ∈ D.toClassDDesign.rows i,g j)+(∑ j ∈ D.toClassDDesign.cols i,g j)-
      2*(n:ℝ)*(frozen D).potential pt s.1| ≤ _
  rw [he]
  have hh := abs_sub_le ((∑ j ∈ R,g j)+(∑ j ∈ C,g j)-2*(n:ℝ)*(frozen D).potential pt s.1) 0 (2*∑ j ∈ S,g j)
  simp only [sub_zero,zero_sub,abs_neg] at hh
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  nlinarith

#print axioms interval_node_log_error
#print axioms member_node_potential_error
end CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy


