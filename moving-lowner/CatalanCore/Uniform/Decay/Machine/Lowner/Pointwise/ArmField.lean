module

public import CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy.Member
public import CatalanCore.Uniform.Decay.Class.ClassDB1

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Filter
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class
open CatalanLambda.Decay (elog)
open scoped BigOperators

/-- Ordinary arm atoms at bounded scaled positions and fixed unscaled clearance
from the nonnegative nodes have only O(log n) field error, including all deletions. -/
theorem arm_node_field_error (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (a m : ℝ) (ha : 1 ≤ a) (hm : 0 < m) :
    ∃ K : ℝ,0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i=n →
      ∀ z : ℂ,z.im=0 → m ≤ -z.re → ‖z‖ ≤ a*n →
      -(∑ j ∈ D.toClassDDesign.rows i,Real.log ‖z/(n:ℂ)-(j:ℂ)/(n:ℂ)‖)-
        (∑ j ∈ D.toClassDDesign.cols i,Real.log ‖z/(n:ℂ)-(j:ℂ)/(n:ℂ)‖) ≤
      -2*(n:ℝ)*(frozen D).potential pt (z/(n:ℂ))+K*(1+Real.log (n+1:ℝ)) := by
  obtain ⟨B,hB,hBc,hBr,hBq⟩ := D.exists_nodeBound
  let b : ℝ := |Real.log m|+Real.log (1+a+B)
  let K : ℝ := |D.blocks.C1 B a m|+2*D.depthBound*(1+b)
  have hb : 0 ≤ b := by dsimp [b]; have := Real.log_nonneg (show (1:ℝ)≤1+a+B by linarith); positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp D.depth_le
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (D.stride*r₀),eventually_gt_atTop 0] with n hn hn0 i hi hs z hzim hleft hnorm
  have hr : r₀ ≤ i.1 := by rw [← hs] at hn; exact Nat.le_of_mul_le_mul_left hn D.stride_pos
  have hd := (D.toClassDDesign.deleted_card_le i hi).trans (hr₀ i.1 hr)
  have hh := D.member_free_log_bound i hs hn0 hB hBc hBr hBq ha hm z hleft
    (by rw [hzim,abs_zero,mul_zero,add_zero];exact hnorm) hd
  dsimp only at hh
  simp only [hzim,abs_zero,mul_zero,zero_div,add_zero,elog,Finset.sum_neg_distrib] at hh
  rw [← frozen_potential D pt] at hh
  have hE := D.blocks.E1_le (m0 := m) hn0 hB ha
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn0
  have hlog1 : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by linarith)
  have hln : Real.log (n:ℝ) ≤ Real.log (n+1:ℝ) := Real.log_le_log (by linarith) (by linarith)
  have hE' : D.blocks.E1 n B a m ≤ |D.blocks.C1 B a m| *(1+Real.log (n+1:ℝ)) := by
    rw [add_comm (1:ℝ) (n:ℝ)] at hE
    exact hE.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hL : Real.log (n:ℝ)+b ≤ (1+b)*(1+Real.log (n+1:ℝ)) := by
    nlinarith [mul_nonneg hb hlog1]
  have hmul := mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤2*D.depthBound by positivity)
  dsimp [K,b] at *
  nlinarith

#print axioms arm_node_field_error
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

