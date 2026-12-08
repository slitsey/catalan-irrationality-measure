module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Helper
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.AtomContinuity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Frozen
public import CatalanCore.Uniform.Decay.Machine.Lowner.Field

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Set Filter
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class
open scoped BigOperators

/-- Uniform frozen-potential bound in a fixed real compact interval. -/
theorem frozen_potential_compact (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    ∃ M : ℝ,0≤M ∧ ∀ u ∈ Icc (-1:ℝ) 4,|(frozen D).potential pt (u:ℂ)|≤M := by
  have hc : Continuous (fun u : ℝ => (frozen D).potential pt (u:ℂ)) := by
    have he : (fun u : ℝ => (frozen D).potential pt (u:ℂ)) =
        fun u : ℝ => ((atomField D).potential (u:ℂ)).re/2 := by
      funext u
      rw [atomField_re]
      ring
    rw [he]
    exact (atom_field_continuous D).div_const 2
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1:ℝ) 4).Nonempty from ⟨0,by norm_num⟩) hc.abs.continuousOn
  refine ⟨|(frozen D).potential pt (u:ℂ)|,abs_nonneg _,?_⟩
  intro v hv
  have h := hm (show v ∈ Icc (-1:ℝ) 4 from hv)
  exact h

/-- A coarse O(n log n) error for the bounded number of endpoint helpers near
zero. Unlike the ordinary-arm estimate, this permits positive helpers before rounding. -/
theorem near_helper_node_field_error (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    ∃ K : ℝ,0≤K ∧ ∀ᶠ n : ℕ in atTop,∀ i : D.familyOf.ι,
      D.toClassDDesign.nativeScale i=n → ∀ x : ℝ,∀ q : (GroupedResidueLabel D),
      -1<(helperPoint D x q).re →
      -(∑ j ∈ D.toClassDDesign.rows i,Real.log ‖helperPoint D x q/(n:ℂ)-(j:ℂ)/(n:ℂ)‖)-
        (∑ j ∈ D.toClassDDesign.cols i,Real.log ‖helperPoint D x q/(n:ℂ)-(j:ℂ)/(n:ℂ)‖) ≤
      -2*(n:ℝ)*(frozen D).potential pt (helperPoint D x q/(n:ℂ))+
        K*n*(1+Real.log (n+1:ℝ)) := by
  obtain ⟨M,hM,hbound⟩ := frozen_potential_compact D pt
  let δ : ℝ := 1/(helperDenom D:ℝ)
  have hδ : 0<δ := by dsimp [δ,helperDenom]; positivity
  let H : ℝ := 2*(D.blocks.totalMass:ℝ)+(D.blocks.rowConst:ℝ)+D.blocks.colConst
  have hH : 0≤H := by dsimp [H];have := D.blocks.totalMass_nonneg';positivity
  let K : ℝ := H*(1+|Real.log δ|)+2*M
  refine ⟨K,by dsimp [K];positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn i hs x q hnear
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hg : D.geometry i.1=D.blocks.geometry n := (D.geometry_eq _).trans (congrArg D.blocks.geometry hs)
  have hR : (D.toClassDDesign.rows i).card≤(D.blocks.geometry n).rows.card := by
    rw [D.toClassDDesign.rows_eq_sdiff,hg]
    exact Finset.card_le_card Finset.sdiff_subset
  have hC : (D.toClassDDesign.cols i).card≤(D.blocks.geometry n).cols.card := by
    rw [D.toClassDDesign.cols_eq_sdiff,hg]
    exact Finset.card_le_card Finset.sdiff_subset
  have hc : ((D.toClassDDesign.rows i).card:ℝ)+(D.toClassDDesign.cols i).card≤H*n := by
    have hr := (abs_le.mp (D.blocks.card_rows_bound n)).2
    have hcol := (abs_le.mp (D.blocks.card_cols_bound n)).2
    have h1 := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) D.blocks.rowConst) hn1
    have h2 := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) D.blocks.colConst) hn1
    have hR' : ((D.toClassDDesign.rows i).card:ℝ)≤(D.blocks.geometry n).rows.card := by exact_mod_cast hR
    have hC' : ((D.toClassDDesign.cols i).card:ℝ)≤(D.blocks.geometry n).cols.card := by exact_mod_cast hC
    dsimp [H]
    linarith
  have hlogn : 0≤Real.log (n:ℝ) := Real.log_nonneg hn1
  have hlog1 : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by linarith)
  have hln : Real.log (n:ℝ)≤Real.log (n+1:ℝ) := Real.log_le_log hnR (by linarith)
  let E : ℝ := Real.log (n:ℝ)+|Real.log δ|
  have hE : 0≤E := by dsimp [E];positivity
  have hnode (j : ℕ) : -Real.log ‖helperPoint D x q/(n:ℂ)-(j:ℂ)/(n:ℂ)‖≤E := by
    have he : ‖helperPoint D x q/(n:ℂ)-(j:ℂ)/(n:ℂ)‖=‖helperPoint D x q-(j:ℂ)‖/(n:ℝ) := by
      rw [← sub_div,norm_div,Complex.norm_natCast]
    have hl : δ/(n:ℝ)≤‖helperPoint D x q/(n:ℂ)-(j:ℂ)/(n:ℂ)‖ := by
      rw [he]
      exact div_le_div_of_nonneg_right (helper_integer_clearance D x q j) hnR.le
    have hh := Real.log_le_log (div_pos hδ hnR) hl
    rw [Real.log_div hδ.ne' hnR.ne'] at hh
    dsimp [E]
    linarith [neg_le_abs (Real.log δ)]
  have hsums (S : Finset ℕ) : -(∑ j ∈ S,Real.log ‖helperPoint D x q/(n:ℂ)-(j:ℂ)/(n:ℂ)‖)≤(S.card:ℝ)*E := by
    rw [← Finset.sum_neg_distrib]
    have hh := Finset.sum_le_sum (s:=S) (fun j _ => hnode j)
    simpa only [Finset.sum_const,nsmul_eq_mul] using hh
  have hsumR := hsums (D.toClassDDesign.rows i)
  have hsumC := hsums (D.toClassDDesign.cols i)
  have hsum := mul_le_mul_of_nonneg_right hc hE
  have hz : helperPoint D x q/(n:ℂ)=(((helperCoordinate D x q:ℝ)/(n:ℝ):ℝ):ℂ) := by
    simp [helperPoint]
  have hu : (helperCoordinate D x q:ℝ)/(n:ℝ)∈Icc (-1:ℝ) 4 := by
    have he : (helperPoint D x q).re=(helperCoordinate D x q:ℝ) := by simp [helperPoint]
    rw [he] at hnear
    have hup := helper_upper D x q
    rw [he] at hup
    constructor
    · apply (le_div_iff₀ hnR).mpr
      nlinarith
    · apply (div_le_iff₀ hnR).mpr
      nlinarith
  have hpot : (frozen D).potential pt (helperPoint D x q/(n:ℂ))≤M := by
    rw [hz]
    exact (le_abs_self _).trans (hbound _ hu)
  have hEL : E≤(1+|Real.log δ|)*(1+Real.log (n+1:ℝ)) := by
    dsimp [E]
    nlinarith [mul_nonneg (abs_nonneg (Real.log δ)) hlog1]
  have hm := mul_le_mul_of_nonneg_left hEL (mul_nonneg hH hnR.le)
  dsimp [K] at *
  have htail : 0≤2*M*(n:ℝ)*Real.log (n+1:ℝ) := by positivity
  nlinarith [htail,mul_le_mul_of_nonneg_left hpot (show (0:ℝ)≤2*n by positivity)]

#print axioms near_helper_node_field_error
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise


