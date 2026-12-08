module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Frozen
public import CatalanCore.Uniform.Decay.Class.ClassDB1

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy
open Filter
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open scoped BigOperators

/-- The punctured potential at a retained common probe has logarithmic error,
uniformly over every bounded deletion mode. -/
theorem member_probe_potential_error (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i = n →
      ∀ a ∈ D.toClassDDesign.common i,
      -Real.log (nodeDerivAbs (fun j : ℕ => (j:ℂ)/(n:ℂ)) (D.toClassDDesign.rows i) a)-
        Real.log (nodeDerivAbs (fun j : ℕ => (j:ℂ)/(n:ℂ)) (D.toClassDDesign.cols i) a) ≤
        -2*(n:ℝ)*(frozen D).potential pt ((a:ℂ)/(n:ℂ))+K*(1+Real.log (n+1:ℝ)) := by
  obtain ⟨B,hB,hBc,hBr,hBq⟩ := D.exists_nodeBound
  let K : ℝ := |D.blocks.C3 B|+2*D.depthBound*(1+Real.log (1+B))
  have hBLog : 0 ≤ Real.log (1+B) := Real.log_nonneg (by linarith)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp D.depth_le
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (D.stride*r₀),eventually_gt_atTop 0] with n hn hn0 i hi hs a ha
  have hr : r₀ ≤ i.1 := by rw [← hs] at hn; exact Nat.le_of_mul_le_mul_left hn D.stride_pos
  have hd := (D.toClassDDesign.deleted_card_le i hi).trans (hr₀ i.1 hr)
  have hh := D.member_probe_log_bound i hs hn0 hB hBc hBr hBq hd ha
  dsimp only at hh
  rw [← frozen_potential D pt] at hh
  have hE := D.blocks.E3_le hn0 hB
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn0
  have hlogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hnR
  have hlogn1 : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by linarith)
  have hln : Real.log (n:ℝ) ≤ Real.log (n+1:ℝ) := Real.log_le_log (by linarith) (by linarith)
  have hE' : D.blocks.E3 n B ≤ |D.blocks.C3 B| *(1+Real.log (n+1:ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right (le_abs_self (D.blocks.C3 B)) (by positivity : 0≤1+Real.log (n+1:ℝ))
    have heq : 1+Real.log (1+(n:ℝ))=1+Real.log (n+1:ℝ) := by rw [add_comm (1:ℝ) (n:ℝ)]
    rw [heq] at hE
    exact hE.trans hmul
  have hL : Real.log (n:ℝ)+Real.log (1+B) ≤ (1+Real.log (1+B))*(1+Real.log (n+1:ℝ)) := by
    nlinarith [mul_nonneg hBLog hlogn1]
  have hm := mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤2*D.depthBound by positivity)
  dsimp [K]
  nlinarith

/-- The sum over any chosen probes costs only their number times O(log n). -/
theorem member_probe_sum_error (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i = n →
      ∀ S : Finset ℕ, S ⊆ D.toClassDDesign.common i →
      (∑ a ∈ S, (-Real.log (nodeDerivAbs (fun j : ℕ => (j:ℂ)/(n:ℂ)) (D.toClassDDesign.rows i) a)-
        Real.log (nodeDerivAbs (fun j : ℕ => (j:ℂ)/(n:ℂ)) (D.toClassDDesign.cols i) a))) ≤
        -2*(n:ℝ)*(∑ a ∈ S,(frozen D).potential pt ((a:ℂ)/(n:ℂ)))+
          K*S.card*(1+Real.log (n+1:ℝ)) := by
  obtain ⟨K,hK,h⟩ := member_probe_potential_error D pt
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn i hi hs S hS
  have hh := Finset.sum_le_sum (fun a ha => hn i hi hs a (hS ha))
  apply hh.trans_eq
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms member_probe_potential_error
#print axioms member_probe_sum_error
end CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy


