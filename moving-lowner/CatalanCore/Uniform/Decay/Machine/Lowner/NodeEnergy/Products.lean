module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Data
public import CatalanCore.Uniform.Decay.Class.ClassDB1

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy
open Filter
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA
open scoped BigOperators

/-- The fixed node products, including every bounded-deletion mode, have one
uniform O(n log n) error above their separate row/column continuum energies. -/
theorem member_products_log_error (D : ClassDRationalDesign) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i = n →
      Real.log (absVand (fun j : ℕ => (j : ℂ)/(n : ℂ)) (D.toClassDDesign.rows i) *
        absVand (fun j : ℕ => (j : ℂ)/(n : ℂ)) (D.toClassDDesign.cols i)) ≤
      -(n : ℝ)^2*D.blocks.nodeEnergy + K*n*(1+Real.log (1+n)) := by
  obtain ⟨B,hB,hBc,hBr,hBq⟩ := D.exists_nodeBound
  let G := D.blocks
  let H : ℝ := 2*(G.totalMass : ℝ)+|(G.rowConst:ℝ)|+|(G.colConst:ℝ)|
  let d : ℝ := D.depthBound
  let A : ℝ := 1+Real.log (1+B)
  let K : ℝ := G.C4 B/2+H*d*A
  have hH : 0 ≤ H := by dsimp [H]; have := G.totalMass_nonneg'; positivity
  have hA : 0 ≤ A := by dsimp [A]; have := Real.log_nonneg (show (1:ℝ)≤1+B by linarith); positivity
  have hK : 0 ≤ K := by dsimp [K,d]; have := G.C4_nonneg B hB; positivity
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp D.depth_le
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (D.stride*r₀),eventually_ge_atTop 1] with n hn hn1 i hi hs
  have hn0 : 0 < n := by omega
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnR : (0:ℝ) ≤ n := by positivity
  have hr : r₀ ≤ i.1 := by
    rw [← hs] at hn
    exact Nat.le_of_mul_le_mul_left hn D.stride_pos
  have hd : (D.toClassDDesign.deleted i).card ≤ D.depthBound :=
    (D.toClassDDesign.deleted_card_le i hi).trans (hr₀ i.1 hr)
  have hdR : ((D.toClassDDesign.deleted i).card : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd
  have hc : (((G.geometry n).rows.card : ℝ)+(G.geometry n).cols.card) ≤ H*n := by
    have h1 := (abs_le.mp (G.card_rows_bound n)).2
    have h2 := (abs_le.mp (G.card_cols_bound n)).2
    have h3 := le_mul_of_one_le_right (abs_nonneg (G.rowConst : ℝ)) hnr
    have h4 := le_mul_of_one_le_right (abs_nonneg (G.colConst : ℝ)) hnr
    dsimp [H]
    linarith [le_abs_self (G.rowConst : ℝ),le_abs_self (G.colConst : ℝ)]
  have hlogB : 0 ≤ Real.log (1+B) := Real.log_nonneg (by linarith)
  have hlogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hnr
  have hlog1n : 0 ≤ Real.log (1+(n:ℝ)) := Real.log_nonneg (by linarith)
  have hl : Real.log (n:ℝ) ≤ Real.log (1+(n:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hE : Real.log (n:ℝ)+Real.log (1+B) ≤ A*(1+Real.log (1+n)) := by
    dsimp [A]
    nlinarith [mul_nonneg hlogB hlog1n]
  have hdel : (((G.geometry n).rows.card : ℝ)+(G.geometry n).cols.card)*
      (D.toClassDDesign.deleted i).card*(Real.log (n:ℝ)+Real.log (1+B)) ≤
      H*d*A*n*(1+Real.log (1+n)) := by
    have hm := mul_le_mul hc hdR (Nat.cast_nonneg _) (mul_nonneg hH hnR)
    have he := mul_le_mul hm hE (add_nonneg hlogn hlogB) (by dsimp [d]; positivity)
    convert he using 1 <;> ring
  have hv := D.member_vand_log_bound i hs hn0 hB hBc hBr hBq
  dsimp only at hv
  change _ ≤ -(n:ℝ)^2*G.nodeEnergy+K*n*(1+Real.log (1+n))
  change _ ≤ -(n:ℝ)^2*G.nodeEnergy+G.C4 B*n*(1+Real.log (1+n))/2+
    (((G.geometry n).rows.card : ℝ)+(G.geometry n).cols.card)*
      (D.toClassDDesign.deleted i).card*(Real.log (n:ℝ)+Real.log (1+B)) at hv
  dsimp [K]
  nlinarith

/-- Absorb the bounded-deletion error into an arbitrary quadratic epsilon. -/
theorem member_node_products_eventually_separate (D : ClassDRationalDesign) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i = n →
      absVand (fun j : ℕ => (j : ℂ)/(n : ℂ)) (D.toClassDDesign.rows i) *
        absVand (fun j : ℕ => (j : ℂ)/(n : ℂ)) (D.toClassDDesign.cols i) ≤
      Real.exp (ε*(n:ℝ)^2)*Real.exp (-(n:ℝ)^2*D.blocks.nodeEnergy) := by
  obtain ⟨K,hK,hbound⟩ := member_products_log_error D
  have he : ∀ᶠ n : ℕ in atTop, K*n*(1+Real.log (1+n)) ≤ ε*(n:ℝ)^2 := by
    filter_upwards [eventually_remainder_le K (K*(1+Real.log 2)) 0 hε,eventually_ge_atTop 1] with n hn hn1
    have hnR : (1:ℝ)≤n := by exact_mod_cast hn1
    have hl := Real.log_le_log (by positivity : (0:ℝ)<1+n) (show 1+(n:ℝ)≤2*n by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hl
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hl 1) (mul_nonneg hK (by positivity : (0:ℝ)≤n))
    nlinarith
  filter_upwards [hbound,he,eventually_gt_atTop 0] with n hn herr hn0 i hi hs
  have hinj : Function.Injective (fun j : ℕ => (j:ℂ)/(n:ℂ)) := by
    intro a b hab
    have hnC : (n:ℂ)≠0 := by exact_mod_cast hn0.ne'
    exact_mod_cast (div_left_inj' hnC).mp hab
  have hp : 0 < absVand (fun j : ℕ => (j:ℂ)/(n:ℂ)) (D.toClassDDesign.rows i)*
      absVand (fun j : ℕ => (j:ℂ)/(n:ℂ)) (D.toClassDDesign.cols i) :=
    mul_pos (absVand_pos hinj _) (absVand_pos hinj _)
  rw [← Real.exp_log hp,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [hn i hi hs]

#print axioms member_products_log_error
#print axioms member_node_products_eventually_separate
end CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy

