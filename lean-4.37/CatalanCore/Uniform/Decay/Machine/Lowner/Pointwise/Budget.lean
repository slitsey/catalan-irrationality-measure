module

public import CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy.Products

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.TheoremA
open scoped BigOperators

/-- An explicit scale-only O(n log n) error is subquadratic. -/
theorem quadratic_error_eventually (C : ℝ) (hC : 0≤C) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,C*n*(1+Real.log (n+1:ℝ))≤ε*(n:ℝ)^2 := by
  filter_upwards [eventually_remainder_le C (C*(1+Real.log 2)) 0 hε,eventually_ge_atTop 1] with n hn hn1
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn1
  have hl := Real.log_le_log (by positivity : (0:ℝ)<n+1) (show (n:ℝ)+1≤2*n by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hl
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hl 1) (mul_nonneg hC (by positivity : (0:ℝ)≤n))
  nlinarith

/-- Source amplitudes and powers of n for O(n) particles fit the same budget. -/
theorem source_error_eventually (A H B : ℝ) (p : ℕ) (hA : 1≤A) (hH : 0≤H) (hB : 0≤B)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ k : ℕ,(k:ℝ)≤H*n →
      (A*(n:ℝ)^p)^k*Real.exp (B*n*(1+Real.log (n+1:ℝ)))≤Real.exp (ε*(n:ℝ)^2) := by
  have hlogA : 0≤Real.log A := Real.log_nonneg hA
  let C : ℝ := H*(Real.log A+p)+B
  have hC : 0≤C := by dsimp [C];positivity
  filter_upwards [quadratic_error_eventually C hC hε,eventually_gt_atTop 0] with n hn hn0 k hk
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn0
  have hnPos : (0:ℝ)<n := by exact_mod_cast hn0
  have hlogn : 0≤Real.log (n:ℝ) := Real.log_nonneg hnR
  have hlog1 : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by linarith)
  have hln : Real.log (n:ℝ)≤Real.log (n+1:ℝ) := Real.log_le_log hnPos (by linarith)
  have hL : Real.log A+p*Real.log (n:ℝ)≤(Real.log A+p)*(1+Real.log (n+1:ℝ)) := by
    nlinarith [mul_nonneg hlogA hlog1]
  have hm := mul_le_mul hk hL (by positivity : 0≤Real.log A+p*Real.log (n:ℝ)) (mul_nonneg hH hnPos.le)
  have hbase : 0<A*(n:ℝ)^p := by have := lt_of_lt_of_le zero_lt_one hA;positivity
  rw [← Real.exp_log hbase,← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (by linarith) (by positivity),Real.log_pow]
  dsimp [C] at hn
  nlinarith

/-- The exact opened count bounds all moving and probe particles uniformly. -/
theorem configuration_size_bound (D : ClassDRationalDesign) :
    ∃ H : ℝ,0≤H ∧ ∀ n : ℕ,0<n → ∀ i : D.familyOf.ι,D.toClassDDesign.nativeScale i=n →
      ∀ S : Finset ℕ,S⊆D.toClassDDesign.common i → ∀ k : ℕ,∀ s : Fin k → ℕ,
      Function.Injective s → Finset.univ.image s=D.toClassDDesign.rows i\S →
      (k:ℝ)+S.card≤H*n := by
  let H : ℝ := (D.blocks.totalMass:ℝ)+D.blocks.rowConst
  have hH : 0≤H := by dsimp [H];have := D.blocks.totalMass_nonneg';positivity
  refine ⟨H,hH,?_⟩
  intro n hn i hs S hS k s hinj himage
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hsub : S⊆D.toClassDDesign.rows i := fun j hj => Finset.mem_union_left _ (hS hj)
  have hcard : (D.toClassDDesign.rows i\S).card=k := by
    rw [← himage,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  have he : k+S.card=(D.toClassDDesign.rows i).card := by
    rw [← hcard]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hg : D.geometry i.1=D.blocks.geometry n := (D.geometry_eq _).trans (congrArg D.blocks.geometry hs)
  have hrows : (D.toClassDDesign.rows i).card≤(D.blocks.geometry n).rows.card := by
    rw [D.toClassDDesign.rows_eq_sdiff,hg]
    exact Finset.card_le_card Finset.sdiff_subset
  have hrowsR : ((D.toClassDDesign.rows i).card:ℝ)≤(D.blocks.geometry n).rows.card := by exact_mod_cast hrows
  have hbound := (abs_le.mp (D.blocks.card_rows_bound n)).2
  have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) D.blocks.rowConst) hnR
  have heR : (k:ℝ)+(S.card:ℝ)=((D.toClassDDesign.rows i).card:ℝ) := by exact_mod_cast he
  dsimp [H]
  linarith

#print axioms source_error_eventually
#print axioms configuration_size_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
