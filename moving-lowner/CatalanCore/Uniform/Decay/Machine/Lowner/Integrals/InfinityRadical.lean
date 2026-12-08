module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityLift
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteRadical

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
open Complex Set Polynomial

 theorem factor_path (g : InfinityFactors) (m : ℕ) (r : ℂ) {t : ℝ} (hD : compactDen m t≠0) :
    g.factor m r t=(compactDen m t : ℂ)*(g.path m t-r) := by
  unfold factor path
  field_simp [Complex.ofReal_ne_zero.mpr hD]
  <;> ring

 theorem product_path (g : InfinityFactors) (m : ℕ) (rs : List ℝ) {t : ℝ} (hD : compactDen m t≠0) :
    g.product m rs t=(compactDen m t : ℂ)^rs.length*FiniteFactors.linearProduct rs (g.path m t) := by
  induction rs with
  | nil => simp [product,FiniteFactors.linearProduct]
  | cons r rs ih =>
    simp only [product,List.map_cons,List.prod_cons,FiniteFactors.linearProduct,List.length_cons] at ih ⊢
    rw [factor_path g m (r : ℂ) hD,ih,pow_succ]
    ring

 theorem factor_sqrt_path (g : InfinityFactors) (m : ℕ) (r : ℂ) {t : ℝ} (hD : 0<compactDen m t) :
    Complex.sqrt (g.factor m r t)=(Real.sqrt (compactDen m t) : ℂ)*Complex.sqrt (g.path m t-r) := by
  rw [factor_path g m r (ne_of_gt hD),sqrt_real_scale _ hD.le]

 theorem rootProduct_path (g : InfinityFactors) (m : ℕ) (rs : List ℝ) {t : ℝ} (hD : 0<compactDen m t) :
    g.rootProduct m rs t=(Real.sqrt (compactDen m t) : ℂ)^rs.length*realRootProduct rs (g.path m t) := by
  induction rs with
  | nil => simp [rootProduct,realRootProduct]
  | cons r rs ih =>
    simp only [rootProduct,List.map_cons,List.prod_cons,realRootProduct,List.length_cons] at ih ⊢
    rw [factor_sqrt_path g m (r : ℂ) hD,ih,pow_succ]
    ring

 theorem tip_sqrt_path (g : InfinityFactors) (m : ℕ) (hm : 0<m) {t : ℝ} (ht : t∈Ico (0 : ℝ) 1) :
    (Real.sqrt (compactDen m t) : ℂ)*Complex.sqrt (g.path m t-upperTip g.ξ g.η)=
      (t : ℂ)*Complex.sqrt (betaTipFactor m t : ℂ) := by
  have hD := compactDen_pos m ⟨ht.1,ht.2.le⟩ ht.2.ne
  rw [←factor_sqrt_path g m (upperTip g.ξ g.η) hD]
  have he : g.factor m (upperTip g.ξ g.η) t=(betaTime m t : ℂ) := by simp [factor,compactNum]
  rw [he,sqrt_real_nonneg _ (betaTime_mem_Icc m hm ⟨ht.1,ht.2.le⟩).1,
    sqrt_real_nonneg _ (betaTipFactor_pos m hm ⟨ht.1,ht.2.le⟩).le]
  exact_mod_cast betaTime_sqrt m t ⟨ht.1,ht.2.le⟩

/-- Clearing the even number of homogeneous square-root factors recovers the
canonical cover radical, with its marked tip sheet. -/
theorem radical_path (g : InfinityFactors) (m : ℕ) (hm : 0<m) (p : ℕ)
    (hlen : g.roots.length+2=2*p) {t : ℝ} (ht : t∈Ico (0 : ℝ) 1) :
    (compactDen m t : ℂ)^p*(Complex.sqrt (g.A : ℂ)*liftedRadical g.ξ g.η (g.path m t)*
      realRootProduct g.roots (g.path m t))=(t : ℂ)*g.radical m t := by
  have hD := compactDen_pos m ⟨ht.1,ht.2.le⟩ ht.2.ne
  have hs : (Real.sqrt (compactDen m t) : ℂ)^2=(compactDen m t : ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt hD.le]
  have hp : (Real.sqrt (compactDen m t) : ℂ)^(g.roots.length+2)=(compactDen m t : ℂ)^p := by
    rw [hlen,pow_mul,hs]
  rw [←hp,pow_add,pow_two,radical,factor_sqrt_path g m (lowerTip g.ξ g.η) hD,rootProduct_path g m g.roots hD]
  unfold liftedRadical
  have ht' := tip_sqrt_path g m hm ht
  linear_combination (Complex.sqrt (g.A : ℂ)*(Real.sqrt (compactDen m t) : ℂ)*
    Complex.sqrt (g.path m t-lowerTip g.ξ g.η)*(Real.sqrt (compactDen m t) : ℂ)^g.roots.length*
    realRootProduct g.roots (g.path m t))*ht'

 theorem denominator_path (g : InfinityFactors) (m : ℕ) {t : ℝ} (hD : compactDen m t≠0) :
    g.denominator m t=(compactDen m t : ℂ)^g.poles.length*
      (2*FiniteFactors.linearProduct g.poles (g.path m t)) := by
  rw [denominator,product_path g m g.poles hD]
  ring

#print axioms radical_path
#print axioms denominator_path
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
