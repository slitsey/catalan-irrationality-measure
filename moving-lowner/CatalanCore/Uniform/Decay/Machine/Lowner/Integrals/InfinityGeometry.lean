module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FinitePolynomials

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set Polynomial

structure InfinityFactors where
  ξ : ℝ
  η : ℝ
  A : ℝ
  roots : List ℝ
  poles : List ℝ

namespace InfinityFactors
structure Valid (g : InfinityFactors) : Prop where
  eta_pos : 0<g.η
  A_pos : 0<g.A

noncomputable def compactDen (m : ℕ) (t : ℝ) : ℝ := 1-betaTime m t
noncomputable def compactNum (g : InfinityFactors) (m : ℕ) (t : ℝ) : ℂ :=
  upperTip g.ξ g.η*(compactDen m t : ℂ)+(betaTime m t : ℂ)
noncomputable def factor (g : InfinityFactors) (m : ℕ) (r : ℂ) (t : ℝ) : ℂ :=
  g.compactNum m t-r*(compactDen m t : ℂ)
noncomputable def product (g : InfinityFactors) (m : ℕ) (rs : List ℝ) (t : ℝ) : ℂ :=
  (rs.map fun r : ℝ=>g.factor m (r : ℂ) t).prod
noncomputable def rootProduct (g : InfinityFactors) (m : ℕ) (rs : List ℝ) (t : ℝ) : ℂ :=
  (rs.map fun r : ℝ=>Complex.sqrt (g.factor m (r : ℂ) t)).prod
noncomputable def radicand (g : InfinityFactors) (m : ℕ) (t : ℝ) : ℂ :=
  (g.A : ℂ)*(betaTipFactor m t : ℂ)*g.factor m (lowerTip g.ξ g.η) t*g.product m g.roots t
noncomputable def denominator (g : InfinityFactors) (m : ℕ) (t : ℝ) : ℂ := 2*g.product m g.poles t
noncomputable def radical (g : InfinityFactors) (m : ℕ) (t : ℝ) : ℂ :=
  Complex.sqrt (g.A : ℂ)*Complex.sqrt (betaTipFactor m t : ℂ)*
  Complex.sqrt (g.factor m (lowerTip g.ξ g.η) t)*g.rootProduct m g.roots t

 theorem compactDen_continuous (m : ℕ) : Continuous (compactDen m) := continuous_const.fun_sub (betaTime_continuous m)
 theorem compactNum_continuous (g : InfinityFactors) (m : ℕ) : Continuous (g.compactNum m) :=
  (continuous_const.fun_mul (Complex.continuous_ofReal.comp (compactDen_continuous m))).fun_add
    (Complex.continuous_ofReal.comp (betaTime_continuous m))
 theorem factor_continuous (g : InfinityFactors) (m : ℕ) (r : ℂ) : Continuous (g.factor m r) :=
  (g.compactNum_continuous m).fun_sub (continuous_const.fun_mul (Complex.continuous_ofReal.comp (compactDen_continuous m)))

 theorem compactDen_nonneg (m : ℕ) (hm : 0<m) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : 0≤compactDen m t := by
  unfold compactDen
  linarith [(betaTime_mem_Icc m hm ht).2]
 theorem compactDen_pos (m : ℕ) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) (he : t≠1) : 0<compactDen m t := by
  have hu : 0<1-t := by have hh := (lt_or_eq_of_le ht.2).resolve_right he; linarith
  have hf : 0<1+(m : ℝ)*t := by have hh := mul_nonneg (Nat.cast_nonneg m) ht.1; linarith
  simpa only [compactDen,betaTime,sub_sub_cancel] using mul_pos (pow_pos hu m) hf

 theorem factor_one (g : InfinityFactors) (m : ℕ) (hm : 0<m) (r : ℂ) : g.factor m r 1=1 := by
  simp [factor,compactNum,compactDen,betaTime_one m hm]
 theorem factor_im (g : InfinityFactors) (m : ℕ) (r : ℂ) (t : ℝ) :
    (g.factor m r t).im=(g.η-r.im)*compactDen m t := by
  simp [factor,compactNum,upperTip,Complex.mul_im]
  <;> ring

 theorem Valid.factor_im_nonneg {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {r : ℂ} (hr : r.im≤0) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : 0≤(g.factor m r t).im := by
  rw [factor_im]
  exact mul_nonneg (by linarith [h.eta_pos]) (compactDen_nonneg m hm ht)
 theorem Valid.factor_ne_zero {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {r : ℂ} (hr : r.im≤0) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : g.factor m r t≠0 := by
  by_cases he : t=1
  · subst t
    rw [factor_one g m hm r]
    exact one_ne_zero
  · have hi : 0<(g.factor m r t).im := by
      rw [factor_im]
      exact mul_pos (by linarith [h.eta_pos]) (compactDen_pos m ht he)
    intro hz
    rw [hz,Complex.zero_im] at hi
    exact lt_irrefl _ hi

 theorem rootProduct_square (g : InfinityFactors) (m : ℕ) (rs : List ℝ) (t : ℝ) :
    (g.rootProduct m rs t)^2=g.product m rs t := by
  induction rs with
  | nil => simp [rootProduct,product]
  | cons r rs ih => simpa [rootProduct,product,mul_pow,complexSqrt_square] using congrArg (fun z : ℂ=>g.factor m (r : ℂ) t*z) ih

 theorem radical_square (g : InfinityFactors) (m : ℕ) (t : ℝ) :
    g.radical m t^2=g.radicand m t := by
  simp only [radical,mul_pow,complexSqrt_square,rootProduct_square,radicand]

 theorem Valid.product_ne_zero {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    (rs : List ℝ) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : g.product m rs t≠0 := by
  unfold product
  apply List.prod_ne_zero
  intro hv
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hv
  exact h.factor_ne_zero m hm (by simp) ht he

 theorem Valid.radicand_ne {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : g.radicand m t≠0 := by
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt h.A_pos))
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (betaTipFactor_pos m hm ht)))) _)
    (h.product_ne_zero m hm g.roots ht)
  exact h.factor_ne_zero m hm (by simp [lowerTip]; linarith [h.eta_pos]) ht

 theorem Valid.denominator_ne {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : g.denominator m t≠0 :=
  mul_ne_zero (by norm_num) (h.product_ne_zero m hm g.poles ht)

 theorem Valid.radical_ne {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : g.radical m t≠0 := by
  intro he
  have hs := g.radical_square m t
  rw [he,zero_pow (by decide : (2 : ℕ)≠0)] at hs
  exact h.radicand_ne m hm ht hs.symm

 theorem Valid.rootProduct_continuousOn {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    (rs : List ℝ) : ContinuousOn (g.rootProduct m rs) (Icc (0 : ℝ) 1) := by
  induction rs with
  | nil => change ContinuousOn (fun _ : ℝ=>(1 : ℂ)) (Icc 0 1); exact continuousOn_const
  | cons r rs ih =>
    change ContinuousOn (fun t=>Complex.sqrt (g.factor m (r : ℂ) t)*g.rootProduct m rs t) (Icc 0 1)
    exact (sqrt_comp_continuousOn (g.factor_continuous m (r : ℂ)).continuousOn
      (fun t ht=>h.factor_im_nonneg m hm (by simp) ht)).fun_mul ih

 theorem Valid.radical_continuousOn {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m) :
    ContinuousOn (g.radical m) (Icc (0 : ℝ) 1) := by
  have hb := sqrt_comp_continuousOn (Complex.continuous_ofReal.comp (betaTipFactor_continuous m)).continuousOn
    (show ∀t∈Icc (0 : ℝ) 1,0≤(betaTipFactor m t : ℂ).im from by intro t ht; simp)
  have hu := sqrt_comp_continuousOn (g.factor_continuous m (lowerTip g.ξ g.η)).continuousOn
    (fun t ht=>h.factor_im_nonneg m hm (by simp [lowerTip]; linarith [h.eta_pos]) ht)
  exact ((continuousOn_const.fun_mul hb).fun_mul hu).fun_mul (h.rootProduct_continuousOn m hm g.roots)

end InfinityFactors
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
