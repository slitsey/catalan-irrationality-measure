module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Complex Set

 theorem nearest_one_of_re_pos {z : ℂ} (hz : 0<z.re) : dist z 1<dist (-z) 1 := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.neg_re,
    Complex.neg_im,Complex.one_re,Complex.one_im,sub_zero]
  nlinarith

 theorem descriptor_hasDerivAt (L : Layout) (M : ℚ×ℚ) (K : ℚ)
    (x : Fin L.parameterCount→ℝ) (t : ℝ) (y : ℂ) :
    HasDerivAt (polyVal (descriptor L M K).P x t) (2*normalizer M^2*y) y := by
  have he : polyVal (descriptor L M K).P x t=fun u=>normalizer M^2*u^2-blockValue L .radicand x t := by
    funext u
    exact descriptor_poly L M K x t u
  rw [he]
  have hd := (((hasDerivAt_id y).pow 2).const_mul (normalizer M^2)).sub_const (blockValue L .radicand x t)
  convert hd using 1
  · funext u; simp only [Pi.pow_apply,id_eq]
  · norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq]
    ring

 theorem descriptor_reference (L : Layout) (M : ℚ×ℚ) (K : ℚ) :
    (⟨((descriptor L M K).y₀.1 : ℝ),((descriptor L M K).y₀.2 : ℝ)⟩ : ℂ)=1 := by
  apply Complex.ext <;> norm_num [descriptor]

/-- Quadratic branch assembly with a fixed normalizer: the midpoint need only
have positive real part; exact midpoint equality is unnecessary. -/
theorem isBranch_of_conditions (L : Layout) (M : ℚ×ℚ) (K : ℚ)
    (x : Fin L.parameterCount→ℝ) (y : ℝ→ℂ)
    (hM : normalizer M≠0) (hK : K≠0)
    (hc : ContinuousOn y (Ioo 0 1))
    (hy : ∀t∈Ioo (0 : ℝ) 1,normalizer M^2*(y t)^2=blockValue L .radicand x t)
    (hy0 : ∀t∈Ioo (0 : ℝ) 1,y t≠0)
    (hd : ∀t∈Ioo (0 : ℝ) 1,blockValue L .denominator x t≠0)
    (hsheet : 0<(y (1/2)).re) : (descriptor L M K).IsBranch x y := by
  refine ⟨hc,?_,?_⟩
  · intro t ht
    refine ⟨?_,?_,?_⟩
    · rw [descriptor_poly,hy t ht,sub_self]
    · rw [(descriptor_hasDerivAt L M K x t (y t)).deriv]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hM)) (hy0 t ht)
    · rw [descriptor_den]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast hK) (hd t ht)) hM) (hy0 t ht)
  · intro u hu hne
    rw [descriptor_reference]
    have hhalf : (1/2 : ℝ)∈Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    rw [descriptor_poly] at hu
    have hsq : u^2=(y (1/2))^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hM)
      linear_combination hu-hy (1/2) hhalf
    have hp : (u-y (1/2))*(u+y (1/2))=0 := by linear_combination hsq
    rcases mul_eq_zero.mp hp with he|he
    · exact (hne (sub_eq_zero.mp he)).elim
    · have heq : u= -(y (1/2)) := by linear_combination he
      rw [heq]
      exact nearest_one_of_re_pos hsheet

/-- Polynomial coefficient conditions at a regularized geometric candidate.
This analytic helper is discharged from the factored path formulas, not assumed in Numbers. -/
structure Regular (L : Layout) (M : ℚ×ℚ) (x : Fin L.parameterCount→ℝ) (y : ℝ→ℂ) : Prop where
  normalizer_ne : normalizer M≠0
  continuous : ContinuousOn y (Icc 0 1)
  square : ∀t∈Icc (0 : ℝ) 1,normalizer M^2*(y t)^2=blockValue L .radicand x t
  nonzero : ∀t∈Icc (0 : ℝ) 1,y t≠0
  denominator_ne : ∀t∈Icc (0 : ℝ) 1,blockValue L .denominator x t≠0
  sheet : 0<(y (1/2)).re

 theorem Regular.isBranch {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) (K : ℚ) (hK : K≠0) : (descriptor L M K).IsBranch x y :=
  isBranch_of_conditions L M K x y h.normalizer_ne hK
    (h.continuous.mono Ioo_subset_Icc_self)
    (fun t ht=>h.square t (Ioo_subset_Icc_self ht))
    (fun t ht=>h.nonzero t (Ioo_subset_Icc_self ht))
    (fun t ht=>h.denominator_ne t (Ioo_subset_Icc_self ht)) h.sheet

#print axioms isBranch_of_conditions
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
