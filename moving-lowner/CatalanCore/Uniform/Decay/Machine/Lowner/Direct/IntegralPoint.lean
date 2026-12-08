module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Complex Set
/-- A residual smaller than one excludes the imaginary axis. -/
theorem residual_re_ne_zero (w : ℂ) (δ : ℝ) (hδ : δ<1)
    (he : ‖1-w^2‖≤δ) : w.re≠0 := by
  intro hz
  have hh := Complex.re_le_norm (1-w^2)
  have hr : (1-w^2).re=1+w.im^2 := by simp [pow_two,Complex.mul_re,hz]
  rw [hr] at hh
  nlinarith [sq_nonneg w.im]
/-- On the right half plane the other factor of 1-w² has norm at least one. -/
theorem residual_close_one (w : ℂ) (δ : ℝ) (hr : 0≤w.re)
    (he : ‖1-w^2‖≤δ) : ‖w-1‖≤δ := by
  have hs : 1≤‖w+1‖ := by
    have hh := Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at hh
    linarith
  have hp : ‖w-1‖*‖w+1‖=‖1-w^2‖ := by
    rw [←norm_mul,←norm_neg]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left hs (norm_nonneg (w-1))
  rw [hp] at hm
  simpa only [mul_one] using hm.trans he
/-- A sign read at one point fixes the sign throughout a connected piece. -/
theorem residual_positive_on {a b t₀ : ℝ} {w : ℝ→ℂ} {δ : ℝ}
    (hc : ContinuousOn w (Icc a b)) (hδ : δ<1)
    (he : ∀t∈Icc a b,‖1-(w t)^2‖≤δ)
    (ht₀ : t₀∈Icc a b) (hs : 0<(w t₀).re) :
    ∀t∈Icc a b,0<(w t).re := by
  intro t ht
  by_contra hn
  have hn' : (w t).re≤0 := le_of_not_gt hn
  have hf : ContinuousOn (fun t=>(w t).re) (Icc a b) := Complex.continuous_re.comp_continuousOn hc
  obtain ⟨z,hz,hzero⟩ := isPreconnected_Icc.intermediate_value ht ht₀ hf ⟨hn',hs.le⟩
  exact residual_re_ne_zero (w z) δ hδ (he z hz) hzero
/-- Pointwise error for a reciprocal-square-root approximation. -/
theorem quotient_error_one (K D R v : ℂ) (δ : ℝ) (hδ : δ<1)
    (hr : 0≤(v*D*R).re) (he : ‖1-(v*D*R)^2‖≤δ) :
    ‖K/(D*R)-K*v‖≤‖K*v‖*δ/(1-δ) := by
  let w := v*D*R
  have hclose : ‖w-1‖≤δ := residual_close_one w δ hr he
  have hlow : 1-δ≤‖w‖ := by
    have h := norm_sub_le w 1
    have h' : ‖(1:ℂ)‖≤‖w‖+‖w-1‖ := by
      calc ‖(1:ℂ)‖ = ‖w-(w-1)‖ := by congr 1; ring
           _ ≤ ‖w‖+‖w-1‖ := norm_sub_le _ _
    norm_num at h'
    linarith
  have hw : w≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0<1-δ) hlow)
  have hdr : D*R≠0 := by intro hz; apply hw; dsimp [w]; rw [mul_assoc,hz,mul_zero]
  have hid : K/(D*R)-K*v=(K*v)*(1-w)/w := by
    have hD : D≠0 := fun hz=>hdr (by rw [hz,zero_mul])
    have hR : R≠0 := fun hz=>hdr (by rw [hz,mul_zero])
    have hv : v≠0 := fun hz=>hw (by dsimp [w]; rw [hz,zero_mul,zero_mul])
    dsimp [w]
    field_simp [hD,hR,hv]
    <;> ring
  rw [hid,norm_div,norm_mul]
  have hc : ‖1-w‖≤δ := by simpa only [norm_sub_rev] using hclose
  have hδ0 : 0≤δ := (norm_nonneg _).trans he
  exact div_le_div₀ (mul_nonneg (norm_nonneg _) hδ0)
    (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) (by linarith) hlow
#print axioms residual_re_ne_zero
#print axioms residual_close_one
#print axioms residual_positive_on
#print axioms quotient_error_one
end CatalanCore.Uniform.Decay.Machine.Direct
