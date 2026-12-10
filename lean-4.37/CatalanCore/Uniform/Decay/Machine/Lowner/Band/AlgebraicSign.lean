module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Phase

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex

/-- The derivative sign of the real potential is an algebraic sign of the two
real numerator terms, including the gap between the nodes. -/
theorem phase_real_pos_of_real_radical {θ p : ℂ} {n y E : ℝ}
    (hE : E ≠ 0) (hp : p^2 = (E : ℂ)) (hy : n^2-y^2 = E)
    (hexp : Complex.exp θ = ((n+y : ℝ) : ℂ)/p) (hs : 0 < n*y) : 0 < θ.re := by
  have hpn : Complex.normSq p = |E| := by
    have hh := congrArg Complex.normSq hp
    rw [map_pow] at hh
    simp only [Complex.normSq_ofReal] at hh
    nlinarith [Complex.normSq_nonneg p,abs_nonneg E,sq_abs E]
  have hnorm : Complex.normSq (Complex.exp θ) = (n+y)^2/|E| := by
    rw [hexp,Complex.normSq_div,Complex.normSq_ofReal,hpn]
    ring
  have hlarge : |E| < (n+y)^2 := by
    rcases lt_or_gt_of_ne hE with hneg | hpos
    · rw [abs_of_neg hneg]
      nlinarith [sq_nonneg n]
    · rw [abs_of_pos hpos]
      nlinarith [sq_nonneg y]
  have hsq : 1 < ‖Complex.exp θ‖^2 := by
    rw [Complex.sq_norm,hnorm]
    exact (one_lt_div (abs_pos.mpr hE)).mpr hlarge
  have hn : 1 < ‖Complex.exp θ‖ := by nlinarith [norm_nonneg (Complex.exp θ)]
  rw [Complex.norm_exp] at hn
  exact Real.one_lt_exp_iff.mp hn

theorem phase_real_neg_of_real_radical {θ p : ℂ} {n y E : ℝ}
    (hE : E ≠ 0) (hp : p^2 = (E : ℂ)) (hy : n^2-y^2 = E)
    (hexp : Complex.exp θ = ((n+y : ℝ) : ℂ)/p) (hs : n*y < 0) : θ.re < 0 := by
  have hpn : p ≠ 0 := by
    intro hz
    have hh : (E : ℂ) = 0 := by rw [← hp,hz]; simp
    exact hE (Complex.ofReal_eq_zero.mp hh)
  have hsum : (n+y : ℝ) ≠ 0 := by
    intro hz
    have hn : n = -y := by linarith
    rw [hn] at hy
    simp only [neg_sq,sub_self] at hy
    exact hE hy.symm
  have hpair : ((n+y : ℝ) : ℂ)*((n-y : ℝ) : ℂ) = p^2 := by
    rw [hp,← Complex.ofReal_mul]
    congr 1
    nlinarith [hy]
  have he : Complex.exp (-θ) = ((n-y : ℝ) : ℂ)/p := by
    rw [Complex.exp_neg,hexp,inv_div]
    apply (div_eq_div_iff (Complex.ofReal_ne_zero.mpr hsum) hpn).mpr
    linear_combination -hpair
  have hh := phase_real_pos_of_real_radical (θ := -θ) (n := n) (y := -y)
    hE hp (by nlinarith [hy]) (by simpa only [sub_eq_add_neg] using he)
    (by nlinarith [hs])
  simpa only [Complex.neg_re,neg_pos] using hh

#print axioms phase_real_pos_of_real_radical
#print axioms phase_real_neg_of_real_radical

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
