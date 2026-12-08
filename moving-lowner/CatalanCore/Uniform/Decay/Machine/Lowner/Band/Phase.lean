module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex

/-- A negative real square forces a nonzero purely imaginary radical. -/
theorem imaginary_radical {y : ℂ} {d : ℝ} (hy : y^2 = (d : ℂ)) (hd : d < 0) :
    y.re = 0 ∧ y.im ≠ 0 := by
  have hr := congrArg Complex.re hy
  have hi := congrArg Complex.im hy
  simp only [pow_two, mul_re, mul_im, ofReal_re, ofReal_im] at hr hi
  have hn : y.im ≠ 0 := by intro hz; rw [hz] at hr; nlinarith [sq_nonneg y.re]
  refine ⟨?_, hn⟩
  rcases mul_eq_zero.mp (show y.re*y.im = 0 by linarith) with h | h
  · exact h
  · exact (hn h).elim

/-- A positive real square forces a nonzero real radical. -/
theorem real_radical {y : ℂ} {d : ℝ} (hy : y^2 = (d : ℂ)) (hd : 0 < d) :
    y.im = 0 ∧ y.re ≠ 0 := by
  have hr := congrArg Complex.re hy
  have hi := congrArg Complex.im hy
  simp only [pow_two, mul_re, mul_im, ofReal_re, ofReal_im] at hr hi
  have hn : y.re ≠ 0 := by intro hz; rw [hz] at hr; nlinarith [sq_nonneg y.im]
  refine ⟨?_, hn⟩
  rcases mul_eq_zero.mp (show y.re*y.im = 0 by linarith) with h | h
  · exact (hn h).elim
  · exact h

/-- On an open band the exponential lies on the unit circle away from its real points. -/
theorem band_phase {θ y : ℂ} {n p : ℝ} (hp : p ≠ 0)
    (hy : y^2 = ((n^2-p^2 : ℝ) : ℂ)) (hd : n^2-p^2 < 0)
    (hexp : Complex.exp θ = ((n : ℂ)+y)/(p : ℂ)) :
    θ.re = 0 ∧ Real.sin θ.im ≠ 0 := by
  obtain ⟨hyr, hyi⟩ := imaginary_radical hy hd
  have hr := congrArg Complex.re hy
  simp only [pow_two, mul_re, ofReal_re] at hr
  have hs : n^2+y.im^2 = p^2 := by nlinarith
  have hsq : Complex.normSq (((n : ℂ)+y)/(p : ℂ)) = 1 := by
    rw [Complex.normSq_div]
    simp only [Complex.normSq_apply, add_re, ofReal_re, add_im, ofReal_im, hyr, add_zero, zero_add]
    rw [show n*n+y.im*y.im = p*p+0*0 by nlinarith]
    exact div_self (by nlinarith [sq_pos_of_ne_zero hp])
  have hn : ‖Complex.exp θ‖ = 1 := by
    have hnorm : ‖Complex.exp θ‖^2 = 1 := by rw [Complex.sq_norm, hexp, hsq]
    nlinarith [norm_nonneg (Complex.exp θ)]
  have hθ : θ.re = 0 := by
    rw [Complex.norm_exp] at hn
    exact Real.exp_injective (hn.trans (Real.exp_zero).symm)
  refine ⟨hθ, ?_⟩
  have hi := congrArg Complex.im hexp
  simp only [Complex.exp_im, Complex.div_im, add_im, ofReal_im, zero_add,
    add_re, ofReal_re, hyr, add_zero, Complex.normSq_apply, mul_zero, zero_div, sub_zero] at hi
  intro hz
  rw [hz, mul_zero] at hi
  have : y.im*p = 0 := (div_eq_zero_iff.mp hi.symm).resolve_right (by nlinarith [sq_pos_of_ne_zero hp])
  exact hyi ((mul_eq_zero.mp this).resolve_right hp)

/-- On a real gap the phase is an integral multiple of pi. -/
theorem gap_phase {θ y : ℂ} {n p : ℝ} (hp : p ≠ 0)
    (hy : y^2 = ((n^2-p^2 : ℝ) : ℂ)) (hd : 0 < n^2-p^2)
    (hexp : Complex.exp θ = ((n : ℂ)+y)/(p : ℂ)) :
    ∃ k : ℤ, θ.im = (k : ℝ)*Real.pi := by
  obtain ⟨hyi, hyr⟩ := real_radical hy hd
  have hi := congrArg Complex.im hexp
  simp only [Complex.exp_im, Complex.div_im, add_im, ofReal_im, hyi,
    zero_add, zero_mul, mul_zero, sub_zero, zero_div] at hi
  have hs : Real.sin θ.im = 0 := (mul_eq_zero.mp hi).resolve_left (Real.exp_ne_zero _)
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k,hk.symm⟩

theorem gap_realPart_ne_zero {θ y : ℂ} {n p : ℝ} (hp : p ≠ 0)
    (hy : y^2 = ((n^2-p^2 : ℝ) : ℂ)) (hd : 0 < n^2-p^2)
    (hexp : Complex.exp θ = ((n : ℂ)+y)/(p : ℂ)) : θ.re ≠ 0 := by
  obtain ⟨hyi,hyr⟩ := real_radical hy hd
  have hr := congrArg Complex.re hy
  simp only [pow_two, mul_re, ofReal_re, hyi, zero_mul, sub_zero] at hr
  intro hz
  have hn : ‖((n : ℂ)+y)/(p : ℂ)‖ = 1 := by
    rw [← hexp,Complex.norm_exp,hz,Real.exp_zero]
  have hsq : Complex.normSq (((n : ℂ)+y)/(p : ℂ)) = 1 := by
    rw [← Complex.sq_norm,hn,one_pow]
  rw [Complex.normSq_div] at hsq
  simp only [Complex.normSq_apply, add_re, ofReal_re, add_im, ofReal_im, hyi,
    add_zero, zero_mul, zero_add, add_zero] at hsq
  have hp2 : p*p ≠ 0 := mul_ne_zero hp hp
  have he := (div_eq_one_iff_eq hp2).mp hsq
  have hh : y.re*(n+y.re) = 0 := by nlinarith
  have he0 := (mul_eq_zero.mp hh).resolve_left hyr
  rw [he0,zero_mul] at he
  exact hp2 he.symm

/-- On the interval where Pi is imaginary the phase is a half-integral multiple of pi. -/
theorem imaginary_gap_phase {θ y : ℂ} {n q : ℝ} (hq : q ≠ 0)
    (hy : y^2 = ((n^2+q^2 : ℝ) : ℂ))
    (hexp : Complex.exp θ = ((n : ℂ)+y)/((q : ℂ)*I)) :
    ∃ k : ℤ, θ.im = ((k : ℝ)+1/2)*Real.pi := by
  have hd : 0 < n^2+q^2 := by nlinarith [sq_pos_of_ne_zero hq,sq_nonneg n]
  obtain ⟨hyi,hyr⟩ := real_radical hy hd
  have hr := congrArg Complex.re hexp
  simp only [Complex.exp_re, Complex.div_re, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, mul_one, zero_add,
    add_im, hyi, add_re, add_zero, zero_div] at hr
  have hc : Real.cos θ.im = 0 := (mul_eq_zero.mp hr).resolve_left (Real.exp_ne_zero _)
  have hs : Real.sin (θ.im-Real.pi/2) = 0 := by
    rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,hc]
    ring
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨k,by linarith⟩

theorem real_denominator_band {θ y π : ℂ} {n e : ℝ}
    (hπ : π^2 = (e : ℂ)) (he : 0 < e)
    (hy : y^2 = ((n^2-e : ℝ) : ℂ)) (hd : n^2-e < 0)
    (hexp : Complex.exp θ = ((n : ℂ)+y)/π) :
    θ.re = 0 ∧ Real.sin θ.im ≠ 0 := by
  obtain ⟨hπi,hπr⟩ := real_radical hπ he
  have hπeq : π = (π.re : ℂ) := by apply Complex.ext <;> simp [hπi]
  have hsq : π.re^2 = e := by
    have hh := congrArg Complex.re hπ
    simpa [pow_two,hπi] using hh
  rw [hπeq] at hexp
  apply band_phase hπr _ _ hexp
  · simpa only [hsq] using hy
  · simpa only [hsq] using hd

theorem real_denominator_gap {θ y π : ℂ} {n e : ℝ}
    (hπ : π^2 = (e : ℂ)) (he : 0 < e)
    (hy : y^2 = ((n^2-e : ℝ) : ℂ)) (hd : 0 < n^2-e)
    (hexp : Complex.exp θ = ((n : ℂ)+y)/π) :
    (∃ k : ℤ, θ.im = (k : ℝ)*Real.pi) ∧ θ.re ≠ 0 := by
  obtain ⟨hπi,hπr⟩ := real_radical hπ he
  have hπeq : π = (π.re : ℂ) := by apply Complex.ext <;> simp [hπi]
  have hsq : π.re^2 = e := by
    have hh := congrArg Complex.re hπ
    simpa [pow_two,hπi] using hh
  rw [hπeq] at hexp
  have hy' : y^2 = ((n^2-π.re^2 : ℝ) : ℂ) := by simpa only [hsq] using hy
  have hd' : 0 < n^2-π.re^2 := by simpa only [hsq] using hd
  exact ⟨gap_phase hπr hy' hd' hexp,gap_realPart_ne_zero hπr hy' hd' hexp⟩

theorem exp_realPart_zero_iff (θ : ℂ) : θ.re = 0 ↔ Complex.normSq (Complex.exp θ) = 1 := by
  constructor
  · intro hz
    rw [← Complex.sq_norm,Complex.norm_exp,hz,Real.exp_zero,one_pow]
  · intro hs
    have hn : ‖Complex.exp θ‖ = 1 := by
      have hh : ‖Complex.exp θ‖^2 = 1 := by rw [Complex.sq_norm,hs]
      nlinarith [norm_nonneg (Complex.exp θ)]
    rw [Complex.norm_exp] at hn
    exact Real.exp_injective (hn.trans Real.exp_zero.symm)

theorem imaginary_gap_zero_iff {θ y : ℂ} {n q : ℝ} (hq : q ≠ 0)
    (hy : y^2 = ((n^2+q^2 : ℝ) : ℂ))
    (hexp : Complex.exp θ = ((n : ℂ)+y)/((q : ℂ)*I)) : θ.re = 0 ↔ n = 0 := by
  have hd : 0 < n^2+q^2 := by nlinarith [sq_pos_of_ne_zero hq,sq_nonneg n]
  obtain ⟨hyi,hyr⟩ := real_radical hy hd
  have hr := congrArg Complex.re hy
  simp only [pow_two,mul_re,ofReal_re,hyi,zero_mul,sub_zero] at hr
  have hf : Complex.normSq (Complex.exp θ) = (n+y.re)^2/q^2 := by
    rw [hexp,Complex.normSq_div]
    simp [Complex.normSq_apply,hyi,pow_two]
  rw [exp_realPart_zero_iff,hf]
  have hq2 : q^2 ≠ 0 := pow_ne_zero 2 hq
  constructor
  · intro hh
    have he := (div_eq_one_iff_eq hq2).mp hh
    have hn : n*(n+y.re) = 0 := by nlinarith
    rcases mul_eq_zero.mp hn with hn | hn
    · exact hn
    · rw [hn,zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
      exact (hq2 he.symm).elim
  · intro hn
    rw [hn] at hr ⊢
    have he : y.re^2 = q^2 := by nlinarith
    simpa only [zero_add,he] using div_self hq2

theorem imaginary_denominator_gap {θ y π : ℂ} {n e : ℝ}
    (hπ : π^2 = (e : ℂ)) (he : e < 0)
    (hy : y^2 = ((n^2-e : ℝ) : ℂ))
    (hexp : Complex.exp θ = ((n : ℂ)+y)/π) :
    (∃ k : ℤ, θ.im = ((k : ℝ)+1/2)*Real.pi) ∧ (θ.re = 0 ↔ n = 0) := by
  obtain ⟨hπr,hπi⟩ := imaginary_radical hπ he
  have hπeq : π = (π.im : ℂ)*I := by apply Complex.ext <;> simp [hπr]
  have hsq : π.im^2 = -e := by
    have hh := congrArg Complex.re hπ
    simp only [pow_two,mul_re,ofReal_re,hπr,zero_mul,zero_sub] at hh
    nlinarith
  rw [hπeq] at hexp
  have hy' : y^2 = ((n^2+π.im^2 : ℝ) : ℂ) := by rw [hsq,← sub_eq_add_neg]; exact hy
  exact ⟨imaginary_gap_phase hπi hy' hexp,imaginary_gap_zero_iff hπi hy' hexp⟩

theorem real_denominator_zero_iff {θ y π : ℂ} {n e : ℝ}
    (hπ : π^2 = (e : ℂ)) (he : 0 < e)
    (hy : y^2 = ((n^2-e : ℝ) : ℂ))
    (hexp : Complex.exp θ = ((n : ℂ)+y)/π) : θ.re = 0 ↔ n^2-e ≤ 0 := by
  constructor
  · intro hz
    by_contra hn
    exact (real_denominator_gap hπ he hy (lt_of_not_ge hn) hexp).2 hz
  · intro hd
    by_cases hlt : n^2-e < 0
    · exact (real_denominator_band hπ he hy hlt hexp).1
    have hzero : n^2-e = 0 := le_antisymm hd (le_of_not_gt hlt)
    have hy0 : y = 0 := by
      have hh : y^2 = 0 := by simpa only [hzero,Complex.ofReal_zero] using hy
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hh
    obtain ⟨hπi,hπr⟩ := real_radical hπ he
    have hπeq : π = (π.re : ℂ) := by apply Complex.ext <;> simp [hπi]
    have hs : π.re^2 = e := by
      have hh := congrArg Complex.re hπ
      simpa [pow_two,hπi] using hh
    apply (exp_realPart_zero_iff θ).mpr
    rw [hexp,hy0,add_zero,hπeq,Complex.normSq_div]
    simp only [Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    have hn : n*n = π.re*π.re := by nlinarith
    rw [hn]
    exact div_self (mul_ne_zero hπr hπr)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
