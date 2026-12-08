module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Log

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

 theorem ell_reflect (ξ η x t : ℝ) (hη : 0 < η) (htx : t ≠ x) :
    ell ξ η (2*ξ-x) (2*ξ-t) = ell ξ η x t-2*Real.log (w ξ η x) := by
  have ha := ne_of_gt (w_positive ξ η t hη)
  have hb := ne_of_gt (w_positive ξ η x hη)
  have hd := ne_of_gt (logDen_positive ξ η x t hη)
  have hprod : 1+w ξ η t*w ξ η x ≠ 0 := by
    have ht := w_positive ξ η t hη
    have hx := w_positive ξ η x hη
    positivity
  have hprodRev : 1+w ξ η x*w ξ η t ≠ 0 := by simpa only [mul_comm] using hprod
  have hn : w ξ η t-w ξ η x ≠ 0 :=
    sub_ne_zero.mpr (fun h => htx (w_injective ξ η hη h))
  have he : (w ξ η (2*ξ-t)-w ξ η (2*ξ-x))/
        (w ξ η (2*ξ-t)+1/w ξ η (2*ξ-x)) =
      -((w ξ η t-w ξ η x)/(w ξ η t+1/w ξ η x))/(w ξ η x)^2 := by
    rw [w_reflect ξ η t hη,w_reflect ξ η x hη]
    field_simp [ha,hb,hd,hprod,hprodRev]
    all_goals ring_nf
    all_goals field_simp [hprod,hprodRev]
    all_goals ring
  unfold ell
  rw [he]
  simp only [Real.log_abs]
  rw [Real.log_div (neg_ne_zero.mpr (div_ne_zero hn hd)) (pow_ne_zero 2 hb)]
  simp only [Real.log_neg_eq_log,Real.log_pow,Nat.cast_ofNat]

 theorem term_reflect (ξ η x t : ℝ) (hη : 0 < η) :
    term ξ η (2*ξ-x) (2*ξ-t) = -term ξ η x t+2*(t-x)*Real.log (w ξ η x) := by
  by_cases ht : t=x
  · subst t
    simp [term]
  · unfold term
    rw [ell_reflect ξ η x t hη ht]
    ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


