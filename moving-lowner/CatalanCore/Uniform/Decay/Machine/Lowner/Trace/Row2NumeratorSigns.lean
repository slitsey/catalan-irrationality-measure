module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Residues
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ContinuitySigns
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Set

namespace Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
 theorem numerator_ne_zero_left (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    {t : ℝ} (ht : t < 1) : Numbers.n v.v t ≠ 0 := by
  have he : (1:ℝ) < Numbers.e := by norm_num [Numbers.e,Numbers.c]
  have hg : (0:ℝ) < Numbers.g := by norm_num [Numbers.g]
  have hq : 0 < Numbers.q t := by
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (show t-(Numbers.e:ℝ)<0 by linarith)
  have hE : 0 ≤ Numbers.E t := by exact mul_nonneg (sq_nonneg _) hq.le
  have h := characteristic_eval v hn t
  have hR : 0 < (t-v.xi)^2+v.eta^2 := by nlinarith [sq_nonneg (t-v.xi),sq_pos_of_pos hn.eta_pos]
  by_cases hs : t = v.s
  · subst t
    have hp : 0 < Numbers.p v.s := mul_pos (sq_pos_of_pos hn.s_pos) (add_pos hn.s_pos hg)
    have hEp : 0 < Numbers.E v.s := mul_pos (sq_pos_of_pos hp) hq
    intro hz
    rw [hz] at h
    nlinarith
  · have hpos := mul_pos (mul_pos hn.A_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs))) hR
    intro hz
    rw [hz] at h
    nlinarith

 theorem numerator_negative (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) (t : ℝ) : Numbers.n v.v t < 0 := by
  by_cases ht : t < 1
  · apply negative_on_Iio_of_nonzero (a := 0) (by unfold Numbers.n; fun_prop) (by norm_num)
      (numerator_charge_negative v hb (Or.inr (Or.inl rfl)))
      (fun x hx => numerator_ne_zero_left v hn hx) t ht
  · exact Numbers.negative_right hb.2.1.2 (le_of_not_gt ht)

#print axioms numerator_negative
end Row2
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

