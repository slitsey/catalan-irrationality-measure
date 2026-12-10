module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Differential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Box

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2

 theorem numerator_charge_negative (v : Numbers.Values) (hb : Numbers.Box v)
    {x : ℝ} (hx : x = -(Numbers.g : ℝ) ∨ x = 0 ∨ x = 1 ∨ x = (Numbers.e : ℝ)) :
    Numbers.n v.v x < 0 := by
  rcases hx with rfl | rfl | rfl | rfl
  · have hv := (box_coarse v hb).2.2.2.2
    norm_num [Numbers.n, Numbers.k, Numbers.b, Numbers.d, Numbers.a, Numbers.c, Numbers.g] at ⊢
    linarith
  · have hv := (box_coarse v hb).2.2.2.2
    simpa [Numbers.n] using lt_of_le_of_lt hv (by norm_num : -(404 / 1000 : ℝ) < 0)
  · exact Numbers.negative_right hb.2.1.2 le_rfl
  · exact Numbers.negative_right hb.2.1.2 (by norm_num [Numbers.e, Numbers.c])

 theorem radical_charge_square (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    {x : ℝ} (hx : x = -(Numbers.g : ℝ) ∨ x = 0 ∨ x = 1 ∨ x = (Numbers.e : ℝ)) :
    Numbers.n v.v x ^ 2 = v.A * (x-v.s)^2 * Primitive.R v.xi v.eta x ^ 2 := by
  have h := characteristic_eval v hn x
  have he : Numbers.E x = 0 := by
    rcases hx with rfl | rfl | rfl | rfl <;> simp [Numbers.E, Numbers.p, Numbers.q]
  rw [he, sub_zero, ← Primitive.R_square] at h
  exact h

 theorem radical_charge (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {x : ℝ}
    (hx : x = -(Numbers.g : ℝ) ∨ x = 0 ∨ x = 1 ∨ x = (Numbers.e : ℝ)) :
    Real.sqrt v.A * |x-v.s| * Primitive.R v.xi v.eta x = -Numbers.n v.v x := by
  have hs := radical_charge_square v hn hx
  have hA := Real.sq_sqrt hn.A_pos.le
  have hR := Primitive.R_positive v.xi v.eta x hn.eta_pos
  have hN := numerator_charge_negative v hb hx
  have hp : 0 ≤ Real.sqrt v.A * |x-v.s| * Primitive.R v.xi v.eta x := by positivity
  have hsq : (Real.sqrt v.A * |x-v.s| * Primitive.R v.xi v.eta x)^2 = Numbers.n v.v x ^ 2 := by
    rw [mul_pow, mul_pow, hA, sq_abs]
    exact hs.symm
  nlinarith

#print axioms radical_charge
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
