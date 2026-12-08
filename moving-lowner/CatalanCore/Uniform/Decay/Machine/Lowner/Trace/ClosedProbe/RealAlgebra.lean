module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Defs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ContinuitySigns
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Set

 theorem negative_at_probe (p : Parameters) (v : Coordinates) (hv : Shape p v) : p.N v.v v.s<0 := by
  have hP : 0<p.P v.s := mul_pos (sq_pos_of_pos hv.s_pos) (add_pos hv.s_pos (g_positive p))
  have hq : 0<p.q v.s := mul_pos_of_neg_of_neg (sub_neg.mpr hv.s_lt)
    (show v.s-(p.e:ℝ)<0 by linarith [e_gt_one p,hv.s_lt])
  rw [hv.negative_branch]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hP) (Real.sqrt_pos.mpr hq)

 theorem numerator_ne_zero_left (p : Parameters) (v : Coordinates) (hv : Shape p v)
    {t : ℝ} (ht : t<1) : p.N v.v t ≠ 0 := by
  by_cases hs : t=v.s
  · subst t
    exact (negative_at_probe p v hv).ne
  have hq : 0<p.q t := mul_pos_of_neg_of_neg (sub_neg.mpr ht)
    (show t-(p.e:ℝ)<0 by linarith [e_gt_one p])
  have hE : 0≤p.P t^2*p.q t := mul_nonneg (sq_nonneg _) hq.le
  have hR : 0<(t-v.xi)^2+v.eta^2 := by nlinarith [sq_nonneg (t-v.xi),sq_pos_of_pos hv.eta_pos]
  have hpos := mul_pos (mul_pos hv.A_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs))) hR
  have h := hv.factor t
  intro he
  rw [he] at h
  nlinarith

 theorem numerator_negative (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (t : ℝ) : p.N v.v t<0 := by
  by_cases ht : t<1
  · exact negative_on_Iio_of_nonzero (by unfold Parameters.N Parameters.n0; fun_prop)
      hv.s_lt (negative_at_probe p v hv) (fun x hx => numerator_ne_zero_left p v hv hx) t ht
  · exact hRight t (le_of_not_gt ht)

 theorem radical_charge (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {x : ℝ}
    (hx : x=-(p.g:ℝ) ∨ x=0 ∨ x=1 ∨ x=(p.e:ℝ)) :
    Real.sqrt v.A*|x-v.s| *Primitive.R v.xi v.eta x = -p.N v.v x := by
  have h := hv.factor x
  have he : p.P x^2*p.q x=0 := by
    rcases hx with rfl|rfl|rfl|rfl <;> simp [Parameters.P,Parameters.q]
  rw [he,sub_zero,←Primitive.R_square] at h
  have hA := Real.sq_sqrt hv.A_pos.le
  have hN := numerator_negative p v hv hRight x
  have hR := Primitive.R_positive v.xi v.eta x hv.eta_pos
  have hp : 0≤Real.sqrt v.A*|x-v.s| *Primitive.R v.xi v.eta x := by positivity
  have hs : (Real.sqrt v.A*|x-v.s| *Primitive.R v.xi v.eta x)^2=p.N v.v x^2 := by
    rw [mul_pow,mul_pow,hA,sq_abs]
    exact h.symm
  nlinarith

#print axioms numerator_negative
#print axioms radical_charge
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe

