module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.RealAlgebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Differential
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple

 theorem charge_numerators (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) :
    p.N v.v (-(p.g:ℝ)) = -Real.sqrt v.A*(v.s+p.g)*Primitive.R v.xi v.eta (-(p.g:ℝ)) ∧
    p.N v.v 0 = -Real.sqrt v.A*v.s*Primitive.R v.xi v.eta 0 ∧
    p.N v.v 1 = -Real.sqrt v.A*(1-v.s)*Primitive.R v.xi v.eta 1 ∧
    p.N v.v (p.e:ℝ) = -Real.sqrt v.A*((p.e:ℝ)-v.s)*Primitive.R v.xi v.eta (p.e:ℝ) := by
  have hg := g_positive p
  have he := e_gt_one p
  have h1 := radical_charge p v hv hRight (x := -(p.g:ℝ)) (Or.inl rfl)
  have h2 := radical_charge p v hv hRight (x := 0) (Or.inr (Or.inl rfl))
  have h3 := radical_charge p v hv hRight (x := 1) (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := radical_charge p v hv hRight (x := (p.e:ℝ)) (Or.inr (Or.inr (Or.inr rfl)))
  rw [abs_of_neg (by linarith [hv.s_pos])] at h1
  rw [abs_of_neg (by linarith [hv.s_pos])] at h2
  rw [abs_of_pos (by linarith [hv.s_lt])] at h3
  rw [abs_of_pos (by linarith [hv.s_lt])] at h4
  constructor
  · nlinarith only [h1]
  constructor
  · nlinarith only [h2]
  constructor <;> nlinarith only [h3,h4]

 theorem radical_balance (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) : Primitive.radicalMoment v.xi v.eta p.charges=0 := by
  obtain ⟨h1,h2,h3,h4⟩ := charge_numerators p v hv hRight
  have hs := differentialNumerator_s p v hv
  rw [differentialNumerator,h1,h2,h3,h4] at hs
  have hz : Real.sqrt v.A*(v.s*(v.s+p.g)*(v.s-1)*(v.s-p.e))*
      Primitive.radicalMoment v.xi v.eta p.charges=0 := by
    simp only [Primitive.radicalMoment,Parameters.charges,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero]
    linear_combination -hs
  have he := e_gt_one p
  have hg := g_positive p
  have hd : 0<v.s*(v.s+p.g)*(v.s-1)*(v.s-p.e) := by
    nlinarith [mul_pos hv.s_pos (add_pos hv.s_pos hg),
      mul_pos_of_neg_of_neg (sub_neg.mpr hv.s_lt) (show v.s-(p.e:ℝ)<0 by linarith [hv.s_lt])]
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (mul_pos (Real.sqrt_pos.mpr hv.A_pos) hd))

#print axioms radical_balance
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
