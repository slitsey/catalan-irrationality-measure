module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Residues
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2

 theorem differentialNumerator_residues (v z : ℝ) :
    differentialNumerator v z =
      -Numbers.n v (-(Numbers.g:ℝ))*z*(z-1)*(z-Numbers.e) -
      2*Numbers.n v 0*(z+Numbers.g)*(z-1)*(z-Numbers.e) -
      (1/2:ℝ)*Numbers.n v 1*z*(z+Numbers.g)*(z-Numbers.e) -
      (1/2:ℝ)*Numbers.n v (Numbers.e:ℝ)*z*(z+Numbers.g)*(z-1) := by
  norm_num [differentialNumerator, Numbers.n, Numbers.k, Numbers.b, Numbers.d,
    Numbers.a, Numbers.e, Numbers.c, Numbers.g]
  <;> ring

 theorem charge_numerators (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) :
    Numbers.n v.v (-(Numbers.g:ℝ)) = -Real.sqrt v.A*(v.s+Numbers.g)*Primitive.R v.xi v.eta (-(Numbers.g:ℝ)) ∧
    Numbers.n v.v 0 = -Real.sqrt v.A*v.s*Primitive.R v.xi v.eta 0 ∧
    Numbers.n v.v 1 = -Real.sqrt v.A*(1-v.s)*Primitive.R v.xi v.eta 1 ∧
    Numbers.n v.v (Numbers.e:ℝ) = -Real.sqrt v.A*((Numbers.e:ℝ)-v.s)*Primitive.R v.xi v.eta (Numbers.e:ℝ) := by
  have hg : (0:ℝ) < Numbers.g := by norm_num [Numbers.g]
  have he : (1:ℝ) < Numbers.e := by norm_num [Numbers.e, Numbers.c]
  have h1 := radical_charge v hn hb (x := -(Numbers.g:ℝ)) (Or.inl rfl)
  have h2 := radical_charge v hn hb (x := 0) (Or.inr (Or.inl rfl))
  have h3 := radical_charge v hn hb (x := 1) (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := radical_charge v hn hb (x := (Numbers.e:ℝ)) (Or.inr (Or.inr (Or.inr rfl)))
  rw [abs_of_neg (by linarith [hn.s_pos])] at h1
  rw [abs_of_neg (by linarith [hn.s_pos])] at h2
  rw [abs_of_pos (by linarith [hn.s_lt])] at h3
  rw [abs_of_pos (by linarith [hn.s_lt])] at h4
  constructor
  · nlinarith only [h1]
  constructor
  · nlinarith only [h2]
  constructor <;> nlinarith only [h3,h4]

 theorem radical_balance (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) : Primitive.radicalMoment v.xi v.eta charges = 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := charge_numerators v hn hb
  have hs := differentialNumerator_s v hn
  rw [differentialNumerator_residues,h1,h2,h3,h4] at hs
  have hz : Real.sqrt v.A * (v.s*(v.s+Numbers.g)*(v.s-1)*(v.s-Numbers.e)) *
      Primitive.radicalMoment v.xi v.eta charges = 0 := by
    simp only [Primitive.radicalMoment, charges, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Prod.fst, Prod.snd]
    linear_combination -hs
  have he : (1:ℝ) < Numbers.e := by norm_num [Numbers.e, Numbers.c]
  have hg : (0:ℝ) < Numbers.g := by norm_num [Numbers.g]
  have hd : 0 < v.s*(v.s+Numbers.g)*(v.s-1)*(v.s-Numbers.e) := by
    nlinarith [mul_pos hn.s_pos (add_pos hn.s_pos hg),
      mul_pos_of_neg_of_neg (sub_neg.mpr hn.s_lt) (show v.s-(Numbers.e:ℝ)<0 by linarith [hn.s_lt])]
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (mul_pos (Real.sqrt_pos.mpr hn.A_pos) hd))

#print axioms radical_balance
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
