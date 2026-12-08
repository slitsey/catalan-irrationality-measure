module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CanceledDifferential

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Polynomial Complex Set CoverAux

 theorem admissible_H_ne_zero (d : Data) (h : d.Admissible) : d.H≠0 := by
  intro hz
  have ht := h.H_tip
  simp [hz,CoverAux.eval] at ht

 theorem branches_monic (rs : List ℝ) : (branches rs).Monic := by
  induction rs with
  | nil => simpa [branches] using (monic_one : Monic (1 : Polynomial ℝ))
  | cons r rs ih => simpa only [branches,List.map_cons,List.prod_cons] using (monic_X_sub_C r).mul ih

 theorem branches_natDegree (rs : List ℝ) : (branches rs).natDegree=rs.length := by
  induction rs with
  | nil => simp [branches]
  | cons r rs ih =>
    change ((X-C r)*branches rs).natDegree=rs.length+1
    rw [natDegree_mul (X_sub_C_ne_zero r) (branches_monic rs).ne_zero,natDegree_X_sub_C,ih]
    omega

 theorem data_Q_natDegree (d : Data) : d.Q.natDegree=2 := by
  rw [Data.Q,natDegree_add_C,natDegree_pow,natDegree_X_sub_C]
 theorem data_Q_ne_zero (d : Data) : d.Q≠0 := by
  intro hz
  have hd := data_Q_natDegree d
  rw [hz] at hd
  norm_num at hd

 theorem characteristic_natDegree (d : Data) (h : d.Admissible) :
    (d.N^2-d.E).natDegree=2*d.H.natDegree+2+d.roots.length := by
  rw [h.characteristic]
  have hH := admissible_H_ne_zero d h
  have hA : C d.A≠0 := C_ne_zero.mpr (ne_of_gt h.A_pos)
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero hA (pow_ne_zero 2 hH)) (data_Q_ne_zero d)) (branches_monic d.roots).ne_zero,
    natDegree_mul (mul_ne_zero hA (pow_ne_zero 2 hH)) (data_Q_ne_zero d),
    natDegree_C_mul (ne_of_gt h.A_pos),natDegree_pow,data_Q_natDegree,branches_natDegree]

 theorem poleCancellation_natDegree (d : Data) :
    (poleCancellation d).natDegree+(distinctPoles d).card=2*d.P.natDegree := by
  have hs : (simplePolePolynomial d).Monic := monic_prod_of_monic _ _ (fun r hr=>monic_X_sub_C r)
  have he := congrArg Polynomial.natDegree (poleCancellation_product d)
  rw [natDegree_mul (poleCancellation_monic d).ne_zero hs.ne_zero,natDegree_pow] at he
  have hd : (simplePolePolynomial d).natDegree=(distinctPoles d).card := by
    exact natDegree_finsetProd_X_sub_C_eq_card (distinctPoles d) id
  rwa [hd] at he

private theorem critical_natDegree_bound (N Δ : Polynomial ℝ) (hΔ : 0<Δ.natDegree) :
    (2*Δ*N.derivative-N*Δ.derivative).natDegree≤N.natDegree+Δ.natDegree-1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · by_cases hn : N.natDegree=0
    · rw [(derivative_eq_zero).mpr hn]
      simp
    · have hd := natDegree_derivative_le N
      have hp : (2*Δ*N.derivative).natDegree≤Δ.natDegree+N.derivative.natDegree := by
        have hh : (2*Δ).natDegree≤Δ.natDegree := by
          simpa only [C_ofNat] using natDegree_C_mul_le (2 : ℝ) Δ
        exact natDegree_mul_le.trans (Nat.add_le_add_right hh _)
      omega
  · have hp := (natDegree_mul_le (p := N) (q := Δ.derivative))
    have hd := natDegree_derivative_le Δ
    omega

/-- N1's finite coefficient matching gives precisely the infinity degree
clearance needed by the compactified phase and first-moment numerators. -/
theorem canceledCritical_natDegree (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1)
    (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2) :
    (canceledCritical d).natDegree≤(distinctPoles d).card+d.roots.length/2 := by
  by_cases hK : canceledCritical d=0
  · simp [hK]
  · have hH := admissible_H_ne_zero d h
    have hG := (poleCancellation_monic d).ne_zero
    have he : d.H*poleCancellation d*canceledCritical d=
        -(2*(d.N^2-d.E)*d.N.derivative-d.N*(d.N^2-d.E).derivative) := by
      rw [mul_assoc,canceledCritical_identity d h,cancel_H_polynomial d h]
      simp only [derivative_sub,derivative_pow]
      norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one,C_ofNat]
      ring
    have he' := congrArg Polynomial.natDegree he
    rw [natDegree_mul (mul_ne_zero hH hG) hK,natDegree_mul hH hG,natDegree_neg] at he'
    have hc := characteristic_natDegree d h
    have hg := poleCancellation_natDegree d
    have hb := critical_natDegree_bound d.N (d.N^2-d.E) (by omega)
    omega

#print axioms canceledCritical_natDegree
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
