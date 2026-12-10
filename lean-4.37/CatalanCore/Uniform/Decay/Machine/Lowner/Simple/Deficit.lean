module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Physical
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class

 theorem helper_deficit (p : Parameters) (D : ClassDRationalDesign) (hd : DesignData p D)
    (v : Coordinates) (hv : Shape p v) (j : ℝ) (hj : j < -(p.g:ℝ)) (G : ℝ → ℝ)
    (hboundary : ∀ t, G t ≤ 0) (htrace : ∀ t, j ≤ t → G t = -2*potential p v t) :
    helperDeficit D G j=deficit p v j := by
  let F (x : ℝ) : ℝ := ∫ t in min j x..max j x, max (-G t) 0
  have he : helperDeficit D G j=F 0+F (-(p.g:ℝ)) := by
    rw [Row2.Curve.helperDeficit_order_one D hd.order
      (two_head_injective hd.poleCount p.g (ne_of_gt p.g_pos) _ hd.head)]
    change (∑ i : Fin D.poleCount, F (-((D.pole i).headRate:ℝ)))=_
    have hh (i : Fin D.poleCount) : (-((D.pole i).headRate:ℝ))=
        if i.val=0 then 0 else -(p.g:ℝ) := by
      rw [hd.head i]
      split_ifs <;> norm_num
    simp_rw [hh]
    calc
      _ = ∑ i : Fin 2, F (if i.val=0 then 0 else -(p.g:ℝ)) := by
        apply Fintype.sum_equiv (finCongr hd.poleCount)
        intro i
        rfl
      _ = _ := by norm_num [Fin.sum_univ_two]
  have hF (x : ℝ) (hx : j ≤ x) : F x=2*(primitive p v x-primitive p v j) := by
    dsimp only [F]
    rw [min_eq_left hx,max_eq_right hx]
    have hi : (∫ t in j..x, max (-G t) 0)=∫ t in j..x, 2*potential p v t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htj : j ≤ t := ((uIcc_of_le hx) ▸ ht).1
      change max (-G t) 0=2*potential p v t
      rw [max_eq_left (neg_nonneg.mpr (hboundary t)),htrace t htj]
      ring
    rw [hi,intervalIntegral.integral_const_mul]
    change 2*(∫ t in j..x, Primitive.U v.xi v.eta p.charges t)=
      2*(Primitive.V v.xi v.eta p.charges x-Primitive.V v.xi v.eta p.charges j)
    rw [Primitive.integral_U_eq_V _ _ _ _ _ hv.eta_pos]
  have hj0 : j ≤ 0 := by
    have hg : (0:ℝ)<p.g := by exact_mod_cast p.g_pos
    linarith
  rw [he,hF 0 hj0,hF (-(p.g:ℝ)) hj.le]
  unfold deficit
  ring
#print axioms helper_deficit
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
