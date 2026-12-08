module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve.Design
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
open Set MeasureTheory Numbers
open CatalanCore.Uniform.Decay.Class

/-- The EP's two simple helper intervals have exactly the endpoint deficit
used in the row2 energy calculation. -/
theorem deficit_eq (s : ℚ) (hs : s=1/3 ∨ s=2/3) (v : Values) (hv : AlgebraicN1 v)
    {j : ℝ} (hj : j < -(g:ℝ)) (G : ℝ → ℝ)
    (hboundary : ∀ t, G t ≤ 0)
    (htrace : ∀ t, j ≤ t → G t = -2*Energy.row2U v t) :
    helperDeficit (Root.design s hs) G j = Value.deficit v j := by
  let A (x : ℝ) : ℝ := ∫ t in min j x..max j x, max (-G t) 0
  have he : helperDeficit (Root.design s hs) G j = A 0 + A (-(g:ℝ)) := by
    rw [helperDeficit_order_one _ (fun p => (Root.design_poles s hs p).2.1)
      (two_head_injective (Root.design_poleCount s hs) g (by norm_num [g]) _
        (fun p => (Root.design_poles s hs p).2.2.2.1))]
    change (∑ p : Fin (Root.design s hs).poleCount, A (-((Root.design s hs).pole p).headRate)) = _
    have hhead (p : Fin (Root.design s hs).poleCount) :
        (-(((Root.design s hs).pole p).headRate:ℝ)) = if p.val=0 then 0 else -(g:ℝ) := by
      rw [(Root.design_poles s hs p).2.2.2.1]
      split_ifs <;> norm_num [g]
    simp_rw [hhead]
    calc
      _ = ∑ p : Fin 2, A (if p.val=0 then 0 else -(g:ℝ)) := by
        apply Fintype.sum_equiv (finCongr (Root.design_poleCount s hs))
        intro p
        rfl
      _ = _ := by norm_num [Fin.sum_univ_two]
  have hA (x : ℝ) (hx : j ≤ x) :
      A x = 2*(Energy.row2V v x-Energy.row2V v j) := by
    dsimp only [A]
    rw [min_eq_left hx,max_eq_right hx]
    have hi : (∫ t in j..x, max (-G t) 0) = ∫ t in j..x, 2*Energy.row2U v t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htj : j ≤ t := ((uIcc_of_le hx) ▸ ht).1
      change max (-G t) 0 = 2*Energy.row2U v t
      rw [max_eq_left (neg_nonneg.mpr (hboundary t)),htrace t htj]
      ring
    rw [hi,intervalIntegral.integral_const_mul]
    change 2*(∫ t in j..x, Primitive.U v.xi v.eta Energy.row2Charges t) =
      2*(Primitive.V v.xi v.eta Energy.row2Charges x-Primitive.V v.xi v.eta Energy.row2Charges j)
    rw [Primitive.integral_U_eq_V _ _ _ _ _ hv.eta_pos]
  have hj0 : j ≤ 0 := by
    have hg : (0:ℝ)<g := by norm_num [g]
    linarith
  rw [he,hA 0 hj0,hA (-(g:ℝ)) hj.le]
  unfold Value.deficit
  ring

#print axioms deficit_eq
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
