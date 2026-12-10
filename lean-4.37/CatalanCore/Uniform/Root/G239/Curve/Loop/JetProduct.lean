module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetLinear
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RepresentationProduct

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open scoped BigOperators

noncomputable def Jet.Realizes.mul {n : ℕ} {bases : Powers} {width scale : ℕ} {p q : Jet}
    {f g : (Fin n → ℝ) → ℂ → ℂ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) (hs : 0<scale)
    (hp : p.Realizes n bases width scale f) (hq : q.Realizes n bases width scale g) :
    (p.mul bases width scale q).Realizes n bases width scale (fun η z => f η z*g η z) where
  centreFunction := fun z => hp.centreFunction z*hq.centreFunction z
  firstFunction := fun i z => hp.centreFunction z*hq.firstFunction i z+hp.firstFunction i z*hq.centreFunction z
  firstPoly := fun i => (p.centre.mul (hq.firstPoly i)).add bases width ((hp.firstPoly i).mul q.centre)
  first_eq := by simp only [Jet.mul,hp.first_eq,hq.first_eq,zipWith_ofFn_eq]
  centre_enc := hp.centre_enc.mul hq.centre_enc
  first_enc := fun i => (hp.centre_enc.mul (hq.first_enc i)).add ha hb hc hd ((hp.first_enc i).mul hq.centre_enc)
  centre_bound := by
    intro z hz
    calc
      _ = ‖hp.centreFunction z‖*‖hq.centreFunction z‖ := norm_mul _ _
      _ ≤ ((p.bounds.centre:ℝ)/(scale:ℝ))*((q.bounds.centre:ℝ)/(scale:ℝ)) := by
        gcongr <;> first | exact hp.centre_bound z hz | exact hq.centre_bound z hz
      _ = ((p.bounds.centre*q.bounds.centre:ℕ):ℝ)/(scale:ℝ)^2 := by push_cast; ring
      _ ≤ _ := rounded_square_bound _ _ hs
  linear_bound := by
    intro z hz
    have hcP := hp.centre_bound z hz
    have hcQ := hq.centre_bound z hz
    have hlP := hp.linear_bound z hz
    have hlQ := hq.linear_bound z hz
    calc
      _ ≤ ∑ i, (‖hp.centreFunction z‖*‖hq.firstFunction i z‖+
          ‖hp.firstFunction i z‖*‖hq.centreFunction z‖) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [norm_mul] using
          (norm_add_le (hp.centreFunction z*hq.firstFunction i z) (hp.firstFunction i z*hq.centreFunction z))
      _ = ‖hp.centreFunction z‖*(∑ i, ‖hq.firstFunction i z‖)+
          (∑ i, ‖hp.firstFunction i z‖)*‖hq.centreFunction z‖ := by
        rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
      _ ≤ ((p.bounds.centre:ℝ)/(scale:ℝ))*((q.bounds.linear:ℝ)/(scale:ℝ))+
          ((p.bounds.linear:ℝ)/(scale:ℝ))*((q.bounds.centre:ℝ)/(scale:ℝ)) := by gcongr
      _ = ((p.bounds.linear*q.bounds.centre+p.bounds.centre*q.bounds.linear:ℕ):ℝ)/(scale:ℝ)^2 := by push_cast; ring
      _ ≤ _ := rounded_square_bound _ _ hs
  remainder_bound := by
    intro η hη z hz
    rw [affineLinear_product]
    have hh := ((hp.encloses η hη z hz).mul hs (hq.encloses η hη z hz)).remainder_le
    convert hh using 1 <;> first | rfl | (congr 1 <;> ring)

#print axioms Jet.Realizes.mul
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
