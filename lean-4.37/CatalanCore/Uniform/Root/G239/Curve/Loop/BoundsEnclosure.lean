module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.FixedBoundsSound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

structure Bounds.Encloses (scale : ℕ) (b : Bounds) (c v r : ℂ) : Prop where
  centre_le : ‖c‖≤(b.centre:ℝ)/(scale:ℝ)
  linear_le : ‖v‖≤(b.linear:ℝ)/(scale:ℝ)
  remainder_le : ‖r‖≤(b.remainder:ℝ)/(scale:ℝ)

theorem rounded_square_bound (n scale : ℕ) (hs : 0<scale) :
    (n:ℝ)/(scale:ℝ)^2≤(upperQuotient n scale:ℝ)/(scale:ℝ) := by
  have h := div_le_div_of_nonneg_right (div_le_upperQuotient n scale hs)
    (by positivity : (0:ℝ)≤(scale:ℝ))
  simpa only [div_div,pow_two] using h

theorem Bounds.Encloses.add {scale : ℕ} {p q : Bounds} {c d v w r s : ℂ}
    (hp : p.Encloses scale c v r) (hq : q.Encloses scale d w s) :
    (p.add q).Encloses scale (c+d) (v+w) (r+s) := by
  constructor
  · simpa only [Bounds.add,Nat.cast_add,add_div] using
      (norm_add_le c d).trans (add_le_add hp.centre_le hq.centre_le)
  · simpa only [Bounds.add,Nat.cast_add,add_div] using
      (norm_add_le v w).trans (add_le_add hp.linear_le hq.linear_le)
  · simpa only [Bounds.add,Nat.cast_add,add_div] using
      (norm_add_le r s).trans (add_le_add hp.remainder_le hq.remainder_le)

theorem Bounds.Encloses.neg {scale : ℕ} {p : Bounds} {c v r : ℂ}
    (hp : p.Encloses scale c v r) : p.Encloses scale (-c) (-v) (-r) := by
  exact ⟨by simpa only [norm_neg] using hp.centre_le,
    by simpa only [norm_neg] using hp.linear_le,
    by simpa only [norm_neg] using hp.remainder_le⟩

theorem Bounds.Encloses.mul {scale : ℕ} {p q : Bounds} {c d v w r s : ℂ}
    (hs : 0<scale) (hp : p.Encloses scale c v r) (hq : q.Encloses scale d w s) :
    (p.mul scale q).Encloses scale (c*d) (c*w+v*d)
      ((c+v+r)*(d+w+s)-c*d-(c*w+v*d)) := by
  constructor
  · change ‖c*d‖≤(upperQuotient (p.centre*q.centre) scale:ℝ)/(scale:ℝ)
    calc
      _ = ‖c‖*‖d‖ := norm_mul _ _
      _ ≤ ((p.centre:ℝ)/(scale:ℝ))*((q.centre:ℝ)/(scale:ℝ)) := by gcongr; exact hp.centre_le; exact hq.centre_le
      _ = ((p.centre*q.centre:ℕ):ℝ)/(scale:ℝ)^2 := by push_cast; ring
      _ ≤ _ := rounded_square_bound _ _ hs
  · change ‖c*w+v*d‖≤(upperQuotient (p.linear*q.centre+p.centre*q.linear) scale:ℝ)/(scale:ℝ)
    calc
      _ ≤ ‖c‖*‖w‖+‖v‖*‖d‖ := by simpa only [norm_mul] using norm_add_le (c*w) (v*d)
      _ ≤ ((p.centre:ℝ)/(scale:ℝ))*((q.linear:ℝ)/(scale:ℝ))+
          ((p.linear:ℝ)/(scale:ℝ))*((q.centre:ℝ)/(scale:ℝ)) := by
        gcongr <;> first | exact hp.centre_le | exact hq.linear_le | exact hp.linear_le | exact hq.centre_le
      _ = ((p.linear*q.centre+p.centre*q.linear:ℕ):ℝ)/(scale:ℝ)^2 := by push_cast; ring
      _ ≤ _ := rounded_square_bound _ _ hs
  · change ‖(c+v+r)*(d+w+s)-c*d-(c*w+v*d)‖≤
      (upperQuotient (p.centre*q.remainder+q.centre*p.remainder+
        p.linear*q.linear+p.linear*q.remainder+q.linear*p.remainder+p.remainder*q.remainder) scale:ℝ)/(scale:ℝ)
    calc
      _ ≤ ‖c‖*‖s‖+‖d‖*‖r‖+‖v‖*‖w‖+‖v‖*‖s‖+‖w‖*‖r‖+‖r‖*‖s‖ :=
        norm_affine_product_remainder c d v w r s
      _ ≤ ((p.centre:ℝ)/(scale:ℝ))*((q.remainder:ℝ)/(scale:ℝ))+
          ((q.centre:ℝ)/(scale:ℝ))*((p.remainder:ℝ)/(scale:ℝ))+
          ((p.linear:ℝ)/(scale:ℝ))*((q.linear:ℝ)/(scale:ℝ))+
          ((p.linear:ℝ)/(scale:ℝ))*((q.remainder:ℝ)/(scale:ℝ))+
          ((q.linear:ℝ)/(scale:ℝ))*((p.remainder:ℝ)/(scale:ℝ))+
          ((p.remainder:ℝ)/(scale:ℝ))*((q.remainder:ℝ)/(scale:ℝ)) := by
        gcongr <;> first | exact hp.centre_le | exact hq.centre_le | exact hp.linear_le | exact hq.linear_le | exact hp.remainder_le | exact hq.remainder_le
      _ = ((p.centre*q.remainder+q.centre*p.remainder+p.linear*q.linear+
          p.linear*q.remainder+q.linear*p.remainder+p.remainder*q.remainder:ℕ):ℝ)/(scale:ℝ)^2 := by push_cast; ring
      _ ≤ _ := rounded_square_bound _ _ hs

#print axioms Bounds.Encloses.mul
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
