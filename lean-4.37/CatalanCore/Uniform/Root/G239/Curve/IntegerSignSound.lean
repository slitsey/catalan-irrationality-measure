module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerSign
public import CatalanCore.Uniform.Root.G239.Curve.KrawczykIntervals

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

theorem gradientMagnitude_ofFn {n : ℕ} (delta : ℤ) (w : Fin n → ℕ)
    (b : Fin n → Bounds) (m : Fin n → ℤ) :
    gradientMagnitude delta (List.ofFn w) (List.ofFn b) (List.ofFn m) =
      ∑ j, (w j : ℤ)*((magnitude (b j) : ℤ)+delta*m j) := by
  induction n with
  | zero => simp [gradientMagnitude]
  | succ n ih => rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,
      gradientMagnitude,Fin.sum_univ_succ,ih]

theorem gradientSignCheck_sound (S delta : ℤ) (positive : Bool) (value : Bounds)
    (weights : List ℕ) (gradients : List Bounds) (masses : List ℤ) (f fc : ℝ)
    (checked : gradientSignCheck S delta positive value weights gradients masses=true)
    (hcentre : (liftBounds value S).Contains fc)
    (hdiff : |f-fc|≤(delta : ℝ)*(gradientMagnitude delta weights gradients masses : ℝ)/(S : ℝ)^2) :
    if positive then 0<f else f<0 := by
  have h := of_decide_eq_true checked
  change 0<S ∧ 0≤delta ∧ _ at h
  have hs : (0 : ℝ)<(S : ℝ) := by exact_mod_cast h.1
  have hc := (liftBounds_contains value S h.1 fc).mp hcentre
  have hd := abs_le.mp hdiff
  cases positive with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
    have hi : (value.2 : ℝ)*(S : ℝ) <
        -(delta : ℝ)*(gradientMagnitude delta weights gradients masses : ℝ) := by
      exact_mod_cast h.2.2
    have he : (f-fc)*(S : ℝ)^2 ≤
        (delta : ℝ)*(gradientMagnitude delta weights gradients masses : ℝ) :=
      (le_div_iff₀ (sq_pos_of_pos hs)).mp hd.2
    have hb : (S : ℝ)*fc≤(value.2 : ℝ) := hc.2
    nlinarith [mul_le_mul_of_nonneg_left hb hs.le]
  | true =>
    simp only [↓reduceIte] at h ⊢
    have hi : (delta : ℝ)*(gradientMagnitude delta weights gradients masses : ℝ) <
        (value.1 : ℝ)*(S : ℝ) := by exact_mod_cast h.2.2
    have he : -(delta : ℝ)*(gradientMagnitude delta weights gradients masses : ℝ) ≤
        (f-fc)*(S : ℝ)^2 := by
      have hh := (mul_le_mul_iff_left₀ (sq_pos_of_pos hs)).mpr hd.1
      field_simp at hh
      nlinarith
    have hb : (value.1 : ℝ)≤(S : ℝ)*fc := hc.1
    nlinarith [mul_le_mul_of_nonneg_left hb hs.le]

#print axioms gradientSignCheck_sound

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
