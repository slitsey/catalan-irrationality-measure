module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerInterval
public import CatalanCore.Uniform.Root.G239.Curve.KrawczykBridge

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

open CatalanCore.Uniform.Decay.CurveSign

theorem liftBounds_contains (b : Bounds) (S : ℤ) (hS : 0<S) (x : ℝ) :
    (liftBounds b S).Contains x ↔ (b.1 : ℝ)≤(S : ℝ)*x ∧ (S : ℝ)*x≤(b.2 : ℝ) := by
  have hs : (0 : ℝ)<(S : ℝ) := by exact_mod_cast hS
  simp only [liftBounds,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast]
  constructor
  · intro h
    constructor
    · have hh := (div_le_iff₀ hs).mp h.1
      nlinarith
    · have hh := (le_div_iff₀ hs).mp h.2
      nlinarith
  · intro h
    constructor
    · apply (div_le_iff₀ hs).mpr
      nlinarith [h.1]
    · apply (le_div_iff₀ hs).mpr
      nlinarith [h.2]

theorem liftBounds_magnitude (b : Bounds) (S : ℤ) (hS : 0<S) :
    (liftBounds b S).magnitude = (magnitude b : ℚ)/(S : ℚ) := by
  have hs : (0 : ℚ)<(S : ℚ) := by exact_mod_cast hS
  simp only [liftBounds,RatInterval.magnitude,abs_div,abs_of_pos hs]
  rw [max_div_div_right hs.le]
  congr 1
  simp only [magnitude,Nat.cast_max,Nat.cast_natAbs,Int.cast_abs]

theorem liftBounds_sub (a b : Bounds) (S : ℤ) :
    (liftBounds a S).sub (liftBounds b S) = liftBounds (a.1-b.2,a.2-b.1) S := by
  apply congrArg₂ RatInterval.mk <;>
    simp only [liftBounds,RatInterval.sub,Int.cast_sub,sub_div]

theorem liftBounds_point (a S : ℤ) (hS : S≠0) :
    RatInterval.point (a : ℚ) = liftBounds (a*S,a*S) S := by
  have hs : (S : ℚ)≠0 := by exact_mod_cast hS
  apply congrArg₂ RatInterval.mk <;> simp [liftBounds,RatInterval.point,Int.cast_mul,hs]

theorem errorMass_ofFn {n : ℕ} (a : List ℤ) (identity : Fin n → ℤ)
    (columns : Fin n → List Bounds) :
    errorMass a (List.ofFn (fun j => (identity j,columns j))) =
      ∑ j, magnitude (identity j-(intervalDot a (columns j)).2,
        identity j-(intervalDot a (columns j)).1) := by
  induction n with
  | zero => simp [errorMass]
  | succ n ih =>
    rw [List.ofFn_succ,errorMass,Fin.sum_univ_succ,ih]

theorem error_eq_lift {n : ℕ} (C : KrawczykCert n)
    (A : Fin n → Fin n → ℤ) (J : Fin n → Fin n → Bounds) (S : ℤ) (hS : 0<S)
    (hA : ∀ i k, C.preconditioner i k=(A i k : ℚ)/(S : ℚ))
    (hJ : ∀ k j, C.jacobian k j=liftBounds (J k j) S) (i j : Fin n) :
    C.error i j = liftBounds
      ((if i=j then S*S else 0)-(intervalDot (List.ofFn (A i)) (List.ofFn (fun k => J k j))).2,
       (if i=j then S*S else 0)-(intervalDot (List.ofFn (A i)) (List.ofFn (fun k => J k j))).1)
      (S*S) := by
  have hs2 : S*S≠0 := mul_ne_zero (ne_of_gt hS) (ne_of_gt hS)
  simp only [KrawczykCert.error]
  simp_rw [hA,hJ]
  rw [preconditioned_sum _ _ S hS]
  have hp : RatInterval.point (if i=j then 1 else 0) =
      liftBounds (if i=j then S*S else 0,if i=j then S*S else 0) (S*S) := by
    by_cases hij : i=j
    · simpa only [hij,↓reduceIte,Int.cast_one,one_mul] using liftBounds_point 1 (S*S) hs2
    · simpa only [hij,↓reduceIte,Int.cast_zero,zero_mul] using liftBounds_point 0 (S*S) hs2
  rw [hp,liftBounds_sub]

#print axioms liftBounds_contains
#print axioms liftBounds_magnitude
#print axioms errorMass_ofFn
#print axioms error_eq_lift

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
