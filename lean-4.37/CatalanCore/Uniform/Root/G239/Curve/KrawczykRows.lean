module

public import CatalanCore.Uniform.Root.G239.Curve.KrawczykIntervals

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

open CatalanCore.Uniform.Decay.CurveSign

theorem rowBound_eq_integer {n : ℕ} (C : KrawczykCert n)
    (A : Fin n → Fin n → ℤ) (J : Fin n → Fin n → Bounds)
    (S : ℤ) (hS : 0<S) (r : ℚ) (hr : r≠0)
    (hR : ∀ j, C.radius j=r)
    (hA : ∀ i k, C.preconditioner i k=(A i k : ℚ)/(S : ℚ))
    (hJ : ∀ k j, C.jacobian k j=liftBounds (J k j) S) (i : Fin n) :
    C.rowBound i =
      (errorMass (List.ofFn (A i))
        (List.ofFn (fun j => (if i=j then S*S else 0,List.ofFn (fun k => J k j)))) : ℚ)
        / ((S : ℚ)*(S : ℚ)) := by
  rw [KrawczykCert.rowBound,errorMass_ofFn,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hR j,hR i,mul_div_cancel_right₀ _ hr,error_eq_lift C A J S hS hA hJ i j,
    liftBounds_magnitude _ _ (mul_pos hS hS),Int.cast_mul]

#print axioms rowBound_eq_integer

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
