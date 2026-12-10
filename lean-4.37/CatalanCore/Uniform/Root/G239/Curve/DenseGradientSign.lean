module

public import CatalanCore.Uniform.Root.G239.Curve.ListGradient
public import CatalanCore.Uniform.Root.G239.Curve.BasisVariation
public import CatalanCore.Uniform.Root.G239.Curve.DensePolynomial
public import CatalanCore.Uniform.Root.G239.Curve.FiniteList

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

open IntegerSystem

/-- One interpreter for a source row and its gradient rows, with an already checked basis. -/
theorem dense_gradient_sign {n : ℕ} (p : Poly) (source : List ℤ)
    (rows : Fin n → List ℤ) (basis : List (List ℕ)) (lower masses : List ℤ)
    (c x : Fin n → ℝ) (R : Fin n → ℤ) (w : Fin n → ℕ)
    (S delta : ℤ) (positive : Bool) (b : Bounds)
    (gb : Fin n → Bounds) (gm : Fin n → ℤ)
    (hS : 0<S) (hd : 0≤delta) (hR : ∀ j, 1≤R j)
    (hcentre : ∀ a : List ℤ,
      ((denseBounds a lower).1 : ℝ)/(S : ℝ)≤value (densePolynomial a basis) (List.ofFn c) ∧
      value (densePolynomial a basis) (List.ofFn c)≤((denseBounds a lower).2 : ℝ)/(S : ℝ))
    (hbasis : List.Forall₂ (fun es m => es.length=n ∧
      m=(weightedDegree es (List.ofFn w) : ℤ)*integerMonomial es (List.ofFn R)) basis masses)
    (hsource : densePolynomial source basis=p) (hbound : denseBounds source lower=b)
    (hder : ∀ j, derivative p j.val=densePolynomial (rows j) basis)
    (hrows : ∀ j, denseBounds (rows j) lower=gb j ∧ denseMass (rows j) masses=gm j)
    (hc : ∀ j, ‖c j‖≤(R j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j, ‖AffineMap.lineMap c x s j‖≤(R j : ℝ))
    (hxc : ∀ j, |x j-c j|≤(w j : ℝ)*((delta : ℝ)/(S : ℝ)))
    (checked : gradientSignCheck S delta positive b (List.ofFn w) (List.ofFn gb) (List.ofFn gm)=true) :
    if positive then 0<value p (List.ofFn x) else value p (List.ofFn x)<0 := by
  have hlen : ∀ t∈p, t.2.length=n := by
    rw [← hsource]
    exact densePolynomial_lengths _ _ _
      (forall_left_of_forall2 hbasis _ (fun _ _ h => h.1))
  apply gradient_sign p c x S delta positive b w gb gm hS hd hlen hxc
  · have hh := hcentre source
    rw [hsource,hbound] at hh
    simpa only [liftBounds,CatalanCore.Uniform.Decay.CurveSign.RatInterval.Contains,
      Rat.cast_div,Rat.cast_intCast] using hh
  · intro j
    have hh := hcentre (rows j)
    rw [← hder j,(hrows j).1] at hh
    simpa only [liftBounds,CatalanCore.Uniform.Decay.CurveSign.RatInterval.Contains,
      Rat.cast_div,Rat.cast_intCast] using hh
  · intro s hs j
    rw [hder j,← (hrows j).2]
    apply densePolynomial_variation _ _ _ _ c R w _ hR
      (div_nonneg (by exact_mod_cast hd) (by exact_mod_cast hS.le)) (hx s hs) hc
      (fun k => ?_) hbasis
    simpa only [Real.norm_eq_abs] using lineMap_box_deviation c x (fun k => (w k : ℝ))
      ((delta : ℝ)/(S : ℝ))
      (div_nonneg (by exact_mod_cast hd) (by exact_mod_cast hS.le))
      (fun k => Nat.cast_nonneg _) hxc s hs k
  · exact checked

#print axioms dense_gradient_sign

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
