module

public import CatalanCore.Uniform.Root.G239.Curve.GradientVariation
public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialSound
public import CatalanCore.Uniform.Root.G239.Curve.IntegerSignSound

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

open IntegerSystem CatalanCore.Uniform.Decay.CurveSign

theorem derivative_lengths {n : ℕ} (p : Poly) (j : Fin n)
    (hlen : ∀ t ∈ p, t.2.length=n) :
    ∀ t ∈ derivative p j.val, t.2.length=n := by
  intro t ht
  obtain ⟨⟨a,es⟩,hm,he⟩ := List.mem_filterMap.mp ht
  dsimp only at he
  by_cases hz : es[j.val]! = 0
  · simp only [hz,↓reduceIte] at he
    cases he
  · simp only [hz,↓reduceIte] at he
    have heq := Option.some.inj he
    rw [← heq]
    simpa using hlen (a,es) hm

theorem derivative_differential {n : ℕ} (p : Poly) (j : Fin n) (x : Fin n → ℝ)
    (hlen : ∀ t ∈ p, t.2.length=n) :
    value (derivative p j.val) (List.ofFn x)=
      IntegerPolynomial.differential (toPolynomial n p) x (Pi.single j 1) := by
  rw [value_toPolynomial _ _ (derivative_lengths p j hlen),
    toPolynomial_derivative p j hlen,IntegerPolynomial.derivative_value]

theorem gradient_sign {n : ℕ} (p : Poly) (c x : Fin n → ℝ)
    (S delta : ℤ) (positive : Bool) (b : Bounds)
    (w : Fin n → ℕ) (gb : Fin n → Bounds) (gm : Fin n → ℤ)
    (hS : 0<S) (hd : 0≤delta) (hlen : ∀ t ∈ p, t.2.length=n)
    (hxc : ∀ j, |x j-c j|≤(w j : ℝ)*((delta : ℝ)/(S : ℝ)))
    (hc : (liftBounds b S).Contains (value p (List.ofFn c)))
    (hgc : ∀ j, (liftBounds (gb j) S).Contains (value (derivative p j.val) (List.ofFn c)))
    (hgv : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      |value (derivative p j.val) (List.ofFn (AffineMap.lineMap c x s))-
        value (derivative p j.val) (List.ofFn c)|≤(gm j : ℝ)*((delta : ℝ)/(S : ℝ)))
    (checked : gradientSignCheck S delta positive b (List.ofFn w) (List.ofFn gb) (List.ofFn gm)=true) :
    if positive then 0<value p (List.ofFn x) else value p (List.ofFn x)<0 := by
  have hs : (0 : ℝ)<(S : ℝ) := by exact_mod_cast hS
  have hdelta : (0 : ℝ)≤(delta : ℝ) := by exact_mod_cast hd
  have hdiff := gradient_difference_bound
    (fun z => value p (List.ofFn z)) (IntegerPolynomial.differential (toPolynomial n p))
    c x (fun j => (w j : ℝ))
    (fun j => ((magnitude (gb j) : ℝ)+(delta : ℝ)*(gm j : ℝ))/(S : ℝ))
    ((delta : ℝ)/(S : ℝ)) (div_nonneg hdelta hs.le) (fun j => Nat.cast_nonneg _)
    hxc (by
      intro s hst
      have he : (fun z => value p (List.ofFn z))=IntegerPolynomial.value (toPolynomial n p) := by
        funext z
        exact value_toPolynomial p z hlen
      rw [he]
      exact IntegerPolynomial.hasFDerivAt _ _)
    (by
      intro s hst j
      rw [← derivative_differential p j _ hlen]
      have hm := RatInterval.abs_le_magnitude (hgc j)
      rw [liftBounds_magnitude _ _ hS] at hm
      push_cast at hm
      have hv := hgv s hst j
      have ht := abs_add_le
        (value (derivative p j.val) (List.ofFn (AffineMap.lineMap c x s))-
          value (derivative p j.val) (List.ofFn c))
        (value (derivative p j.val) (List.ofFn c))
      ring_nf at ht
      calc
        _≤(gm j : ℝ)*((delta : ℝ)/(S : ℝ))+(magnitude (gb j) : ℝ)/(S : ℝ) := by linarith
        _=_ := by ring)
  apply gradientSignCheck_sound S delta positive b (List.ofFn w) (List.ofFn gb) (List.ofFn gm)
    _ _ checked hc
  convert hdiff using 1
  rw [gradientMagnitude_ofFn]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  ring

#print axioms gradient_sign

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
