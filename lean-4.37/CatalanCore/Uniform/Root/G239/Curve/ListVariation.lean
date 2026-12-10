module

public import CatalanCore.Uniform.Root.G239.Curve.ListBasis
public import CatalanCore.Uniform.Root.G239.Curve.FiniteList
public import CatalanCore.Uniform.Root.G239.Curve.DensePolynomial

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

theorem weightedDegree_ofFn {n : ℕ} (es : List ℕ) (w : Fin n → ℕ) (hlen : es.length=n) :
    weightedDegree es (List.ofFn w) = ∑ i, es[i.val]!*w i := by
  induction n generalizing es with
  | zero =>
    have he : es=[] := List.eq_nil_of_length_eq_zero hlen
    subst es
    simp [weightedDegree]
  | succ n ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have ht : es.length=n := Nat.succ.inj hlen
      rw [List.ofFn_succ,weightedDegree,Fin.sum_univ_succ,ih es _ ht]
      congr 1

theorem integerMonomial_ofFn_cast {n : ℕ} (es : List ℕ) (R : Fin n → ℤ) (hlen : es.length=n) :
    (integerMonomial es (List.ofFn R) : ℝ) = ∏ i, (R i : ℝ)^es[i.val]! := by
  have h := integerMonomial_scaled es (List.ofFn R) 1 (by decide) (by simpa using hlen)
  simpa only [Int.cast_one,div_one,one_pow,one_mul,List.map_ofFn,Function.comp_def,
    monomial_ofFn es (fun i => (R i : ℝ)) hlen] using h

theorem monomial_variation {n : ℕ} (es : List ℕ) (x c : Fin n → ℝ)
    (R : Fin n → ℤ) (w : Fin n → ℕ) (delta : ℝ) (hlen : es.length=n)
    (hR : ∀ i, 1≤R i) (hd : 0≤delta)
    (hx : ∀ i, ‖x i‖≤(R i : ℝ)) (hc : ∀ i, ‖c i‖≤(R i : ℝ))
    (hxc : ∀ i, ‖x i-c i‖≤(w i : ℝ)*delta) :
    |monomial es (List.ofFn x)-monomial es (List.ofFn c)| ≤
      (((weightedDegree es (List.ofFn w) : ℤ)*integerMonomial es (List.ofFn R) : ℤ) : ℝ)*delta := by
  rw [monomial_ofFn es x hlen,monomial_ofFn es c hlen]
  have h := CatalanCore.Uniform.Root.G239.Curve.monomial_sub_bound
    (fun i => es[i.val]!) x c (fun i => (R i : ℝ)) (fun i => (w i : ℝ)) delta
    (fun i => by exact_mod_cast hR i) (fun i => Nat.cast_nonneg _) hd hx hc hxc
  rw [Int.cast_mul,Int.cast_natCast,weightedDegree_ofFn es w hlen,
    integerMonomial_ofFn_cast es R hlen,Nat.cast_sum]
  simpa only [Real.norm_eq_abs,Nat.cast_mul] using h

theorem denseVariation (a masses : List ℤ) (xs cs : List ℝ) (delta : ℝ)
    (hlen : xs.length=cs.length)
    (h : List.Forall₂ (fun (m : ℤ) (p : ℝ × ℝ) => |p.1-p.2|≤(m : ℝ)*delta)
      masses (List.zip xs cs)) :
    |linearValue a xs-linearValue a cs|≤(denseMass a masses : ℝ)*delta := by
  induction a generalizing masses xs cs with
  | nil => simp [linearValue,denseMass]
  | cons a coefficients ih =>
    cases xs with
    | nil =>
      have he : cs=[] := List.eq_nil_of_length_eq_zero hlen.symm
      subst cs
      cases h
      simp [linearValue,denseMass]
    | cons x xs =>
      cases cs with
      | nil => simp at hlen
      | cons c cs =>
        have hl : xs.length=cs.length := Nat.succ.inj hlen
        change List.Forall₂ _ masses ((x,c)::List.zip xs cs) at h
        cases h with
        | @cons m pair masses pairs hm ht =>
          have hh := ih masses xs cs hl ht
          by_cases ha : a=0
          · simpa [linearValue,denseMass,ha] using hh
          · simp only [linearValue,denseMass,ha,↓reduceIte,Int.cast_add,Int.cast_mul,
              Int.cast_natCast,Nat.cast_natAbs,Int.cast_abs]
            calc
              _=|(a : ℝ)*(x-c)+(linearValue coefficients xs-linearValue coefficients cs)| := by congr 1; ring
              _≤|(a : ℝ)*(x-c)|+|linearValue coefficients xs-linearValue coefficients cs| := abs_add_le _ _
              _≤|(a : ℝ)| *((m : ℝ)*delta)+(denseMass coefficients masses : ℝ)*delta := by
                rw [abs_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) hh
              _=_ := by norm_cast; push_cast; ring

#print axioms weightedDegree_ofFn
#print axioms monomial_variation
#print axioms denseVariation

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
