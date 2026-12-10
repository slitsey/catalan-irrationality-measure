module

public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialData
public import CatalanCore.Uniform.Root.G239.Curve.IntegerPolynomial

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

noncomputable def linearValue : List ℤ → List ℝ → ℝ
  | [], _ => 0
  | a :: coefficients, values => match values with
    | [] => 0
    | x :: xs => (a : ℝ)*x + linearValue coefficients xs

theorem denseBounds_sound (coefficients lower : List ℤ) (xs : List ℝ)
    (hb : List.Forall₂ (fun (b : ℤ) (x : ℝ) => (b : ℝ) ≤ x ∧ x ≤ (b : ℝ)+1) lower xs) :
    ((denseBounds coefficients lower).1 : ℝ) ≤ linearValue coefficients xs ∧
      linearValue coefficients xs ≤ ((denseBounds coefficients lower).2 : ℝ) := by
  induction coefficients generalizing lower xs with
  | nil => simp [denseBounds, linearValue]
  | cons a coefficients ih =>
    cases hb with
    | nil => simp [denseBounds, linearValue]
    | @cons b x lower xs hx ht =>
      have hh := ih lower xs ht
      by_cases ha : a = 0
      · simpa [denseBounds, linearValue, ha] using hh
      · by_cases hp : 0 ≤ a
        · have hp' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp
          simp only [denseBounds, ha, ↓reduceIte, hp, linearValue,
            Int.cast_add, Int.cast_mul, Int.cast_one] at *
          constructor <;> nlinarith [hx.1,hx.2,hh.1,hh.2]
        · have hp' : (a : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hp)
          simp only [denseBounds, ha, ↓reduceIte, hp, linearValue,
            Int.cast_add, Int.cast_mul, Int.cast_one] at *
          constructor <;> nlinarith [hx.1,hx.2,hh.1,hh.2]

noncomputable def monomial : List ℕ → List ℝ → ℝ
  | [], _ => 1
  | e :: es, coordinates => match coordinates with
    | [] => 0
    | x :: xs => x^e * monomial es xs

noncomputable def value (p : Poly) (x : List ℝ) : ℝ :=
  (p.map (fun (t : ℤ × List ℕ) => (t.1 : ℝ)*monomial t.2 x)).sum

def toPolynomial (n : ℕ) (p : Poly) : IntegerPolynomial.Poly n :=
  p.map (fun (a,es) => ⟨a,fun j => es[j.val]!⟩)

theorem set_powers {n : ℕ} (es : List ℕ) (j : Fin n) (a : ℕ) (hlen : es.length = n) :
    (fun k : Fin n => (es.set j.val a)[k.val]!) =
      Function.update (fun k : Fin n => es[k.val]!) j a := by
  classical
  funext k
  by_cases hk : k = j
  · subst k
    have hj : j.val < es.length := by simpa [hlen] using j.isLt
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hj]
  · have hkj : j.val ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [Function.update_of_ne hk, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_ne hkj]

theorem toPolynomial_derivative {n : ℕ} (p : Poly) (j : Fin n)
    (hlen : ∀ t ∈ p, t.2.length = n) :
    toPolynomial n (derivative p j.val) = IntegerPolynomial.derivative (toPolynomial n p) j := by
  classical
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a,es⟩ := t
    have hl : es.length = n := hlen (a,es) (by simp)
    have ht : ∀ t ∈ p, t.2.length = n := fun t hm => hlen t (by simp [hm])
    by_cases he : es[j.val]! = 0
    · simpa only [derivative, toPolynomial, IntegerPolynomial.derivative,
        List.filterMap_cons, List.map_cons, he, ↓reduceIte] using ih ht
    · simp only [derivative, List.filterMap_cons, he, ↓reduceIte,
        toPolynomial, List.map_cons, IntegerPolynomial.derivative]
      rw [set_powers es j _ hl]
      congr 1
      exact ih ht

theorem monomial_ofFn {n : ℕ} (es : List ℕ) (x : Fin n → ℝ) (hlen : es.length = n) :
    monomial es (List.ofFn x) = ∏ j, x j ^ es[j.val]! := by
  induction n generalizing es with
  | zero =>
    have he : es = [] := List.eq_nil_of_length_eq_zero hlen
    subst es
    simp [monomial]
  | succ n ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hl : es.length = n := Nat.succ.inj hlen
      rw [List.ofFn_succ, monomial, Fin.prod_univ_succ]
      simp only [List.getElem!_cons_zero, Fin.val_zero]
      rw [ih es (fun j => x j.succ) hl]
      congr 1

theorem value_toPolynomial {n : ℕ} (p : Poly) (x : Fin n → ℝ)
    (hlen : ∀ t ∈ p, t.2.length = n) :
    value p (List.ofFn x) = IntegerPolynomial.value (toPolynomial n p) x := by
  unfold value IntegerPolynomial.value toPolynomial
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply, IntegerPolynomial.termValue]
  rw [monomial_ofFn t.2 x (hlen t ht)]

def integerMonomial : List ℕ → List ℤ → ℤ
  | [], _ => 1
  | e :: es, coordinates => match coordinates with
    | [] => 0
    | c :: cs => c^e * integerMonomial es cs

theorem power_entry (c : ℤ) (d e : ℕ) (he : e < d) :
    ((List.range d).map (fun k => c^k))[e]! = c^e := by
  apply List.getElem!_of_getElem?
  simp [List.getElem?_map, List.getElem?_range he]

theorem productPowers_powerTable (es : List ℕ) (C : List ℤ) (d : ℕ)
    (hlen : es.length = C.length) (he : ∀ e ∈ es, e < d) :
    productPowers es (powerTable C d) = integerMonomial es C := by
  induction es generalizing C with
  | nil => simp [productPowers, integerMonomial]
  | cons e es ih =>
    cases C with
    | nil => simp at hlen
    | cons c cs =>
      have hl : es.length = cs.length := Nat.succ.inj hlen
      have ht : ∀ e ∈ es, e < d := fun e hm => he e (by simp [hm])
      have hi := ih cs hl ht
      simp only [powerTable] at hi
      by_cases hz : e = 0
      · simpa only [powerTable, List.map_cons, productPowers, integerMonomial,
          hz, ↓reduceIte, pow_zero, one_mul] using hi
      · simp only [powerTable, List.map_cons, productPowers, integerMonomial, hz, ↓reduceIte]
        rw [hi, power_entry c d e (he e (by simp))]

theorem integerMonomial_scaled (es : List ℕ) (C : List ℤ) (S : ℤ)
    (hS : S ≠ 0) (hlen : es.length = C.length) :
    (integerMonomial es C : ℝ) = (S : ℝ)^es.sum *
      monomial es (C.map (fun (c : ℤ) => (c : ℝ)/(S : ℝ))) := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast hS
  induction es generalizing C with
  | nil => simp [integerMonomial, monomial]
  | cons e es ih =>
    cases C with
    | nil => simp at hlen
    | cons c cs =>
      have hl : es.length = cs.length := Nat.succ.inj hlen
      simp only [integerMonomial, monomial, List.map_cons, List.sum_cons,
        Int.cast_mul, Int.cast_pow, pow_add, div_pow]
      rw [ih cs hl]
      field_simp

theorem homogeneousTerm_sound (es : List ℕ) (C : List ℤ) (S : ℤ)
    (D d : ℕ) (hS : S ≠ 0) (hlen : es.length = C.length)
    (he : ∀ e ∈ es, e < d) (hdegree : es.sum ≤ D) :
    (homogeneousTerm 1 es (powerTable C d)
      ((List.range (D+1)).map (fun k => S^k)) D : ℝ) =
      (S : ℝ)^D * monomial es (C.map (fun (c : ℤ) => (c : ℝ)/(S : ℝ))) := by
  have hidx : D-es.sum < D+1 := by omega
  rw [homogeneousTerm, productPowers_powerTable es C d hlen he,
    power_entry S (D+1) (D-es.sum) hidx]
  simp only [one_mul, Int.cast_mul, Int.cast_pow]
  rw [integerMonomial_scaled es C S hS hlen]
  rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hdegree]

#print axioms productPowers_powerTable
#print axioms integerMonomial_scaled
#print axioms homogeneousTerm_sound

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

