module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffinePolynomialSound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.AffinePolynomial

theorem product_meaning (D : ℕ) (es : List ℕ) (table : List (List Poly)) (xs : List ℝ)
    (θ : ℝ) (ht : List.Forall₂ (fun row x => ∀ e≤D,value row[e]! θ=x^e) table xs)
    (hlen : es.length=xs.length) (he : ∀ e∈es,e≤D) :
    value (product es table) θ=ListPolynomial.monomial es xs := by
  induction es generalizing table xs with
  | nil => simp [product,value,ListPolynomial.monomial]
  | cons e es ih =>
    cases ht with
    | nil => simp at hlen
    | @cons row x table xs hrow htail =>
      have hl : es.length=xs.length := Nat.succ.inj hlen
      have he' : ∀ k∈es,k≤D := fun k hk => he k (by simp [hk])
      have hi := ih table xs htail hl he'
      by_cases hz : e=0
      · simpa [product,ListPolynomial.monomial,hz] using hi
      · simp only [product,hz,↓reduceIte,ListPolynomial.monomial,value_mul]
        rw [hrow e (he e (by simp)),hi]

theorem powers_meaning (coords : List Poly) (D : ℕ) (θ : ℝ) :
    List.Forall₂ (fun row x => ∀ e≤D,value row[e]! θ=x^e)
      (coords.map (fun p => powers p (D+1) [1])) (coords.map (fun p => value p θ)) := by
  induction coords with
  | nil => exact .nil
  | cons p coords ih =>
    apply List.Forall₂.cons _ ih
    intro e he
    simpa [value] using value_powers p [1] (D+1) e θ (by omega)

theorem integerPowers_entry (a v : ℤ) (n k : ℕ) (hk : k<n) :
    (integerPowers a n v)[k]! =a^k*v := by
  induction n generalizing k v with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [integerPowers]
    | succ k =>
      rw [integerPowers,List.getElem!_cons_succ,ih (a*v) k (by omega),pow_succ]
      ring

theorem monomial_scaled_values (es : List ℕ) (xs : List ℝ) (B : ℝ) (hB : B≠0)
    (hlen : es.length=xs.length) :
    ListPolynomial.monomial es xs = B^es.sum*ListPolynomial.monomial es (xs.map (fun x => x/B)) := by
  induction es generalizing xs with
  | nil => simp [ListPolynomial.monomial]
  | cons e es ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hl : es.length=xs.length := Nat.succ.inj hlen
      simp only [ListPolynomial.monomial,List.map_cons,List.sum_cons,pow_add,div_pow]
      rw [ih xs hl]
      field_simp

theorem substitute_meaning (D : ℕ) (B : ℤ) (coords : List Poly) (p : ListPolynomial.Poly)
    (θ : ℝ) (hB : B≠0) (hlen : ∀ t∈p,t.2.length=coords.length)
    (hdegree : ∀ t∈p,t.2.sum≤D) :
    value (substitute D (coords.map (fun q => powers q (D+1) [1]))
      (integerPowers B (D+1) 1) p) θ =
    (B : ℝ)^D*ListPolynomial.value p (coords.map (fun q => value q θ/(B : ℝ))) := by
  have hb : (B : ℝ)≠0 := by exact_mod_cast hB
  induction p with
  | nil => simp [substitute,value,ListPolynomial.value]
  | cons t p ih =>
    obtain ⟨a,es⟩ := t
    have hl := hlen (a,es) (by simp)
    have hd := hdegree (a,es) (by simp)
    have hei : ∀ e∈es,e≤D := fun e he => (List.le_sum_of_mem he).trans hd
    have hpt : ∀ t∈p,t.2.length=coords.length := fun t ht => hlen t (by simp [ht])
    have hpd : ∀ t∈p,t.2.sum≤D := fun t ht => hdegree t (by simp [ht])
    rw [substitute,value_add,value_scale,ih hpt hpd]
    rw [product_meaning D es _ (coords.map (fun q => value q θ)) θ (powers_meaning coords D θ)
      (by simpa using hl) hei]
    rw [integerPowers_entry B 1 (D+1) (D-es.sum) (by omega)]
    simp only [mul_one,Int.cast_mul,Int.cast_pow]
    rw [monomial_scaled_values es (coords.map (fun q => value q θ)) (B : ℝ) hb (by simpa using hl)]
    have hp : (B : ℝ)^(D-es.sum)*(B : ℝ)^es.sum=(B : ℝ)^D := by
      rw [←pow_add,Nat.sub_add_cancel hd]
    simp only [ListPolynomial.value,List.map_cons,List.sum_cons,List.map_map,Function.comp_apply]
    simp only [Function.comp_def]
    linear_combination (a : ℝ)*ListPolynomial.monomial es (coords.map (fun q => value q θ/(B : ℝ)))*hp

#print axioms substitute_meaning
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.AffinePolynomial
