module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Compile

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

private theorem rational_gaussian (a b : ℚ) :
    GaussianInt.toComplex (⟨a.num*b.den,b.num*a.den⟩ : GaussianInt) /
      ((a.den*b.den : ℕ) : ℂ) = (a : ℂ)+(b : ℂ)*Complex.I := by
  have ha : (a.den : ℂ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den : ℂ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  simp only [GaussianInt.toComplex_def', Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [Rat.cast_def a, Rat.cast_def b]
  field_simp [ha,hb]
  <;> ring

 theorem specializeTerm_positive {n : ℕ} (xd : Fin n → ℚ) (m : Term n) :
    0 < (specializeTerm xd m).denominator := by
  unfold specializeTerm
  exact Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)

 theorem specializeTerm_value {n : ℕ} (xd : Fin n → ℚ) (m : Term n) :
    GaussianInt.toComplex (specializeTerm xd m).numerator /
      ((specializeTerm xd m).denominator : ℂ) =
      ((m.a : ℂ)+(m.b : ℂ)*Complex.I) * ∏ k, (xd k : ℂ)^m.e k := by
  unfold specializeTerm
  rw [rational_gaussian]
  simp only [EvaluatorSparse.parameterProduct_eq]
  push_cast
  ring

private theorem denominator_mem_dvd (raw : List RationalTerm) (m : RationalTerm) (hm : m ∈ raw) :
    m.denominator ∣ (raw.map RationalTerm.denominator).prod := by
  induction raw with
  | nil => simp at hm
  | cons a raw ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hm) _

private theorem denominator_product_positive (raw : List RationalTerm)
    (h : ∀ m ∈ raw, 0 < m.denominator) :
    0 < (raw.map RationalTerm.denominator).prod := by
  induction raw with
  | nil => simp
  | cons a raw ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih (fun m hm => h m (by simp [hm])))

 theorem specializePolynomial_positive {n : ℕ} (xd : Fin n → ℚ) (p : List (Term n)) :
    0 < (specializePolynomial xd p).denominator := by
  apply denominator_product_positive
  intro m hm
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hm
  exact specializeTerm_positive xd m

private theorem maxFold_seed (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih => exact (le_max_left a i).trans (ih _)

private theorem maxFold_member (xs : List ℕ) (a i : ℕ) (hi : i ∈ xs) : i ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (le_max_right a i).trans (maxFold_seed xs _)
    · exact ih (max a j) hi

 theorem specializePolynomial_degrees {n : ℕ} (xd : Fin n → ℚ) (p : List (Term n))
    (m : IntegerTerm) (hm : m ∈ (specializePolynomial xd p).terms) :
    m.tDegree ≤ (specializePolynomial xd p).tDegree ∧
      m.yDegree ≤ (specializePolynomial xd p).yDegree := by
  constructor
  · exact maxFold_member _ _ _ (List.mem_map.mpr ⟨m,hm,rfl⟩)
  · exact maxFold_member _ _ _ (List.mem_map.mpr ⟨m,hm,rfl⟩)

end CatalanCore.Uniform.Decay.Machine.Fast.Packing


