module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Polynomial Set
open scoped BigOperators Function

noncomputable section

/-- Distinct real roots on a marked interval or ray. -/
def realRootsIn (p : ℝ[X]) (s : Set ℝ) : Finset ℝ := by
  classical
  exact p.roots.toFinset.filter (· ∈ s)

theorem mem_realRootsIn {p : ℝ[X]} (hp : p ≠ 0) {s : Set ℝ} {x : ℝ} :
    x ∈ realRootsIn p s ↔ x ∈ s ∧ p.eval x = 0 := by
  classical
  rw [realRootsIn, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact and_comm

theorem realRootsIn_card_le_degree (p : ℝ[X]) (s : Set ℝ) :
    (realRootsIn p s).card ≤ p.natDegree := by
  classical
  unfold realRootsIn
  exact (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))

/-- Match an independent root-count upper bound against a finite set of witnessed roots. -/
theorem realRootsIn_eq_of_count {p : ℝ[X]} (hp : p ≠ 0) {s : Set ℝ} {points : Finset ℝ}
    (witness : ∀ x ∈ points, x ∈ s ∧ p.eval x = 0)
    (count : (realRootsIn p s).card ≤ points.card) :
    realRootsIn p s = points :=
  (Finset.eq_of_subset_of_card_le (fun x hx ↦ (mem_realRootsIn hp).2 (witness x hx)) count).symm

/-- A finite degree exhaustion also works for a completely specified multiplicity list. -/
theorem realRootMultiplicityList_eq_of_degree {p : ℝ[X]} {points : Multiset ℝ}
    (witness : ∀ x, points.count x ≤ p.rootMultiplicity x)
    (degree : p.natDegree ≤ points.card) :
    p.roots = points := by
  classical
  have h : points ≤ p.roots :=
    Multiset.le_iff_count.2 fun x ↦ by simpa only [Polynomial.count_roots] using witness x
  exact (Multiset.eq_of_le_of_card_le h ((Polynomial.card_roots' p).trans degree)).symm

/-- Strict sign changes give roots strictly inside ordered brackets. -/
theorem exists_bracketed_real_root (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (change : p.eval a * p.eval b < 0) :
    ∃ x ∈ Ioo a b, p.eval x = 0 := by
  have hcont : ContinuousOn (fun x ↦ p.eval x) (Icc a b) := p.continuous.continuousOn
  have hsign := mul_neg_iff.mp change
  obtain ⟨x, hx, hzero⟩ : ∃ x ∈ Icc a b, p.eval x = 0 := by
    rcases hsign with h | h
    · exact intermediate_value_Icc' hab.le hcont ⟨h.2.le, h.1.le⟩
    · exact intermediate_value_Icc hab.le hcont ⟨h.1.le, h.2.le⟩
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, hzero⟩
  · rintro rfl
    simp [hzero] at change
  · rintro rfl
    simp [hzero] at change

/-- A sign change per disjoint bracket exhausts a root-count budget. This applies to
a Sturm upper bound on one interval or to the global polynomial degree bound. -/
theorem realRootsIn_eq_of_brackets {p : ℝ[X]} (hp : p ≠ 0) {s : Set ℝ} {n : ℕ}
    (lower upper : Fin n → ℝ)
    (ordered : ∀ i, lower i < upper i)
    (separated : Pairwise (Disjoint on fun i ↦ Ioo (lower i) (upper i)))
    (inside : ∀ i, Ioo (lower i) (upper i) ⊆ s)
    (changes : ∀ i, p.eval (lower i) * p.eval (upper i) < 0)
    (count : (realRootsIn p s).card ≤ n) :
    ∃ root : Fin n → ℝ, (∀ i, root i ∈ Ioo (lower i) (upper i)) ∧
      Function.Injective root ∧ realRootsIn p s = Finset.univ.image root := by
  classical
  choose root hmem hz using fun i ↦ exists_bracketed_real_root p (ordered i) (changes i)
  have hinj : Function.Injective root := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (separated hne) (hmem i) (heq ▸ hmem j)
  refine ⟨root, hmem, hinj, realRootsIn_eq_of_count hp ?_ ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨inside i (hmem i), hz i⟩
  · simpa [Finset.card_image_of_injective _ hinj] using count

/-- An exact factorization into linear factors and strictly positive square shifts
lists every real zero, regardless of repeated factors and nonreal roots. -/
theorem eval_eq_zero_iff_of_factorization {p : ℝ[X]} {c : ℝ} (hc : c ≠ 0)
    {n m : ℕ} (roots : Fin n → ℝ) (shift : Fin m → ℝ) (q : Fin m → ℝ[X])
    (hshift : ∀ i, 0 < shift i)
    (factor : p = C c * (∏ i, (X - C (roots i))) *
      ∏ j, (C (shift j) + (q j) ^ 2)) (x : ℝ) :
    p.eval x = 0 ↔ ∃ i, x = roots i := by
  classical
  rw [factor, eval_mul, eval_mul, eval_C, eval_prod, eval_prod]
  have hpositive : (∏ j, eval x (C (shift j) + q j ^ 2)) ≠ 0 := by
    refine (Finset.prod_pos fun j _ ↦ ?_).ne'
    simpa only [eval_add, eval_C, eval_pow] using add_pos_of_pos_of_nonneg (hshift j)
      (sq_nonneg (eval x (q j)))
  rw [mul_eq_zero, or_iff_left hpositive, mul_eq_zero, or_iff_right hc]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

end

end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.mem_realRootsIn
#print axioms CatalanCore.Uniform.Decay.CurveSign.realRootsIn_eq_of_brackets
#print axioms CatalanCore.Uniform.Decay.CurveSign.realRootMultiplicityList_eq_of_degree
#print axioms CatalanCore.Uniform.Decay.CurveSign.eval_eq_zero_iff_of_factorization
