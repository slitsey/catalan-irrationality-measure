module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux
open Filter Topology

noncomputable def asPolynomial {n : ℕ} (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ) : Polynomial ℂ :=
  (p.map fun m => Polynomial.C (((m.a : ℂ) + m.b * Complex.I) *
    (∏ k, (x k : ℂ) ^ m.e k) * (t : ℂ) ^ m.i) * Polynomial.X ^ m.j).sum

 theorem asPolynomial_eval {n : ℕ} (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (z : ℂ) :
    (asPolynomial p x t).eval z = polyVal p x t z := by
  induction p with
  | nil => simp [asPolynomial, polyVal]
  | cons m p ih =>
    simp only [asPolynomial, List.map_cons, List.sum_cons, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, polyVal] at ih ⊢
    rw [ih]

 theorem polyVal_continuous {n : ℕ} (p : List (Term n)) :
    Continuous (fun u : (Fin n → ℝ) × ℝ × ℂ => polyVal p u.1 u.2.1 u.2.2) := by
  induction p with
  | nil => simpa [polyVal] using (continuous_const : Continuous (fun _ : (Fin n → ℝ) × ℝ × ℂ => (0 : ℂ)))
  | cons m p ih =>
    change Continuous (fun u : (Fin n → ℝ) × ℝ × ℂ =>
      ((m.a : ℂ) + m.b * Complex.I) * (∏ k, (u.1 k : ℂ) ^ m.e k) *
        (u.2.1 : ℂ) ^ m.i * u.2.2 ^ m.j + polyVal p u.1 u.2.1 u.2.2)
    exact (by fun_prop : Continuous (fun u : (Fin n → ℝ) × ℝ × ℂ =>
      ((m.a : ℂ) + m.b * Complex.I) * (∏ k, (u.1 k : ℂ) ^ m.e k) *
        (u.2.1 : ℂ) ^ m.i * u.2.2 ^ m.j)).add ih

 theorem absVal_continuous {n : ℕ} (p : List (Term n)) :
    Continuous (fun u : (Fin n → ℝ) × ℝ × ℝ => absVal p u.1 u.2.1 u.2.2) := by
  induction p with
  | nil => simpa [absVal] using (continuous_const : Continuous (fun _ : (Fin n → ℝ) × ℝ × ℝ => (0 : ℝ)))
  | cons m p ih =>
    change Continuous (fun u : (Fin n → ℝ) × ℝ × ℝ =>
      (|(m.a : ℝ)| + |(m.b : ℝ)|) * (∏ k, u.1 k ^ m.e k) *
        u.2.1 ^ m.i * u.2.2 ^ m.j + absVal p u.1 u.2.1 u.2.2)
    exact (by fun_prop : Continuous (fun u : (Fin n → ℝ) × ℝ × ℝ =>
      (|(m.a : ℝ)| + |(m.b : ℝ)|) * (∏ k, u.1 k ^ m.e k) *
        u.2.1 ^ m.i * u.2.2 ^ m.j)).add ih

 theorem toC_inv (z : Gaussian) : toC (inv z) = (toC z)⁻¹ := by
  apply Complex.ext <;> simp [toC, inv, sq, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_two]

private theorem finite_positive_gap {α : Type*} (s : Finset α) (f : α → ℝ) (b : ℝ)
    (h : ∀ z ∈ s, b < f z) : ∃ δ > (0 : ℝ), ∀ z ∈ s, b + δ < f z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hs⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    have ha' : b < f a := h a (Finset.mem_insert_self a s)
    refine ⟨min δ ((f a - b) / 2), lt_min hδ (by linarith), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have hm := min_le_right δ ((f z - b) / 2)
      linarith
    · have hm := min_le_left δ ((f a - b) / 2)
      linarith [hs z hz]

 theorem branch_root_gap {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : A.IsBranch x y) : ∃ Δ > (0 : ℝ), ∀ z : ℂ,
      polyVal A.P x (1 / 2) z = 0 → z ≠ y (1 / 2) →
      ‖y (1 / 2) - toC A.y₀‖ + 3 * Δ < ‖z - toC A.y₀‖ := by
  classical
  let f := asPolynomial A.P x (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hd : deriv (polyVal A.P x (1 / 2)) (y (1 / 2)) ≠ 0 := (hy.2.1 _ hhalf).2.1
  have hf : f ≠ 0 := by
    intro he
    have hfun : polyVal A.P x (1 / 2) = fun _ => (0 : ℂ) := by
      funext z
      rw [← asPolynomial_eval]
      change f.eval z = 0
      rw [he, Polynomial.eval_zero]
    simp only [hfun, deriv_const] at hd
    exact hd rfl
  let s := f.roots.toFinset.erase (y (1 / 2))
  have hnear : ∀ z ∈ s, ‖y (1 / 2) - toC A.y₀‖ < ‖z - toC A.y₀‖ := by
    intro z hz
    obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
    have hroot : polyVal A.P x (1 / 2) z = 0 := by
      rw [← asPolynomial_eval]
      exact (Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp hz)
    simpa only [dist_eq_norm, toC] using hy.2.2 z hroot hne
  obtain ⟨δ, hδ, hgap⟩ := finite_positive_gap s (fun z => ‖z - toC A.y₀‖)
    ‖y (1 / 2) - toC A.y₀‖ hnear
  refine ⟨δ / 4, by positivity, ?_⟩
  intro z hz hne
  have hz' : z ∈ s := by
    apply Finset.mem_erase.mpr
    refine ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr ?_)⟩
    change (asPolynomial A.P x (1 / 2)).eval z = 0
    rwa [asPolynomial_eval]
  linarith [hgap z hz']

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
