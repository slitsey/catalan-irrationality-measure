/-
The product-difference argument is adapted from
TauCeti/Analysis/Normed/Ring/ProdSubProd.lean.
Copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0 license; see the project's LICENSE.
No Tau Ceti module is imported.
-/
module

public import CatalanCore.Uniform.Root.G239.Curve.Remainder

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open Finset

theorem prod_norm_bound {ι 𝕜 : Type*} [NormedField 𝕜]
    (s : Finset ι) (a : ι → 𝕜) (A : ι → ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (ha : ∀ i ∈ s, ‖a i‖ ≤ A i) :
    ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, norm_mul]
    exact mul_le_mul (ha i (mem_insert_self _ _))
      (ih (fun j hj => hA j (mem_insert_of_mem hj))
        (fun j hj => ha j (mem_insert_of_mem hj)))
      (norm_nonneg _) (hA i (mem_insert_self _ _))

/-- A coefficient bound controls one product on the whole box at once. -/
theorem prod_sub_bound {ι 𝕜 : Type*} [NormedField 𝕜]
    (s : Finset ι) (a b : ι → 𝕜) (A L : ι → ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hL : ∀ i ∈ s, 0 ≤ L i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A i) (hb : ∀ i ∈ s, ‖b i‖ ≤ A i)
    (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ L i * A i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤
      (∑ i ∈ s, L i) * ∏ i ∈ s, A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hAs : ∀ j ∈ s, 0 ≤ A j := fun j hj => hA j (mem_insert_of_mem hj)
    have hLs : ∀ j ∈ s, 0 ≤ L j := fun j hj => hL j (mem_insert_of_mem hj)
    have has : ∀ j ∈ s, ‖a j‖ ≤ A j := fun j hj => ha j (mem_insert_of_mem hj)
    have hbs : ∀ j ∈ s, ‖b j‖ ≤ A j := fun j hj => hb j (mem_insert_of_mem hj)
    have hds : ∀ j ∈ s, ‖a j - b j‖ ≤ L j * A j := fun j hj => hd j (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, sum_insert hi, prod_insert hi]
    calc
      _ = ‖a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) +
          (a i - b i) * ∏ j ∈ s, b j‖ := by congr 1; ring
      _ ≤ ‖a i‖ * ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ +
          ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ := by
        simpa only [norm_mul] using norm_add_le
          (a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j))
          ((a i - b i) * ∏ j ∈ s, b j)
      _ ≤ A i * ((∑ j ∈ s, L j) * ∏ j ∈ s, A j) +
          (L i * A i) * ∏ j ∈ s, A j := by
        exact add_le_add
          (mul_le_mul (ha i (mem_insert_self _ _)) (ih hAs hLs has hbs hds)
            (norm_nonneg _) (hA i (mem_insert_self _ _)))
          (mul_le_mul (hd i (mem_insert_self _ _)) (prod_norm_bound s b A hAs hbs)
            (norm_nonneg _) (mul_nonneg (hL i (mem_insert_self _ _)) (hA i (mem_insert_self _ _))))
      _ = _ := by ring

/-- Variation of a monomial is bounded by one weighted coefficient mass. -/
theorem monomial_sub_bound {n : ℕ} {𝕜 : Type*} [NormedField 𝕜]
    (e : Fin n → ℕ) (x c : Fin n → 𝕜) (R w : Fin n → ℝ) (δ : ℝ)
    (hR : ∀ i, 1 ≤ R i) (hw : ∀ i, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ R i) (hc : ∀ i, ‖c i‖ ≤ R i)
    (hd : ∀ i, ‖x i - c i‖ ≤ w i * δ) :
    ‖∏ i, x i ^ e i - ∏ i, c i ^ e i‖ ≤
      ((∑ i, (e i : ℝ) * w i) * ∏ i, R i ^ e i) * δ := by
  have hR0 : ∀ i, 0 ≤ R i := fun i => zero_le_one.trans (hR i)
  have hpow : ∀ i, ‖x i ^ e i - c i ^ e i‖ ≤
      ((e i : ℝ) * w i * δ) * R i ^ e i := by
    intro i
    have hRi := hR0 i
    have hwi := hw i
    cases he : e i with
    | zero => simp
    | succ k =>
      have hp := power_sub_bound (x i) (c i) (R i) k (hx i) (hc i)
      calc
        _ ≤ ((k + 1 : ℕ) : ℝ) * R i ^ k * (w i * δ) := by
          exact hp.trans (mul_le_mul_of_nonneg_left (hd i) (by positivity))
        _ ≤ ((k + 1 : ℕ) : ℝ) * R i ^ (k + 1) * (w i * δ) := by
          gcongr
          exact hR i
          exact Nat.le_succ k
        _ = _ := by ring
  have hp := prod_sub_bound Finset.univ (fun i => x i ^ e i) (fun i => c i ^ e i)
    (fun i => R i ^ e i) (fun i => (e i : ℝ) * w i * δ)
    (fun i _ => pow_nonneg (hR0 i) _)
    (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i)) hδ)
    (fun i _ => by rw [norm_pow]; gcongr; exact hx i)
    (fun i _ => by rw [norm_pow]; gcongr; exact hc i)
    (fun i _ => hpow i)
  calc
    _ ≤ (∑ i, (e i : ℝ) * w i * δ) * ∏ i, R i ^ e i := hp
    _ = _ := by rw [← Finset.sum_mul]; ring

#print axioms prod_norm_bound
#print axioms prod_sub_bound
#print axioms monomial_sub_bound

end CatalanCore.Uniform.Root.G239.Curve

