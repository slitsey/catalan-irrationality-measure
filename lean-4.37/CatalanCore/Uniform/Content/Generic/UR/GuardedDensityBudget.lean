module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompact
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityTrace
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityPartition

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR
namespace GuardedDensity

/-- A single compact bound for a fixed finite family of bounded functions. -/
theorem finite_uniform_bound {α : Type} (xs : List α) (f : α → ℝ → ℝ) (b X : ℝ)
    (h : ∀ i ∈ xs, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, b ≤ x → x ≤ X → f i x ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ xs, ∀ x : ℝ, b ≤ x → x ≤ X → f i x ≤ C := by
  induction xs with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons i xs ih =>
      obtain ⟨A, hA, ha⟩ := h i (by simp)
      obtain ⟨B, hB, hb⟩ := ih (fun j hj => h j (by simp [hj]))
      refine ⟨Max.max A B, hA.trans (le_max_left _ _), ?_⟩
      intro j hj x hbx hxX
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (ha x hbx hxX).trans (le_max_left _ _)
      · exact (hb j hj x hbx hxX).trans (le_max_right _ _)

theorem sum_le_length_mul {α : Type} (xs : List α) (f : α → ℝ) (M : ℝ)
    (h : ∀ i ∈ xs, f i ≤ M) : (xs.map f).sum ≤ (xs.length : ℝ) * M := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
      have hi := h i (by simp)
      have ht := ih (fun j hj => h j (by simp [hj]))
      calc
        _ = f i + (xs.map f).sum := rfl
        _ ≤ M + (xs.length : ℝ) * M := add_le_add hi ht
        _ = ((i :: xs).length : ℝ) * M := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem indices_length_bound (lo hi : ℤ) (K : ℕ) (hlo : -(K : ℤ) ≤ lo) (hhi : hi ≤ K) :
    ((GExpr.indices lo hi).length : ℝ) ≤ 2 * (K : ℝ) + 1 := by
  have h : (hi + 1 - lo).toNat ≤ 2 * K + 1 := by omega
  simpa only [GExpr.indices, List.length_map, List.length_range, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using (Nat.cast_le.mpr h :
      ((hi + 1 - lo).toNat : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ))

theorem IExpr.interval_bound (lo hi : IExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ K : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X →
      -(K : ℤ) ≤ lo.cont env x ∧ hi.cont env x ≤ K := by
  obtain ⟨A, hA⟩ := lo.exists_compact_bound env b X hb
  obtain ⟨B, hB⟩ := hi.exists_compact_bound env b X hb
  refine ⟨Max.max A B, ?_⟩
  intro x hbx hxX
  have hlo : -(A : ℤ) ≤ lo.cont env x := by exact_mod_cast (abs_le.mp (hA x hbx hxX)).1
  have hhi : hi.cont env x ≤ (B : ℤ) := by exact_mod_cast (abs_le.mp (hB x hbx hxX)).2
  have hKA : (A : ℤ) ≤ (Max.max A B : ℕ) := by exact_mod_cast le_max_left A B
  have hKB : (B : ℤ) ≤ (Max.max A B : ℕ) := by exact_mod_cast le_max_right A B
  exact ⟨by omega, by omega⟩

end GuardedDensity

open GuardedDensity

/-- The structural endpoint-error budget is uniformly bounded on every positive compact interval.
This is proved from the full syntax, including both choices and all finitely active bound indices. -/
theorem GExpr.exists_budget_bound (E : GExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, b ≤ x → x ≤ X → E.errorBudget env x ≤ C := by
  induction E generalizing env with
  | affine a c offset => exact ⟨|(offset.eval env : ℝ)|, abs_nonneg _, by intros; exact le_rfl⟩
  | integer a => exact ⟨0, le_rfl, by intros; exact le_rfl⟩
  | add a c iha ihc =>
      obtain ⟨A, hA, ha⟩ := iha env
      obtain ⟨B, hB, hc⟩ := ihc env
      exact ⟨A + B, add_nonneg hA hB, fun x hbx hxX => add_le_add (ha x hbx hxX) (hc x hbx hxX)⟩
  | scale c a ih =>
      obtain ⟨A, hA, ha⟩ := ih env
      exact ⟨|(c : ℝ)| * A, mul_nonneg (abs_nonneg _) hA,
        fun x hbx hxX => mul_le_mul_of_nonneg_left (ha x hbx hxX) (abs_nonneg _)⟩
  | indexScale c a ih =>
      obtain ⟨A, hA, ha⟩ := ih env
      exact ⟨|(c.eval env : ℝ)| * A, mul_nonneg (abs_nonneg _) hA,
        fun x hbx hxX => mul_le_mul_of_nonneg_left (ha x hbx hxX) (abs_nonneg _)⟩
  | choose g a c iha ihc =>
      obtain ⟨A, hA, ha⟩ := iha env
      obtain ⟨B, hB, hc⟩ := ihc env
      exact ⟨Max.max A B, hA.trans (le_max_left _ _),
        fun x hbx hxX => max_le_max (ha x hbx hxX) (hc x hbx hxX)⟩
  | min a c iha ihc =>
      obtain ⟨A, hA, ha⟩ := iha env
      obtain ⟨B, hB, hc⟩ := ihc env
      exact ⟨Max.max A B, hA.trans (le_max_left _ _),
        fun x hbx hxX => max_le_max (ha x hbx hxX) (hc x hbx hxX)⟩
  | max a c iha ihc =>
      obtain ⟨A, hA, ha⟩ := iha env
      obtain ⟨B, hB, hc⟩ := ihc env
      exact ⟨Max.max A B, hA.trans (le_max_left _ _),
        fun x hbx hxX => max_le_max (ha x hbx hxX) (hc x hbx hxX)⟩
  | sum lo hi body ih =>
      obtain ⟨K, hK⟩ := IExpr.interval_bound lo hi env b X hb
      let is := GExpr.indices (-(K : ℤ)) K
      obtain ⟨M, hM, hm⟩ := finite_uniform_bound is
        (fun i x => body.errorBudget (i :: env) x) b X (fun i _ => ih (i :: env))
      refine ⟨(2 * (K : ℝ) + 1) * M, mul_nonneg (by positivity) hM, ?_⟩
      intro x hbx hxX
      obtain ⟨hlo, hhi⟩ := hK x hbx hxX
      have hsub : ∀ i ∈ GExpr.indices (lo.cont env x) (hi.cont env x), i ∈ is := by
        intro i hi'
        have hib := (mem_indices_iff _ _ _).mp hi'
        exact (mem_indices_iff _ _ _).mpr ⟨by omega, by omega⟩
      exact (sum_le_length_mul _ (fun i => body.errorBudget (i :: env) x) M
        (fun i hi' => hm i (hsub i hi') x hbx hxX)).trans
          (mul_le_mul_of_nonneg_right (indices_length_bound _ _ K hlo hhi) hM)
  | labels order body ih =>
      obtain ⟨M, hM, hm⟩ := finite_uniform_bound order
        (fun i x => body.errorBudget (i :: env) x) b X (fun i _ => ih (i :: env))
      exact ⟨(order.length : ℝ) * M, mul_nonneg (Nat.cast_nonneg _) hM,
        fun x hbx hxX => sum_le_length_mul order _ M (fun i hi => hm i hi x hbx hxX)⟩
  | residue a => exact ⟨|(a.offset.eval env : ℝ)|, abs_nonneg _, by intros; exact le_rfl⟩

#print axioms GExpr.exists_budget_bound

end CatalanCore.Uniform.Content.Generic.UR
