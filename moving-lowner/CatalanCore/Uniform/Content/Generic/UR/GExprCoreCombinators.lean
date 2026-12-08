module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompact

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity

/-- The guard data needed by the generic well-formedness constructors. -/
structure GGuardCore (g : Guard) (X : ℚ) : Prop where
  ties : g.ZeroTies []
  compact : ∀ b : ℝ, 0 < b → ∃ B : ℕ, ∀ K ≥ B, ∀ x : ℝ,
    b ≤ x → x ≤ (X : ℝ) → g.FloorBound K [] x

/-- Compact floor bounds, stable ties, and a continuum bound for an expression. -/
structure GExprCore (E : GExpr) (X : ℚ) : Prop where
  ties : E.ZeroTies X []
  compact : ∀ b : ℝ, 0 < b → ∃ B : ℕ, ∀ K ≥ B, ∀ x : ℝ,
    b ≤ x → x ≤ (X : ℝ) → E.FloorBound K [] x
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → |E.cont x| ≤ C

theorem GGuardCore.and {a b : Guard} {X : ℚ}
    (ha : GGuardCore a X) (hb : GGuardCore b X) :
    GGuardCore (.and a b) X := by
  refine ⟨⟨ha.ties, hb.ties⟩, ?_⟩
  intro t ht
  obtain ⟨A, hA⟩ := ha.compact t ht
  obtain ⟨B, hB⟩ := hb.compact t ht
  exact ⟨max A B, fun K hK x h₁ h₂ =>
    ⟨hA K ((le_max_left _ _).trans hK) x h₁ h₂, hB K ((le_max_right _ _).trans hK) x h₁ h₂⟩⟩

namespace GExprCore

theorem affine (X : ℚ) (hX : 0 < X) (intercept slope : ℚ) :
    GExprCore (.affine ⟨intercept, .constant 1⟩ ⟨slope, .constant 1⟩) X := by
  refine ⟨trivial, fun _ _ => ⟨0, fun _ _ _ _ _ => trivial⟩,
    |(intercept : ℝ)| + |(slope : ℝ)| * (X : ℝ), by positivity, ?_⟩
  intro x hx hxX
  change |((⟨intercept, .constant 1⟩ : Coeff).eval [] : ℝ) +
    ((⟨slope, .constant 1⟩ : Coeff).eval [] : ℝ) * x| ≤ _
  simp only [Coeff.eval, ICoeff.eval, Int.cast_one, mul_one]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_pos hx]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxX (abs_nonneg _)))

theorem zero (X : ℚ) (hX : 0 < X) : GExprCore (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩) X :=
  affine X hX 0 0

theorem add {A B : GExpr} {X : ℚ}
    (hA : GExprCore A X) (hB : GExprCore B X) :
    GExprCore (.add A B) X := by
  refine ⟨⟨hA.ties, hB.ties⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha⟩ := hA.compact t ht
    obtain ⟨b, hb⟩ := hB.compact t ht
    exact ⟨Max.max a b, fun K hK x h₁ h₂ =>
      ⟨ha K ((le_max_left _ _).trans hK) x h₁ h₂, hb K ((le_max_right _ _).trans hK) x h₁ h₂⟩⟩
  · obtain ⟨a, ha, hbA⟩ := hA.bound
    obtain ⟨b, hb, hbB⟩ := hB.bound
    exact ⟨a + b, add_nonneg ha hb, fun x h₁ h₂ =>
      (abs_add_le _ _).trans (add_le_add (hbA x h₁ h₂) (hbB x h₁ h₂))⟩

theorem max {A B : GExpr} {X : ℚ}
    (hA : GExprCore A X) (hB : GExprCore B X) :
    GExprCore (.max A B) X := by
  refine ⟨⟨hA.ties, hB.ties⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha⟩ := hA.compact t ht
    obtain ⟨b, hb⟩ := hB.compact t ht
    exact ⟨Max.max a b, fun K hK x h₁ h₂ =>
      ⟨ha K ((le_max_left _ _).trans hK) x h₁ h₂, hb K ((le_max_right _ _).trans hK) x h₁ h₂⟩⟩
  · obtain ⟨a, ha, hbA⟩ := hA.bound
    obtain ⟨b, hb, hbB⟩ := hB.bound
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun x h₁ h₂ => ?_⟩
    change |Max.max (A.cont x) (B.cont x)| ≤ _
    rcases le_total (A.cont x) (B.cont x) with h | h
    · rw [max_eq_right h]
      exact (hbB x h₁ h₂).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (hbA x h₁ h₂).trans (le_max_left _ _)

theorem choose {g : Guard} {A B : GExpr} {X : ℚ}
    (hg : GGuardCore g X) (hA : GExprCore A X) (hB : GExprCore B X) :
    GExprCore (.choose g A B) X := by
  classical
  refine ⟨⟨Or.inl hg.ties, hA.ties, hB.ties⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha⟩ := hA.compact t ht
    obtain ⟨b, hb⟩ := hB.compact t ht
    obtain ⟨c, hc⟩ := hg.compact t ht
    refine ⟨Max.max c (Max.max a b), fun K hK x h₁ h₂ => ⟨hc K ((le_max_left _ _).trans hK) x h₁ h₂, ?_⟩⟩
    split
    · exact ha K ((le_max_left _ _).trans ((le_max_right _ _).trans hK)) x h₁ h₂
    · exact hb K ((le_max_right _ _).trans ((le_max_right _ _).trans hK)) x h₁ h₂
  · obtain ⟨a, ha, hbA⟩ := hA.bound
    obtain ⟨b, hb, hbB⟩ := hB.bound
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun x h₁ h₂ => ?_⟩
    change |(if g.cont [] x then A.cont x else B.cont x)| ≤ _
    split
    · exact (hbA x h₁ h₂).trans (le_max_left _ _)
    · exact (hbB x h₁ h₂).trans (le_max_right _ _)

theorem sum (X : ℚ) (hX : 0 < X) (xs : List GExpr)
    (h : ∀ e ∈ xs, GExprCore e X) :
    GExprCore (xs.foldr GExpr.add (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩)) X := by
  induction xs with
  | nil => exact zero X hX
  | cons e xs ih =>
    exact add (h e List.mem_cons_self) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem scale (c : ℚ) {E : GExpr} {X : ℚ} (h : GExprCore E X) :
    GExprCore (.scale c E) X := by
  refine ⟨h.ties, h.compact, ?_⟩
  obtain ⟨B, hB, hBound⟩ := h.bound
  refine ⟨|(c : ℝ)| * B, mul_nonneg (abs_nonneg _) hB, fun x hx hxX => ?_⟩
  change |(c : ℝ) * E.cont x| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hBound x hx hxX) (abs_nonneg _)

/-- For exactly scaled expressions the continuum bound also controls the
discrete interpretation, giving the complete generic well-formedness core. -/
noncomputable def toWFCore {E : GExpr} {X : ℚ} (h : GExprCore E X) (hX : 0 < X)
    (hScale : ∀ n p : ℕ, 0 < n → 0 < p → E.disc n p = (n : ℝ) * E.cont ((p : ℝ) / n)) :
    E.WFCore X := by
  let C : ℝ := Classical.choose h.bound
  have hC := Classical.choose_spec h.bound
  refine ⟨hX, ?_, h.ties, ⟨C, C, hC.1, hC.1, hC.2, ?_⟩⟩
  · intro b hb
    obtain ⟨K, hK⟩ := h.compact b hb
    exact ⟨K, hK K le_rfl⟩
  · intro n p hn hp hw
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hW : (p : ℝ) / n ≤ (X : ℝ) := (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hw)
    rw [hScale n p hn hp, abs_mul, abs_of_pos hnR]
    exact (mul_le_mul_of_nonneg_left (hC.2 _ (div_pos hpR hnR) hW) hnR.le).trans_eq (mul_comm _ _)

end GExprCore

#print axioms GGuardCore.and
#print axioms GExprCore.sum
#print axioms GExprCore.scale
#print axioms GExprCore.max
#print axioms GExprCore.choose
#print axioms GExprCore.toWFCore

end CatalanCore.Uniform.Content.Generic.UR
