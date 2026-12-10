module

public import CatalanCore.Uniform.Content.Generic.UR.GExprCoreCombinators

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity Filter

/-- `GExprCore` at an arbitrary frozen environment (for bound-index bodies). -/
structure GExprCoreAt (E : GExpr) (X : ℚ) (env : List ℤ) : Prop where
  ties : E.ZeroTies X env
  compact : ∀ b : ℝ, 0 < b → ∃ B : ℕ, ∀ K ≥ B, ∀ x : ℝ,
    b ≤ x → x ≤ (X : ℝ) → E.FloorBound K env x
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → |E.contAt env x| ≤ C

namespace GExprCore

/-- A real with `|y| ≤ M` has floor in `[-K, K]` once `M + 1 ≤ K`. -/
theorem floor_bd (y M : ℝ) (hy : |y| ≤ M) (K : ℕ) (hK : M + 1 ≤ (K : ℝ)) :
    -(K : ℤ) ≤ ⌊y⌋ ∧ ⌊y⌋ ≤ (K : ℤ) := by
  have h1 : y ≤ M := (le_abs_self y).trans hy
  have h2 : -M ≤ y := by have := neg_abs_le y; linarith
  constructor
  · have := Int.sub_one_lt_floor y
    have h3 : -(K : ℝ) < (⌊y⌋ : ℝ) := by linarith
    exact_mod_cast h3.le
  · have := Int.floor_le y
    have h3 : (⌊y⌋ : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast h3

theorem affine_abs_le (f : Affine) (env : List ℤ) (x R : ℝ)
    (hx : |(match f.coord with | .physical => x | .reciprocal => x⁻¹)| ≤ R) :
    |f.cont env x| ≤ |(f.intercept.eval env : ℝ)| + |(f.slope.eval env : ℝ)| * R := by
  unfold Affine.cont
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- On a compact window `[b, X]` an affine floor is bounded. -/
theorem floor_compact (f : Affine) (env : List ℤ) {X : ℚ} {b : ℝ} (hb : 0 < b) :
    ∃ B : ℕ, ∀ K ≥ B, ∀ x : ℝ, b ≤ x → x ≤ (X : ℝ) →
      -(K : ℤ) ≤ ⌊f.cont env x⌋ ∧ ⌊f.cont env x⌋ ≤ (K : ℤ) := by
  refine ⟨⌈|(f.intercept.eval env : ℝ)| + |(f.slope.eval env : ℝ)| * ((X : ℝ) + b⁻¹) + 1⌉₊,
    fun K hK x h₁ h₂ => floor_bd _ (|(f.intercept.eval env : ℝ)| + |(f.slope.eval env : ℝ)| * ((X : ℝ) + b⁻¹)) ?_ K ?_⟩
  · apply affine_abs_le
    have hx0 : 0 < x := lt_of_lt_of_le hb h₁
    have hinv : x⁻¹ ≤ b⁻¹ := inv_anti₀ hb h₁
    have hinv0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    have hb0 : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
    have hX0 : 0 ≤ (X : ℝ) := hx0.le.trans h₂
    cases f.coord
    · simp only [abs_of_pos hx0]; linarith
    · simp only [abs_of_nonneg hinv0]; linarith
  · exact (Nat.le_ceil _).trans (by exact_mod_cast hK)

theorem min {A B : GExpr} {X : ℚ}
    (hA : GExprCore A X) (hB : GExprCore B X) :
    GExprCore (.min A B) X := by
  refine ⟨⟨hA.ties, hB.ties⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha⟩ := hA.compact t ht
    obtain ⟨b, hb⟩ := hB.compact t ht
    exact ⟨Max.max a b, fun K hK x h₁ h₂ =>
      ⟨ha K ((le_max_left _ _).trans hK) x h₁ h₂, hb K ((le_max_right _ _).trans hK) x h₁ h₂⟩⟩
  · obtain ⟨a, ha, hbA⟩ := hA.bound
    obtain ⟨b, hb, hbB⟩ := hB.bound
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun x h₁ h₂ => ?_⟩
    change |Min.min (A.cont x) (B.cont x)| ≤ _
    rcases le_total (A.cont x) (B.cont x) with h | h
    · rw [min_eq_left h]
      exact (hbA x h₁ h₂).trans (le_max_left _ _)
    · rw [min_eq_right h]
      exact (hbB x h₁ h₂).trans (le_max_right _ _)

theorem residue {X : ℚ} (hX : 0 < X) (a : ReciprocalAffine) (htie : a.toAffine.FloorTie []) :
    GExprCore (.residue a) X := by
  refine ⟨htie, ?_, (X : ℝ), (Rat.cast_pos.mpr hX).le, ?_⟩
  · intro b hb
    obtain ⟨B, hB⟩ := floor_compact a.toAffine [] (X := X) hb
    exact ⟨B, fun K hK x h₁ h₂ => hB K hK x h₁ h₂⟩
  · intro x hx hxX
    change |x * (a.cont [] x - (⌊a.cont [] x⌋ : ℝ))| ≤ _
    have h0 : 0 ≤ a.cont [] x - (⌊a.cont [] x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h1 : a.cont [] x - (⌊a.cont [] x⌋ : ℝ) ≤ 1 := by
      have := Int.sub_one_lt_floor (a.cont [] x); linarith
    rw [abs_mul, abs_of_pos hx, abs_of_nonneg h0]
    calc x * (a.cont [] x - (⌊a.cont [] x⌋ : ℝ)) ≤ (X : ℝ) * 1 :=
          mul_le_mul hxX h1 h0 (hx.le.trans hxX)
      _ = _ := mul_one _

theorem bindFloor {X : ℚ} (f : Affine) (hf : f.coord = .physical)
    (htie : f.FloorTie []) (body : GExpr)
    (hbody : ∀ i : ℤ, (∃ x : ℝ, 0 < x ∧ x ≤ (X : ℝ) ∧ i = ⌊f.cont [] x⌋) →
      GExprCoreAt body X [i]) :
    GExprCore (.sum (.floor f) (.floor f) body) X := by
  classical
  have hidx : ∀ k : ℤ, GExpr.indices k k = [k] := by
    intro k; simp [GExpr.indices]
  set M : ℝ := |(f.intercept.eval [] : ℝ)| + |(f.slope.eval [] : ℝ)| * (X : ℝ) with hM
  set N : ℕ := ⌈M + 1⌉₊ with hN
  have hfl : ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → ∀ K : ℕ, N ≤ K →
      -(K : ℤ) ≤ ⌊f.cont [] x⌋ ∧ ⌊f.cont [] x⌋ ≤ (K : ℤ) := by
    intro x hx hxX K hK
    refine floor_bd _ M ?_ K ((Nat.le_ceil _).trans (by exact_mod_cast hK))
    apply affine_abs_le
    rw [hf]
    simp only [abs_of_pos hx]
    exact hxX
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hS : ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → ⌊f.cont [] x⌋ ∈ S := by
    intro x hx hxX
    have := hfl x hx hxX N le_rfl
    simp only [S, Finset.mem_Icc]; exact this
  have hcont : ∀ x : ℝ, (GExpr.sum (.floor f) (.floor f) body).cont x =
      body.contAt [⌊f.cont [] x⌋] x := by
    intro x
    change ((GExpr.indices ⌊f.cont [] x⌋ ⌊f.cont [] x⌋).map
      fun i => body.contAt (i :: []) x).sum = _
    rw [hidx]; simp
  refine ⟨⟨htie, htie, ?_⟩, ?_, ?_⟩
  · intro i ⟨x, hx, hxX, hi⟩
    have hi' : i = ⌊f.cont [] x⌋ := by
      change i ∈ GExpr.indices ⌊f.cont [] x⌋ ⌊f.cont [] x⌋ at hi
      rw [hidx] at hi; simpa using hi
    exact (hbody i ⟨x, hx, hxX, hi'⟩).ties
  · intro b hb
    have hev : ∀ i ∈ S, ∀ᶠ K : ℕ in atTop, ∀ x : ℝ, b ≤ x → x ≤ (X : ℝ) →
        i = ⌊f.cont [] x⌋ → body.FloorBound K [i] x := by
      intro i _
      by_cases hr : ∃ x : ℝ, b ≤ x ∧ x ≤ (X : ℝ) ∧ i = ⌊f.cont [] x⌋
      · obtain ⟨x0, h1, h2, h3⟩ := hr
        obtain ⟨B, hB⟩ := (hbody i ⟨x0, hb.trans_le h1, h2, h3⟩).compact b hb
        exact eventually_atTop.mpr ⟨B, fun K hK x a b _ => hB K hK x a b⟩
      · exact Eventually.of_forall fun K x a b h => (hr ⟨x, a, b, h⟩).elim
    have hall := (eventually_all_finset S).mpr hev
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hall.and (eventually_ge_atTop N))
    refine ⟨B, fun K hK x h₁ h₂ => ?_⟩
    have hx0 : 0 < x := hb.trans_le h₁
    have hf1 := hfl x hx0 h₂ K (hB K hK).2
    refine ⟨hf1, hf1, ?_⟩
    intro i hi
    change i ∈ GExpr.indices ⌊f.cont [] x⌋ ⌊f.cont [] x⌋ at hi
    rw [hidx] at hi
    have hi' : i = ⌊f.cont [] x⌋ := by simpa using hi
    exact (hB K hK).1 i (hi' ▸ hS x hx0 h₂) x h₁ h₂ hi'
  · have hev : ∀ i ∈ S, ∀ᶠ C : ℝ in atTop, ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) →
        i = ⌊f.cont [] x⌋ → |body.contAt [i] x| ≤ C := by
      intro i _
      by_cases hr : ∃ x : ℝ, 0 < x ∧ x ≤ (X : ℝ) ∧ i = ⌊f.cont [] x⌋
      · obtain ⟨C0, _, hC⟩ := (hbody i hr).bound
        exact eventually_atTop.mpr ⟨C0, fun C hC' x a b _ => (hC x a b).trans hC'⟩
      · exact Eventually.of_forall fun C x a b h => (hr ⟨x, a, b, h⟩).elim
    have hall := (eventually_all_finset S).mpr hev
    obtain ⟨C, hC⟩ := eventually_atTop.mp (hall.and (eventually_ge_atTop (0 : ℝ)))
    refine ⟨C, (hC C le_rfl).2, fun x hx hxX => ?_⟩
    rw [hcont]
    exact (hC C le_rfl).1 _ (hS x hx hxX) x hx hxX rfl

end GExprCore

namespace GGuardCore

theorem affineGuard (a : Affine) (strict : Bool) (X : ℚ) (h : a.GuardTie [] strict) :
    GGuardCore (.affine a strict) X :=
  ⟨h, fun _ _ => ⟨0, fun _ _ _ _ _ => trivial⟩⟩

theorem integerGuard (f g : Affine) (strict : Bool) (X : ℚ)
    (hf : f.FloorTie []) (hg : g.FloorTie []) :
    GGuardCore (.integer (.floor f) (.floor g) strict) X := by
  refine ⟨⟨hf, hg⟩, fun b hb => ?_⟩
  obtain ⟨A, hA⟩ := GExprCore.floor_compact f [] (X := X) hb
  obtain ⟨B, hB⟩ := GExprCore.floor_compact g [] (X := X) hb
  exact ⟨Max.max A B, fun K hK x h₁ h₂ =>
    ⟨hA K ((le_max_left _ _).trans hK) x h₁ h₂, hB K ((le_max_right _ _).trans hK) x h₁ h₂⟩⟩

theorem or {a b : Guard} {X : ℚ} (ha : GGuardCore a X) (hb : GGuardCore b X) :
    GGuardCore (.or a b) X := by
  refine ⟨⟨ha.ties, hb.ties⟩, ?_⟩
  intro t ht
  obtain ⟨A, hA⟩ := ha.compact t ht
  obtain ⟨B, hB⟩ := hb.compact t ht
  exact ⟨Max.max A B, fun K hK x h₁ h₂ =>
    ⟨hA K ((le_max_left _ _).trans hK) x h₁ h₂, hB K ((le_max_right _ _).trans hK) x h₁ h₂⟩⟩

theorem not {a : Guard} {X : ℚ} (ha : GGuardCore a X) : GGuardCore (.not a) X :=
  ⟨ha.ties, ha.compact⟩

end GGuardCore

#print axioms GExprCore.min
#print axioms GExprCore.residue
#print axioms GExprCore.bindFloor
#print axioms GGuardCore.affineGuard
#print axioms GGuardCore.integerGuard
#print axioms GGuardCore.or
#print axioms GGuardCore.not

end CatalanCore.Uniform.Content.Generic.UR
