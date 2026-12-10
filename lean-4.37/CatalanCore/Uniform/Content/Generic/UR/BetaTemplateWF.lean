module

public import CatalanCore.Uniform.Content.Generic.UR.BetaTemplate
public import CatalanCore.Uniform.Content.Generic.UR.BetaPackage
public import CatalanCore.Uniform.Content.Machine.WFCoreCombinators2

/-! # Beta template: well-formedness (BT-wf)

`betaTemplate_wf : (betaTemplate S.compile u).WFCore (betaWindow S)` on the row guard.

The body under the seven floor binders depends on the bound indices only through the comparison
guards (`betaCmp`, whose intercept is linear in `.index`); every leaf (affine piece, residue, gain,
pole) is index-free.  So the whole expression is proved well-formed through an environment-uniform
predicate `BUExpr` (ties, compact floors, continuum and discrete envelope, each for every
environment), with one combinator per constructor, and `BUExpr.bindFloor` for one index-free
reciprocal-floor binder (applied seven times).  No data conditions: only the row guard.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- An index-free coefficient. -/
def betaFree (c : Coeff) : Prop := ∀ env : List ℤ, c.eval env = c.eval []

theorem betaFree_betaC (r : ℚ) : betaFree (betaC r) := by
  intro env; simp [betaC, Coeff.eval, ICoeff.eval]

/-- Guard data, uniform in the environment. -/
structure BUGuard (g : Guard) (X : ℚ) : Prop where
  ties : ∀ env : List ℤ, g.ZeroTies env
  floors : ∀ b : ℝ, 0 < b → ∃ B : ℕ, ∀ K ≥ B, ∀ (env : List ℤ) (x : ℝ),
    b ≤ x → x ≤ (X : ℝ) → g.FloorBound K env x

/-- Integer-expression data, uniform in the environment. -/
structure BUI (a : IExpr) (X : ℚ) : Prop where
  ties : ∀ env : List ℤ, a.ZeroTies env
  floors : ∀ b : ℝ, 0 < b → ∃ B : ℕ, ∀ K ≥ B, ∀ (env : List ℤ) (x : ℝ),
    b ≤ x → x ≤ (X : ℝ) → a.FloorBound K env x

/-- Expression data, uniform in the environment: stable ties, compact floors, and the continuum and
discrete envelopes. -/
structure BUExpr (E : GExpr) (X : ℚ) : Prop where
  ties : ∀ env : List ℤ, E.ZeroTies X env
  floors : ∀ b : ℝ, 0 < b → ∃ B : ℕ, ∀ K ≥ B, ∀ (env : List ℤ) (x : ℝ),
    b ≤ x → x ≤ (X : ℝ) → E.FloorBound K env x
  cont : ∃ C : ℝ, 0 ≤ C ∧ ∀ (env : List ℤ) (x : ℝ), 0 < x → x ≤ (X : ℝ) → |E.contAt env x| ≤ C
  disc : ∃ D : ℝ, 0 ≤ D ∧ ∀ (env : List ℤ) (n p : ℕ), 0 < n → 0 < p → (p : ℝ) ≤ (n : ℝ) * (X : ℝ) →
    |E.discAt env n p| ≤ D * n

/-! ### Floors with index-free coefficients -/

theorem betaFloor_uniform {X : ℚ} (f : Affine) (hi : betaFree f.intercept) (hs : betaFree f.slope)
    (b : ℝ) (hb : 0 < b) :
    ∃ B : ℕ, ∀ K ≥ B, ∀ (env : List ℤ) (x : ℝ), b ≤ x → x ≤ (X : ℝ) →
      -(K : ℤ) ≤ ⌊f.cont env x⌋ ∧ ⌊f.cont env x⌋ ≤ (K : ℤ) := by
  obtain ⟨B, hB⟩ := GExprCore.floor_compact f [] (X := X) hb
  refine ⟨B, fun K hK env x h1 h2 => ?_⟩
  have e : f.cont env x = f.cont [] x := by unfold Affine.cont; rw [hi env, hs env]
  rw [e]
  exact hB K hK x h1 h2

theorem BUI.floor {X : ℚ} (f : Affine) (hi : betaFree f.intercept) (hs : betaFree f.slope)
    (ht : ∀ env, f.FloorTie env) : BUI (.floor f) X := by
  refine ⟨ht, fun b hb => ?_⟩
  obtain ⟨B, hB⟩ := betaFloor_uniform (X := X) f hi hs b hb
  exact ⟨B, hB⟩

theorem BUI.coefficient {X : ℚ} (c : ICoeff) : BUI (.coefficient c) X :=
  ⟨fun _ => trivial, fun _ _ => ⟨0, fun _ _ _ _ _ _ => trivial⟩⟩

theorem BUI.add {X : ℚ} {a b : IExpr} (ha : BUI a X) (hb : BUI b X) : BUI (.add a b) X := by
  refine ⟨fun env => ⟨ha.ties env, hb.ties env⟩, fun t ht => ?_⟩
  obtain ⟨A, hA⟩ := ha.floors t ht
  obtain ⟨B, hB⟩ := hb.floors t ht
  exact ⟨Max.max A B, fun K hK env x h₁ h₂ =>
    ⟨hA K ((le_max_left _ _).trans hK) env x h₁ h₂, hB K ((le_max_right _ _).trans hK) env x h₁ h₂⟩⟩

theorem BUI.mul {X : ℚ} {a b : IExpr} (ha : BUI a X) (hb : BUI b X) : BUI (.mul a b) X := by
  refine ⟨fun env => ⟨ha.ties env, hb.ties env⟩, fun t ht => ?_⟩
  obtain ⟨A, hA⟩ := ha.floors t ht
  obtain ⟨B, hB⟩ := hb.floors t ht
  exact ⟨Max.max A B, fun K hK env x h₁ h₂ =>
    ⟨hA K ((le_max_left _ _).trans hK) env x h₁ h₂, hB K ((le_max_right _ _).trans hK) env x h₁ h₂⟩⟩

theorem BUI.neg {X : ℚ} {a : IExpr} (ha : BUI a X) : BUI (.neg a) X :=
  ⟨ha.ties, ha.floors⟩

/-! ### Guards -/

theorem BUGuard.affine {X : ℚ} (a : Affine) (s : Bool) (ht : ∀ env, a.GuardTie env s) :
    BUGuard (.affine a s) X :=
  ⟨ht, fun _ _ => ⟨0, fun _ _ _ _ _ _ => trivial⟩⟩

theorem BUGuard.integer {X : ℚ} {a b : IExpr} (s : Bool) (ha : BUI a X) (hb : BUI b X) :
    BUGuard (.integer a b s) X := by
  refine ⟨fun env => ⟨ha.ties env, hb.ties env⟩, fun t ht => ?_⟩
  obtain ⟨A, hA⟩ := ha.floors t ht
  obtain ⟨B, hB⟩ := hb.floors t ht
  exact ⟨Max.max A B, fun K hK env x h₁ h₂ =>
    ⟨hA K ((le_max_left _ _).trans hK) env x h₁ h₂, hB K ((le_max_right _ _).trans hK) env x h₁ h₂⟩⟩

theorem BUGuard.and {X : ℚ} {a b : Guard} (ha : BUGuard a X) (hb : BUGuard b X) :
    BUGuard (.and a b) X := by
  refine ⟨fun env => ⟨ha.ties env, hb.ties env⟩, fun t ht => ?_⟩
  obtain ⟨A, hA⟩ := ha.floors t ht
  obtain ⟨B, hB⟩ := hb.floors t ht
  exact ⟨Max.max A B, fun K hK env x h₁ h₂ =>
    ⟨hA K ((le_max_left _ _).trans hK) env x h₁ h₂, hB K ((le_max_right _ _).trans hK) env x h₁ h₂⟩⟩

/-! ### Expressions -/

theorem BUExpr.affine {X : ℚ} (hX : 0 < X) (a b o : Coeff) (ha : betaFree a) (hb : betaFree b)
    (ho : betaFree o) : BUExpr (.affine a b o) X := by
  have hX' : (0 : ℝ) < X := Rat.cast_pos.mpr hX
  refine ⟨fun _ => trivial, fun _ _ => ⟨0, fun _ _ _ _ _ _ => trivial⟩, ?_, ?_⟩
  · refine ⟨|(a.eval [] : ℝ)| + |(b.eval [] : ℝ)| * X,
      add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hX'.le), fun env x hx hxX => ?_⟩
    change |(a.eval env : ℝ) + (b.eval env : ℝ) * x| ≤ _
    rw [ha env, hb env]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_left hxX (abs_nonneg _)
  · refine ⟨|(a.eval [] : ℝ)| + |(b.eval [] : ℝ)| * X + |(o.eval [] : ℝ)|,
      add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hX'.le)) (abs_nonneg _),
      fun env n p hn hp hpx => ?_⟩
    change |(a.eval env : ℝ) * n + (b.eval env : ℝ) * p + (o.eval env : ℝ)| ≤ _
    rw [ha env, hb env, ho env]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have h1 : |(a.eval [] : ℝ) * n + (b.eval [] : ℝ) * p + (o.eval [] : ℝ)| ≤
        |(a.eval [] : ℝ)| * n + |(b.eval [] : ℝ)| * p + |(o.eval [] : ℝ)| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
      · rw [abs_mul, abs_of_nonneg hn0]
      · rw [abs_mul, abs_of_nonneg hp0]
    have h2 : |(b.eval [] : ℝ)| * p ≤ |(b.eval [] : ℝ)| * (n * X) :=
      mul_le_mul_of_nonneg_left hpx (abs_nonneg _)
    have h3 : |(o.eval [] : ℝ)| ≤ |(o.eval [] : ℝ)| * n := by
      nlinarith [abs_nonneg (o.eval [] : ℝ)]
    nlinarith [h1, h2, h3]

theorem BUExpr.residue {X : ℚ} (hX : 0 < X) (a : ReciprocalAffine) (hi : betaFree a.intercept)
    (hs : betaFree a.slope) (ht : ∀ env, a.toAffine.FloorTie env) : BUExpr (.residue a) X := by
  have hX' : (0 : ℝ) < X := Rat.cast_pos.mpr hX
  refine ⟨ht, fun b hb => ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := betaFloor_uniform (X := X) a.toAffine hi hs b hb
    exact ⟨B, fun K hK env x h₁ h₂ => hB K hK env x h₁ h₂⟩
  · refine ⟨(X : ℝ), hX'.le, fun env x hx hxX => ?_⟩
    change |x * (a.cont env x - (⌊a.cont env x⌋ : ℝ))| ≤ _
    have h0 : 0 ≤ a.cont env x - (⌊a.cont env x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h1 : a.cont env x - (⌊a.cont env x⌋ : ℝ) ≤ 1 := by
      have := Int.sub_one_lt_floor (a.cont env x); linarith
    rw [abs_mul, abs_of_pos hx, abs_of_nonneg h0]
    calc x * (a.cont env x - (⌊a.cont env x⌋ : ℝ)) ≤ (X : ℝ) * 1 :=
          mul_le_mul hxX h1 h0 (hx.le.trans hxX)
      _ = _ := mul_one _
  · refine ⟨(X : ℝ), hX'.le, fun env n p hn hp hpx => ?_⟩
    change |(p : ℝ) * (a.disc env n p - (⌊a.disc env n p⌋ : ℝ))| ≤ _
    have h0 : 0 ≤ a.disc env n p - (⌊a.disc env n p⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h1 : a.disc env n p - (⌊a.disc env n p⌋ : ℝ) ≤ 1 := by
      have := Int.sub_one_lt_floor (a.disc env n p); linarith
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [abs_mul, abs_of_nonneg hp0, abs_of_nonneg h0]
    calc (p : ℝ) * (a.disc env n p - (⌊a.disc env n p⌋ : ℝ)) ≤ (p : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 hp0
      _ = p := mul_one _
      _ ≤ (n : ℝ) * X := hpx
      _ = _ := mul_comm _ _

theorem BUExpr.add {X : ℚ} {A B : GExpr} (hA : BUExpr A X) (hB : BUExpr B X) :
    BUExpr (.add A B) X := by
  refine ⟨fun env => ⟨hA.ties env, hB.ties env⟩, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hA.floors t ht
    obtain ⟨b, hb⟩ := hB.floors t ht
    exact ⟨Max.max a b, fun K hK env x h₁ h₂ =>
      ⟨ha K ((le_max_left _ _).trans hK) env x h₁ h₂, hb K ((le_max_right _ _).trans hK) env x h₁ h₂⟩⟩
  · obtain ⟨a, ha, hba⟩ := hA.cont
    obtain ⟨b, hb, hbb⟩ := hB.cont
    exact ⟨a + b, add_nonneg ha hb, fun env x h₁ h₂ =>
      (abs_add_le _ _).trans (add_le_add (hba env x h₁ h₂) (hbb env x h₁ h₂))⟩
  · obtain ⟨a, ha, hba⟩ := hA.disc
    obtain ⟨b, hb, hbb⟩ := hB.disc
    refine ⟨a + b, add_nonneg ha hb, fun env n p hn hp hpx => ?_⟩
    change |A.discAt env n p + B.discAt env n p| ≤ _
    calc _ ≤ |A.discAt env n p| + |B.discAt env n p| := abs_add_le _ _
      _ ≤ a * n + b * n := add_le_add (hba env n p hn hp hpx) (hbb env n p hn hp hpx)
      _ = _ := by ring

theorem BUExpr.scale {X : ℚ} (c : ℚ) {A : GExpr} (hA : BUExpr A X) : BUExpr (.scale c A) X := by
  refine ⟨hA.ties, hA.floors, ?_, ?_⟩
  · obtain ⟨a, ha, hba⟩ := hA.cont
    refine ⟨|(c : ℝ)| * a, mul_nonneg (abs_nonneg _) ha, fun env x h₁ h₂ => ?_⟩
    change |(c : ℝ) * A.contAt env x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hba env x h₁ h₂) (abs_nonneg _)
  · obtain ⟨a, ha, hba⟩ := hA.disc
    refine ⟨|(c : ℝ)| * a, mul_nonneg (abs_nonneg _) ha, fun env n p hn hp hpx => ?_⟩
    change |(c : ℝ) * A.discAt env n p| ≤ _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hba env n p hn hp hpx) (abs_nonneg _)

theorem betaAbs_min_max {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |min x y| ≤ C ∧ |max x y| ≤ C := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨hx, hy⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨hy, hx⟩

theorem BUExpr.min {X : ℚ} {A B : GExpr} (hA : BUExpr A X) (hB : BUExpr B X) :
    BUExpr (.min A B) X := by
  refine ⟨fun env => ⟨hA.ties env, hB.ties env⟩, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hA.floors t ht
    obtain ⟨b, hb⟩ := hB.floors t ht
    exact ⟨Max.max a b, fun K hK env x h₁ h₂ =>
      ⟨ha K ((le_max_left _ _).trans hK) env x h₁ h₂, hb K ((le_max_right _ _).trans hK) env x h₁ h₂⟩⟩
  · obtain ⟨a, ha, hba⟩ := hA.cont
    obtain ⟨b, hb, hbb⟩ := hB.cont
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun env x h₁ h₂ => ?_⟩
    exact (betaAbs_min_max ((hba env x h₁ h₂).trans (le_max_left _ _))
      ((hbb env x h₁ h₂).trans (le_max_right _ _))).1
  · obtain ⟨a, ha, hba⟩ := hA.disc
    obtain ⟨b, hb, hbb⟩ := hB.disc
    have hn : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun env n p h1 h2 h3 => ?_⟩
    exact (betaAbs_min_max ((hba env n p h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn n)))
      ((hbb env n p h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hn n)))).1

theorem BUExpr.max {X : ℚ} {A B : GExpr} (hA : BUExpr A X) (hB : BUExpr B X) :
    BUExpr (.max A B) X := by
  refine ⟨fun env => ⟨hA.ties env, hB.ties env⟩, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hA.floors t ht
    obtain ⟨b, hb⟩ := hB.floors t ht
    exact ⟨Max.max a b, fun K hK env x h₁ h₂ =>
      ⟨ha K ((le_max_left _ _).trans hK) env x h₁ h₂, hb K ((le_max_right _ _).trans hK) env x h₁ h₂⟩⟩
  · obtain ⟨a, ha, hba⟩ := hA.cont
    obtain ⟨b, hb, hbb⟩ := hB.cont
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun env x h₁ h₂ => ?_⟩
    exact (betaAbs_min_max ((hba env x h₁ h₂).trans (le_max_left _ _))
      ((hbb env x h₁ h₂).trans (le_max_right _ _))).2
  · obtain ⟨a, ha, hba⟩ := hA.disc
    obtain ⟨b, hb, hbb⟩ := hB.disc
    have hn : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun env n p h1 h2 h3 => ?_⟩
    exact (betaAbs_min_max ((hba env n p h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn n)))
      ((hbb env n p h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hn n)))).2

theorem BUExpr.choose {X : ℚ} {g : Guard} {A B : GExpr} (hg : BUGuard g X) (hA : BUExpr A X)
    (hB : BUExpr B X) : BUExpr (.choose g A B) X := by
  classical
  refine ⟨fun env => ⟨Or.inl (hg.ties env), hA.ties env, hB.ties env⟩, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hA.floors t ht
    obtain ⟨b, hb⟩ := hB.floors t ht
    obtain ⟨c, hc⟩ := hg.floors t ht
    refine ⟨Max.max c (Max.max a b), fun K hK env x h₁ h₂ =>
      ⟨hc K ((le_max_left _ _).trans hK) env x h₁ h₂, ?_⟩⟩
    split
    · exact ha K ((le_max_left _ _).trans ((le_max_right _ _).trans hK)) env x h₁ h₂
    · exact hb K ((le_max_right _ _).trans ((le_max_right _ _).trans hK)) env x h₁ h₂
  · obtain ⟨a, ha, hba⟩ := hA.cont
    obtain ⟨b, hb, hbb⟩ := hB.cont
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun env x h₁ h₂ => ?_⟩
    change |(if g.cont env x then A.contAt env x else B.contAt env x)| ≤ _
    split
    · exact (hba env x h₁ h₂).trans (le_max_left _ _)
    · exact (hbb env x h₁ h₂).trans (le_max_right _ _)
  · obtain ⟨a, ha, hba⟩ := hA.disc
    obtain ⟨b, hb, hbb⟩ := hB.disc
    have hn : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
    refine ⟨Max.max a b, ha.trans (le_max_left _ _), fun env n p h1 h2 h3 => ?_⟩
    change |(if g.disc env n p then A.discAt env n p else B.discAt env n p)| ≤ _
    split
    · exact (hba env n p h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn n))
    · exact (hbb env n p h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hn n))

theorem BUExpr.bindFloor {X : ℚ} {E : GExpr} (hE : BUExpr E X) (f : Affine)
    (hi : betaFree f.intercept) (hs : betaFree f.slope) (ht : ∀ env, f.FloorTie env) :
    BUExpr (.sum (.floor f) (.floor f) E) X := by
  refine ⟨fun env => ⟨ht env, ht env, fun i _ => hE.ties (i :: env)⟩, fun b hb => ?_, ?_, ?_⟩
  · obtain ⟨B1, h1⟩ := betaFloor_uniform (X := X) f hi hs b hb
    obtain ⟨B2, h2⟩ := hE.floors b hb
    refine ⟨Max.max B1 B2, fun K hK env x hb' hx => ?_⟩
    have hf := h1 K ((le_max_left _ _).trans hK) env x hb' hx
    refine ⟨hf, hf, fun i hi' => ?_⟩
    change i ∈ GExpr.indices ⌊f.cont env x⌋ ⌊f.cont env x⌋ at hi'
    rw [GExpr.indices_self] at hi'
    have hi'' : i = ⌊f.cont env x⌋ := by simpa using hi'
    subst hi''
    exact h2 K ((le_max_right _ _).trans hK) _ x hb' hx
  · obtain ⟨C, hC0, hC⟩ := hE.cont
    refine ⟨C, hC0, fun env x hx hxX => ?_⟩
    have e : (GExpr.sum (.floor f) (.floor f) E).contAt env x =
        E.contAt (⌊f.cont env x⌋ :: env) x := by
      simp only [GExpr.contAt, IExpr.cont, GExpr.indices_self, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
    rw [e]
    exact hC _ x hx hxX
  · obtain ⟨D, hD0, hD⟩ := hE.disc
    refine ⟨D, hD0, fun env n p hn hp hpx => ?_⟩
    have e : (GExpr.sum (.floor f) (.floor f) E).discAt env n p =
        E.discAt (⌊f.disc env n p⌋ :: env) n p := by
      simp only [GExpr.discAt, IExpr.disc, GExpr.indices_self, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
    rw [e]
    exact hD _ n p hn hp hpx

theorem BUExpr.foldr_add {X : ℚ} {α : Type} (l : List α) (f : α → GExpr) (z : GExpr)
    (hz : BUExpr z X) (h : ∀ a ∈ l, BUExpr (f a) X) :
    BUExpr (l.foldr (fun a acc => GExpr.add (f a) acc) z) X := by
  induction l with
  | nil => exact hz
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem BUExpr.foldr_max {X : ℚ} {α : Type} (l : List α) (f : α → GExpr) (z : GExpr)
    (hz : BUExpr z X) (h : ∀ a ∈ l, BUExpr (f a) X) :
    BUExpr (l.foldr (fun a acc => GExpr.max (f a) acc) z) X := by
  induction l with
  | nil => exact hz
  | cons a l ih =>
    exact (h a List.mem_cons_self).max (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem betaAff_BU {X : ℚ} (hX : 0 < X) (a b c : ℚ) : BUExpr (betaAff a b c) X :=
  BUExpr.affine hX _ _ _ (betaFree_betaC _) (betaFree_betaC _) (betaFree_betaC _)

theorem betaZero_BU {X : ℚ} (hX : 0 < X) : BUExpr betaZeroE X :=
  BUExpr.affine hX _ _ _ (fun env => by simp [Coeff.eval, ICoeff.eval])
    (fun env => by simp [Coeff.eval, ICoeff.eval]) (fun env => by simp [Coeff.eval, ICoeff.eval])

/-! ### The seven forms -/

theorem betaForm_floorTie (S : BetaScheme) (k : Fin 7) (env : List ℤ) :
    (betaForm S k).toAffine.FloorTie env := by
  intro hs hi
  obtain ⟨m, hm⟩ := hi
  simp only [betaForm, ReciprocalAffine.toAffine, betaC, Coeff.eval, ICoeff.eval, mul_one] at hs hm ⊢
  fin_cases k <;> simp [betaOff, betaIcpt] at hs hm ⊢
  have h2 : (2 : ℚ) * m = 1 := by linarith
  have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem betaRes_BU {X : ℚ} (hX : 0 < X) (S : BetaScheme) (k : Fin 7) : BUExpr (betaRes S k) X :=
  BUExpr.residue hX _ (betaFree_betaC _) (betaFree_betaC _) (betaForm_floorTie S k)

/-! ### Guards -/

theorem betaTrue_BU {X : ℚ} : BUGuard betaTrueGuard X :=
  BUGuard.affine _ _ (fun env hs hi => by simp [Coeff.eval, ICoeff.eval])

theorem betaChain_BU {α : Type} {X : ℚ} (g : α → α → Guard) (hg : ∀ a b, BUGuard (g a b) X) :
    ∀ l : List α, BUGuard (betaChainGuard g l) X
  | [] => betaTrue_BU
  | [_] => betaTrue_BU
  | a :: b :: rest => (hg a b).and (betaChain_BU g hg (b :: rest))

theorem betaSelect_BU {α : Type} {X : ℚ} (hX : 0 < X) (g : α → Guard) (f : α → GExpr) :
    ∀ L : List α, (∀ x ∈ L, BUGuard (g x) X) → (∀ x ∈ L, BUExpr (f x) X) →
      BUExpr (betaSelect g f L) X
  | [], _, _ => betaZero_BU hX
  | x :: xs, hg, hf =>
    BUExpr.choose (hg x List.mem_cons_self) (hf x List.mem_cons_self)
      (betaSelect_BU hX g f xs (fun y hy => hg y (List.mem_cons_of_mem _ hy))
        (fun y hy => hf y (List.mem_cons_of_mem _ hy)))

theorem betaCmp_tie (S : BetaScheme) (x y : BetaSC) (strict : Bool)
    (h : (y.ε : ℚ) * betaSlope S y.κ - (x.ε : ℚ) * betaSlope S x.κ ≠ 0 ∨
      (if strict then (y.ε : ℚ) * betaOff y.κ - (x.ε : ℚ) * betaOff x.κ ≤ 0
        else 0 ≤ (y.ε : ℚ) * betaOff y.κ - (x.ε : ℚ) * betaOff x.κ) ∨
      Odd (2 * (y.u - x.u) + y.ε * betaIcpt2 y.κ - x.ε * betaIcpt2 x.κ)) (env : List ℤ) :
    (betaCmpAff S x y).GuardTie env strict := by
  intro hs hi
  rcases h with h | h | h
  · exfalso; apply h
    simpa [betaCmpAff, Coeff.eval, ICoeff.eval] using hs
  · simpa [betaCmpAff, Coeff.eval, ICoeff.eval] using h
  · exfalso
    obtain ⟨m, hm⟩ := h
    simp only [betaCmpAff, Coeff.eval, ICoeff.eval] at hi
    have hz : ((2 * (y.u - x.u) + y.ε * betaIcpt2 y.κ - x.ε * betaIcpt2 x.κ +
        ((-2 * y.ε) * (env[6 - y.κ.val]?.getD 0) + (2 * x.ε) * (env[6 - x.κ.val]?.getD 0)) : ℤ) : ℚ)
        = 0 := by
      rcases mul_eq_zero.mp hi with h0 | h0
      · norm_num at h0
      · exact h0
    have hz' := Int.cast_eq_zero.mp hz
    have e : (-2 * y.ε) * (env[6 - y.κ.val]?.getD 0) + (2 * x.ε) * (env[6 - x.κ.val]?.getD 0) =
        2 * (-y.ε * (env[6 - y.κ.val]?.getD 0) + x.ε * (env[6 - x.κ.val]?.getD 0)) := by ring
    rw [e, hm] at hz'
    generalize (-y.ε * (env[6 - y.κ.val]?.getD 0) + x.ε * (env[6 - x.κ.val]?.getD 0)) = t at hz'
    omega

theorem betaSlope_ne (S : BetaScheme) (hS : betaGuard S) : S.A ≠ S.L ∧ S.A ≠ S.Hdeg := by
  obtain ⟨⟨hn, hb, hq, hg, hh, -⟩, -, hlt⟩ := hS
  simp only [BetaScheme.A, BetaScheme.L, BetaScheme.Hdeg, BetaScheme.C]
  constructor <;> intro h <;> linarith

theorem betaCut_tie (S : BetaScheme) (hS : betaGuard S) (a b : Fin 4) (env : List ℤ) :
    (betaCmpAff S (betaCutSC a) (betaCutSC b)).GuardTie env (decide (¬ a ≤ b)) := by
  obtain ⟨h1, h2⟩ := betaSlope_ne S hS
  apply betaCmp_tie
  fin_cases a <;> fin_cases b <;>
    norm_num [betaCutSC, betaSlope, betaOff, betaIcpt2, h1, h2, Ne.symm h1, Ne.symm h2, sub_eq_zero]

theorem betaPlus_tie (S : BetaScheme) (a b : Fin 3) (env : List ℤ) :
    (betaCmpAff S (betaPlusSC a) (betaPlusSC b)).GuardTie env (decide (¬ a ≤ b)) := by
  apply betaCmp_tie
  fin_cases a <;> fin_cases b <;>
    norm_num [betaPlusSC, betaSlope, betaOff, betaIcpt2, Int.odd_iff]

section
variable (S : BetaScheme) {X : ℚ} (hX : 0 < X)
include hX

theorem betaDimI_BU : BUI (betaDimI S) X := by
  have fl : ∀ k : Fin 7, BUI (.floor (betaForm S k).toAffine) X := fun k =>
    BUI.floor _ (betaFree_betaC _) (betaFree_betaC _) (betaForm_floorTie S k)
  dsimp only [betaDimI]
  exact (BUI.coefficient _).add (((BUI.coefficient _).mul (fl 3)).add ((fl 1).neg.add
    ((((BUI.coefficient _).mul (fl 2)).neg).add ((fl 0).add ((fl 4).add ((fl 5).neg.add (fl 6).neg))))))

theorem betaDimGuard_BU (d : ℕ) : BUGuard (betaDimGuard S d) X :=
  (BUGuard.integer _ (BUI.coefficient _) (betaDimI_BU S hX)).and
    (BUGuard.integer _ (betaDimI_BU S hX) (BUI.coefficient _))

theorem betaCutGuard_BU (hS : betaGuard S) (π : List (Fin 4)) : BUGuard (betaCutGuard S π) X :=
  betaChain_BU _ (fun a b => BUGuard.affine _ _ (betaCut_tie S hS a b)) π

theorem betaPlusGuard_BU (σ : List (Fin 3)) : BUGuard (betaPlusGuard S σ) X :=
  betaChain_BU _ (fun a b => BUGuard.affine _ _ (betaPlus_tie S a b)) σ

theorem betaEndE_BU (π : List (Fin 4)) (k : ℕ) : BUExpr (betaEndE S π k) X := by
  unfold betaEndE
  split_ifs
  · exact betaZero_BU hX
  · exact betaAff_BU hX _ _ _
  · exact betaRes_BU hX S _

theorem betaLenE_BU (π : List (Fin 4)) (i : Fin 5) : BUExpr (betaLenE S π i) X := by
  unfold betaLenE
  exact (betaEndE_BU S hX _ _).add ((betaEndE_BU S hX _ _).scale _)

theorem betaScE_BU (c : BetaSC) : BUExpr (betaScE S c) X := by
  unfold betaScE
  exact (betaAff_BU hX _ _ _).add ((betaRes_BU hX S _).scale _)

theorem betaBoundE_BU (j : Fin 4) : BUExpr (betaBoundE S j) X := by
  fin_cases j
  · exact betaScE_BU S hX _
  · exact betaScE_BU S hX _
  · exact betaScE_BU S hX _
  · exact betaAff_BU hX _ _ _

theorem betaSumE_BU (l : List GExpr) (h : ∀ e ∈ l, BUExpr e X) : BUExpr (betaSumE l) X :=
  BUExpr.foldr_add l id betaZeroE (betaZero_BU hX) h

theorem betaAtomExpr_BU (π : List (Fin 4)) (A : BetaEulerAtom) :
    BUExpr (betaAtomExpr S π A) X := by
  unfold betaAtomExpr
  apply betaSumE_BU hX
  intro e he
  simp only [List.mem_cons, List.mem_append, List.mem_ofFn] at he
  rcases he with (h | h) | h
  · subst h; exact betaAff_BU hX _ _ _
  · obtain ⟨i, hi⟩ := h; subst hi; exact (betaLenE_BU S hX _ _).scale _
  · obtain ⟨j, hj⟩ := h; subst hj; exact (betaBoundE_BU S hX _).scale _

theorem betaGainExpr_BU (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) :
    BUExpr (betaGainExpr S d π σ) X := by
  simp only [betaGainExpr]
  exact BUExpr.foldr_max _ (fun a => betaAtomExpr S π (betaIdxAtom _ a)) _ (betaZero_BU hX)
    (fun a _ => betaAtomExpr_BU S hX _ _)

macro "betaBU" : tactic =>
  `(tactic| repeat' first
    | assumption
    | apply betaAff_BU
    | apply betaZero_BU
    | apply BUExpr.add
    | apply BUExpr.min
    | apply BUExpr.max
    | apply BUExpr.scale)

theorem betaPoleExpr_BU : BUExpr (betaPoleExpr S) X := by
  unfold betaPoleExpr
  refine BUExpr.choose (BUGuard.affine _ _ (fun env hs _ => ?_)) ?_ ?_
  · norm_num [betaC, Coeff.eval, ICoeff.eval] at hs
  · unfold poleLowerE
    betaBU
  · unfold poleUpperE poleRemE poleLowE poleHighE poleExcE
    betaBU

theorem betaTypeTree_BU (hS : betaGuard S) (leaf : ℕ → List (Fin 4) → List (Fin 3) → GExpr)
    (hl : ∀ d π σ, BUExpr (leaf d π σ) X) : BUExpr (betaTypeTree S leaf) X := by
  unfold betaTypeTree
  refine betaSelect_BU hX _ _ _ (fun d _ => betaDimGuard_BU S hX d) (fun d _ => ?_)
  refine betaSelect_BU hX _ _ _ (fun π _ => betaCutGuard_BU S hX hS π) (fun π _ => ?_)
  exact betaSelect_BU hX _ _ _ (fun σ _ => betaPlusGuard_BU S hX σ) (fun σ _ => hl d π σ)

theorem betaBody_BU (hS : betaGuard S) :
    BUExpr (.choose (betaAboveGuard S) betaZeroE
      (.choose (betaWindowGuard S)
        (.add (betaAff (-2 * S.n) 0 0) (betaTypeTree S fun d π σ => betaGainExpr S d π σ))
        (.scale (-1) (betaPoleExpr S)))) X := by
  refine BUExpr.choose (BUGuard.affine _ _ (fun env hs _ => ?_)) (betaZero_BU hX)
    (BUExpr.choose (BUGuard.and (BUGuard.affine _ _ (fun env hs _ => ?_))
      (BUGuard.affine _ _ (fun env hs _ => ?_)))
      ((betaAff_BU hX _ _ _).add (betaTypeTree_BU S hX hS _ (fun d π σ => betaGainExpr_BU S hX d π σ)))
      ((betaPoleExpr_BU S hX).scale _))
  · norm_num [betaC, Coeff.eval, ICoeff.eval] at hs
  · norm_num [betaC, Coeff.eval, ICoeff.eval] at hs
  · norm_num [betaC, Coeff.eval, ICoeff.eval] at hs

end

/-- The template, with the seven floors bound, is uniform. -/
theorem betaTemplateOf_BU (S : BetaScheme) (hS : betaGuard S) : BUExpr (betaTemplateOf S) S.Hdeg := by
  have hX := betaGuard_Hdeg_pos hS
  have hb : ∀ (k : Fin 7) (E : GExpr), BUExpr E S.Hdeg →
      BUExpr (.sum (.floor (betaForm S k).toAffine) (.floor (betaForm S k).toAffine) E) S.Hdeg :=
    fun k E h => h.bindFloor _ (betaFree_betaC _) (betaFree_betaC _) (betaForm_floorTie S k)
  have hbody := betaBody_BU S hX hS
  unfold betaTemplateOf betaBind
  exact hb 0 _ (hb 1 _ (hb 2 _ (hb 3 _ (hb 4 _ (hb 5 _ (hb 6 _ hbody))))))

/-- Uniform expression data give `WFCore`. -/
def BUExpr.toWFCore {E : GExpr} {X : ℚ} (hX : 0 < X) (h : BUExpr E X) : E.WFCore X := by
  have hc := Classical.choose_spec h.cont
  have hd := Classical.choose_spec h.disc
  refine ⟨hX, ?_, h.ties [], ⟨Classical.choose h.disc, Classical.choose h.cont, hd.1, hc.1,
    fun x hx hxX => hc.2 [] x hx hxX, fun n p hn hp hw => hd.2 [] n p hn hp hw⟩⟩
  intro b hb
  obtain ⟨B, hB⟩ := h.floors b hb
  exact ⟨B, fun x h1 h2 => hB B le_rfl [] x h1 h2⟩

/-- BT-wf, before the window rewrite. -/
def betaTemplateOf_wfCore (S : BetaScheme) (hS : betaGuard S) : (betaTemplateOf S).WFCore S.Hdeg :=
  (betaTemplateOf_BU S hS).toWFCore (betaGuard_Hdeg_pos hS)

/-- **BT-wf** (`ConstructionType.template_wf`'s statement for `betaLawG`, conductor `1`). -/
def betaTemplate_wf (S : BetaScheme) (hS : betaGuard S) (u : ℕ) :
    (betaTemplate S.compile u).WFCore (betaWindow S) := by
  rw [betaTemplate_compile, betaWindow_eq hS]
  exact betaTemplateOf_wfCore S hS

#print axioms betaTemplate_wf

end

end CatalanCore.Uniform.Content.Generic.UR
