module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLHeadSplit
public import CatalanCore.Uniform.Content.Generic.UR.BetaPoleExpr
public import CatalanCore.Uniform.Content.Generic.UR.BetaTemplate

/-! # Beta lookup head, BH4: the body, the seven binders, the pad, and the head value

`headI` is `compileAtI` of the padded B0 template with the tree branch of the body replaced by the
split-window route (`treeBranchI`), falling back to `compileAtI` of the tree branch on a window the
route declines.  It is valid for the template's continuous value on every window
(`headI_valid`), so its head run list and the plain one have the same head value
(`betaHeadL_value`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.UR.IntEval
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)
open CatalanCore.Uniform.Content.Generic.HOL

/-- The body of the B0 template. -/
def betaBodyB0 (S : BetaScheme) : GExpr :=
  .choose (betaAboveGuard S) betaZeroE
    (.choose (betaWindowGuard S) (treeExpr S) (.scale (-1) (betaPoleExpr S)))

theorem betaTemplateB0Of_eq (S : BetaScheme) : betaTemplateB0Of S = betaBind S (betaBodyB0 S) := rfl

/-- The body on a window, the tree branch by the split route. -/
def bodyI (I : BetaAIface) (S : BetaScheme) (D : ℕ) (env : List ℤ) (lo hi : Pt) :
    Option (List (R F)) :=
  chooseLayerI (betaAboveGuard S) (fun l h => compileAtI D env l h betaZeroE)
    (fun l h => chooseLayerI (betaWindowGuard S)
      (fun l' h' => match treeBranchI I S D env l' h' with
        | some y => some y
        | none => compileAtI D env l' h' (treeExpr S))
      (fun l' h' => compileAtI D env l' h' (.scale (-1) (betaPoleExpr S))) env l h) env lo hi

theorem bodyI_valid (I : BetaAIface) (S : BetaScheme) {D : ℕ} (hD : 0 < D) (env : List ℤ)
    (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat) (rs : List (R F))
    (h : bodyI I S D env lo hi = some rs) :
    ValidI D (fun x => (betaBodyB0 S).contAt env x) lo hi rs := by
  unfold bodyI at h
  refine validI_choose hD (betaAboveGuard S) (fun x => (betaBodyB0 S).contAt env x)
    (fun x => betaZeroE.contAt env x)
    (fun x => (GExpr.choose (betaWindowGuard S) (treeExpr S) (.scale (-1) (betaPoleExpr S))).contAt env x)
    (fun l h => compileAtI D env l h betaZeroE)
    (fun l h => chooseLayerI (betaWindowGuard S)
      (fun l' h' => match treeBranchI I S D env l' h' with
        | some y => some y
        | none => compileAtI D env l' h' (treeExpr S))
      (fun l' h' => compileAtI D env l' h' (.scale (-1) (betaPoleExpr S))) env l h)
    env lo hi hl hh hpos ?_ ?_ ?_ rs h
  · intro x
    classical
    constructor
    · intro hg; simp [betaBodyB0, GExpr.contAt, hg]
    · intro hg; simp [betaBodyB0, GExpr.contAt, hg]
  · intro lo' hi' hl' hh' hp' r hr
    exact validI_of_compileAtI hD _ env lo' hi' hl' hh' hp' r hr
  · intro lo' hi' hl' hh' hp' r hr
    refine validI_choose hD (betaWindowGuard S)
      (fun x => (GExpr.choose (betaWindowGuard S) (treeExpr S) (.scale (-1) (betaPoleExpr S))).contAt env x)
      (fun x => (treeExpr S).contAt env x)
      (fun x => (GExpr.scale (-1) (betaPoleExpr S)).contAt env x)
      (fun l' h' => match treeBranchI I S D env l' h' with
        | some y => some y
        | none => compileAtI D env l' h' (treeExpr S))
      (fun l' h' => compileAtI D env l' h' (.scale (-1) (betaPoleExpr S)))
      env lo' hi' hl' hh' hp' ?_ ?_ ?_ r hr
    · intro x
      classical
      constructor
      · intro hg; simp [GExpr.contAt, hg]
      · intro hg; simp [GExpr.contAt, hg]
    · intro lo'' hi'' hl'' hh'' hp'' r' hr'
      cases ht : treeBranchI I S D env lo'' hi'' with
      | some y =>
        simp only [ht, Option.some.injEq] at hr'
        subst hr'
        exact treeBranchI_valid I S hD env lo'' hi'' hl'' hh'' hp'' y ht
      | none =>
        simp only [ht] at hr'
        exact validI_of_compileAtI hD _ env lo'' hi'' hl'' hh'' hp'' r' hr'
    · intro lo'' hi'' hl'' hh'' hp'' r' hr'
      exact validI_of_compileAtI hD _ env lo'' hi'' hl'' hh'' hp'' r' hr'

/-! ### The seven binders and the pad -/

/-- One floor binder of the Beta template. -/
def binderI (S : BetaScheme) (k : Fin 7) (inner : List ℤ → Pt → Pt → Option (List (R F))) :
    List ℤ → Pt → Pt → Option (List (R F)) :=
  sumLayerI (.floor (betaForm S k).toAffine) (.floor (betaForm S k).toAffine) inner

theorem binderI_valid (S : BetaScheme) (k : Fin 7) {D : ℕ} (hD : 0 < D)
    (inner : List ℤ → Pt → Pt → Option (List (R F))) (E : GExpr)
    (hin : ∀ (env : List ℤ) (lo hi : Pt), lo.Ok → hi.Ok → 0 < lo.toRat → ∀ rs,
      inner env lo hi = some rs → ValidI D (fun x => E.contAt env x) lo hi rs) :
    ∀ (env : List ℤ) (lo hi : Pt), lo.Ok → hi.Ok → 0 < lo.toRat → ∀ rs,
      binderI S k inner env lo hi = some rs →
      ValidI D (fun x => (GExpr.sum (.floor (betaForm S k).toAffine) (.floor (betaForm S k).toAffine) E).contAt
        env x) lo hi rs := by
  intro env lo hi hl hh hpos rs h
  refine validI_sum hD _ _ _ (fun i x => E.contAt (i :: env) x) inner env lo hi hl hh hpos
    (fun x => rfl) ?_ rs h
  intro i lo' hi' hl' hh' hp' r hr
  exact hin (i :: env) lo' hi' hl' hh' hp' r hr

/-- The seven binders. -/
def bindI (S : BetaScheme) (inner : List ℤ → Pt → Pt → Option (List (R F))) :
    List ℤ → Pt → Pt → Option (List (R F)) :=
  binderI S 0 (binderI S 1 (binderI S 2 (binderI S 3 (binderI S 4 (binderI S 5 (binderI S 6 inner))))))

theorem bindI_valid (S : BetaScheme) {D : ℕ} (hD : 0 < D)
    (inner : List ℤ → Pt → Pt → Option (List (R F))) (E : GExpr)
    (hin : ∀ (env : List ℤ) (lo hi : Pt), lo.Ok → hi.Ok → 0 < lo.toRat → ∀ rs,
      inner env lo hi = some rs → ValidI D (fun x => E.contAt env x) lo hi rs) :
    ∀ (env : List ℤ) (lo hi : Pt), lo.Ok → hi.Ok → 0 < lo.toRat → ∀ rs,
      bindI S inner env lo hi = some rs →
      ValidI D (fun x => (betaBind S E).contAt env x) lo hi rs := by
  have h6 := binderI_valid S 6 hD inner E hin
  have h5 := binderI_valid S 5 hD _ _ h6
  have h4 := binderI_valid S 4 hD _ _ h5
  have h3 := binderI_valid S 3 hD _ _ h4
  have h2 := binderI_valid S 2 hD _ _ h3
  have h1 := binderI_valid S 1 hD _ _ h2
  have h0 := binderI_valid S 0 hD _ _ h1
  exact h0

/-- The pad. -/
def padI (N : ℕ) (inner : List ℤ → Pt → Pt → Option (List (R F))) (env : List ℤ) (lo hi : Pt) :
    Option (List (R F)) :=
  chooseLayerI (betaPadGuard N) (fun a b => inner env a b) (fun a b => inner env a b) env lo hi

theorem padI_valid (N : ℕ) {D : ℕ} (hD : 0 < D) (inner : List ℤ → Pt → Pt → Option (List (R F)))
    (E : GExpr) (env : List ℤ) (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat)
    (hin : ∀ lo hi : Pt, lo.Ok → hi.Ok → 0 < lo.toRat → ∀ rs,
      inner env lo hi = some rs → ValidI D (fun x => E.contAt env x) lo hi rs)
    (rs : List (R F)) (h : padI N inner env lo hi = some rs) :
    ValidI D (fun x => (betaPad N E).contAt env x) lo hi rs := by
  refine validI_choose hD (betaPadGuard N) (fun x => (betaPad N E).contAt env x)
    (fun x => E.contAt env x) (fun x => E.contAt env x)
    (fun a b => inner env a b) (fun a b => inner env a b)
    env lo hi hl hh hpos ?_ ?_ ?_ rs h
  · intro x
    classical
    constructor
    · intro hg; simp [betaPad, GExpr.contAt, hg]
    · intro hg; simp [betaPad, GExpr.contAt, hg]
  · intro lo' hi' hl' hh' hp' r hr
    exact hin lo' hi' hl' hh' hp' r hr
  · intro lo' hi' hl' hh' hp' r hr
    exact hin lo' hi' hl' hh' hp' r hr

/-- The whole head on a window. -/
def headI (I : BetaAIface) (S : BetaScheme) (D : ℕ) (lo hi : Pt) : Option (List (R F)) :=
  padI (betaPadN S) (bindI S (bodyI I S D)) [] lo hi

theorem headI_valid (I : BetaAIface) (S : BetaScheme) {D : ℕ} (hD : 0 < D) (lo hi : Pt)
    (hl : lo.Ok) (hh : hi.Ok) (hpos : 0 < lo.toRat) (rs : List (R F))
    (h : headI I S D lo hi = some rs) :
    ValidI D (fun x => (betaTemplateB0PadOf S).contAt [] x) lo hi rs := by
  unfold headI at h
  refine padI_valid (betaPadN S) hD _ (betaTemplateB0Of S) [] lo hi hl hh hpos ?_ rs h
  intro lo' hi' hl' hh' hp' r hr
  rw [betaTemplateB0Of_eq]
  exact bindI_valid S hD (bodyI I S D) (betaBodyB0 S)
    (fun env lo hi hl hh hp rs hr => bodyI_valid I S hD env lo hi hl hh hp rs hr) [] lo' hi' hl' hh' hp' r hr

/-! ### The head terms and their value -/

/-- The head of the padded B0 template at `(X, U)`: the shared head compiler's fast form. -/
def betaHeadL (I : BetaAIface) (S : BetaScheme) (D : ℕ) (X U : ℚ) : List GuardedAffineTerm :=
  if 0 < U ∧ 1 / U < X then
    match headI I S D (Pt.ofRat (1 / U)) (Pt.ofRat X) with
    | some rs => (rs.map (R.toRunF D)).map GExpr.HeadCompile.term
    | none => (betaTemplateB0PadOf S).compileHead X U
  else []

theorem betaHeadL_value (I : BetaAIface) (S : BetaScheme) {D : ℕ} (hD : 0 < D) (X U : ℚ) :
    guardedAffineValue .direct (guardedAffineEmit (1 / U) X (betaHeadL I S D X U)) =
      guardedAffineValue .direct (guardedAffineEmit (1 / U) X
        ((betaTemplateB0PadOf S).compileHead X U)) := by
  unfold betaHeadL
  by_cases hc : 0 < U ∧ 1 / U < X
  · rw [if_pos hc]
    cases hr : headI I S D (Pt.ofRat (1 / U)) (Pt.ofRat X) with
    | none => rfl
    | some rs =>
      simp only
      have hpos : 0 < (Pt.ofRat (1 / U)).toRat := by
        rw [Pt.ofRat_toRat]; exact one_div_pos.mpr hc.1
      have hv := headI_valid I S hD _ _ (Pt.ofRat_ok _) (Pt.ofRat_ok _) hpos rs hr
      have hv2 := hv.2
      rw [Pt.ofRat_toRat, Pt.ofRat_toRat] at hv2
      have hplain : ValidP (fun x => (betaTemplateB0PadOf S).contAt [] x) (1 / U) X
          (GExpr.HeadCompile.compileAt [] (1 / U) X (betaTemplateB0PadOf S)) :=
        ⟨GExpr.HeadCompile.compileAt_partition _ [] _ _ (one_div_pos.mpr hc.1),
          fun r hr' x hx => GExpr.HeadCompile.compileAt_sound _ [] _ _ (one_div_pos.mpr hc.1) r hr' x hx⟩
      have hcH : (betaTemplateB0PadOf S).compileHead X U =
          (GExpr.HeadCompile.compileAt [] (1 / U) X (betaTemplateB0PadOf S)).map GExpr.HeadCompile.term := by
        unfold GExpr.compileHead
        rw [GExpr.HeadCompile.Kernel.runs_eq]
        unfold GExpr.HeadCompile.runs
        rw [if_pos hc]
      rw [hcH]
      exact headValue_eq_of_validP hv2 hplain
  · rw [if_neg hc]
    have hcH : (betaTemplateB0PadOf S).compileHead X U = [] := by
      unfold GExpr.compileHead
      rw [GExpr.HeadCompile.Kernel.runs_eq]
      unfold GExpr.HeadCompile.runs
      rw [if_neg hc]
      rfl
    rw [hcH]

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
