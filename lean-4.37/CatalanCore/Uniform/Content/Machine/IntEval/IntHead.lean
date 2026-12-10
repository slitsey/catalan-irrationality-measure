module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntGuard
public import CatalanCore.Uniform.Content.Machine.IntEval.IntExtrema

/-! # Integer evaluator, IE6: the head compiler over the whole GExpr language

`compileAtI` is `GExpr.HeadCompile.Kernel.compileAt` in the integer run algebra: forms are integer
pairs at one denominator `D`, endpoints are integer points, floors are read by integer division.
It returns `none` when `D` does not clear a coefficient or a scale; whenever it returns `some rs`,
`rs.map (R.toRunF D)` is exactly the plain run list (`compileAtI_correct`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)

/-! ### Option-valued list helpers -/

def flatMapO {α : Type} (f : α → Option (List (R F))) : List α → Option (List (R F))
  | [] => some []
  | a :: as => do
    let x ← f a
    let y ← flatMapO f as
    some (x ++ y)

def foldlO {α : Type} (f : List (R F) → α → Option (List (R F))) :
    List (R F) → List α → Option (List (R F))
  | acc, [] => some acc
  | acc, a :: as => do
    let acc' ← f acc a
    foldlO f acc' as

variable {D : ℕ}

theorem flatMapO_spec {α : Type} (f : α → Option (List (R F))) (g : α → List (Run Form)) :
    ∀ (xs : List α) (ys : List (R F)),
      (∀ x ∈ xs, ∀ r, f x = some r → (∀ e ∈ r, e.Ok) ∧ r.map (R.toRunF D) = g x) →
      flatMapO f xs = some ys → (∀ e ∈ ys, e.Ok) ∧ ys.map (R.toRunF D) = xs.flatMap g
  | [], ys, _, h => by
    simp only [flatMapO, Option.some.injEq] at h
    subst h
    simp
  | a :: as, ys, hf, h => by
    simp only [flatMapO] at h
    cases hx : f a with
    | none => simp [hx] at h
    | some x =>
      cases hy : flatMapO f as with
      | none => simp [hx, hy] at h
      | some y =>
        simp only [hx, hy, bind, Option.bind, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := hf a List.mem_cons_self x hx
        obtain ⟨h3, h4⟩ := flatMapO_spec f g as y
          (fun z hz => hf z (List.mem_cons_of_mem _ hz)) hy
        refine ⟨?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with he | he
          · exact h1 e he
          · exact h3 e he
        · simp [List.map_append, h2, h4]

theorem foldlO_spec {α : Type} (f : List (R F) → α → Option (List (R F)))
    (g : List (Run Form) → α → List (Run Form)) (xs : List α)
    (hf : ∀ a ∈ xs, ∀ (acc r : List (R F)), (∀ e ∈ acc, e.Ok) → f acc a = some r →
      (∀ e ∈ r, e.Ok) ∧ r.map (R.toRunF D) = g (acc.map (R.toRunF D)) a) :
    ∀ (acc ys : List (R F)), (∀ e ∈ acc, e.Ok) → foldlO f acc xs = some ys →
      (∀ e ∈ ys, e.Ok) ∧ ys.map (R.toRunF D) = xs.foldl g (acc.map (R.toRunF D)) := by
  induction xs with
  | nil =>
    intro acc ys hacc h
    simp only [foldlO, Option.some.injEq] at h
    subst h
    exact ⟨hacc, rfl⟩
  | cons a as ih =>
    intro acc ys hacc h
    simp only [foldlO] at h
    cases hx : f acc a with
    | none => simp [hx] at h
    | some acc' =>
      simp only [hx, bind, Option.bind] at h
      obtain ⟨h1, h2⟩ := hf a List.mem_cons_self acc acc' hacc hx
      obtain ⟨h3, h4⟩ := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) acc' ys h1 h
      refine ⟨h3, ?_⟩
      rw [h4, h2]
      rfl

theorem overlay_toRunF (f : F → F → F) (g : Form → Form → Form)
    (hfg : ∀ a b, toForm D (f a b) = g (toForm D a) (toForm D b))
    (as bs : List (R F)) (has : ∀ r ∈ as, r.Ok) (hbs : ∀ r ∈ bs, r.Ok) :
    (overlay f as bs).map (R.toRunF D) =
      Run.overlay g (as.map (R.toRunF D)) (bs.map (R.toRunF D)) := by
  have e1 : as.map (R.toRunF D) = (as.map R.toRun).map (Run.map (toForm D)) := by
    simp [List.map_map, Function.comp_def, toRunF_eq]
  have e2 : bs.map (R.toRunF D) = (bs.map R.toRun).map (Run.map (toForm D)) := by
    simp [List.map_map, Function.comp_def, toRunF_eq]
  have e3 : (overlay f as bs).map (R.toRunF D) =
      ((overlay f as bs).map R.toRun).map (Run.map (toForm D)) := by
    simp [List.map_map, Function.comp_def, toRunF_eq]
  rw [e1, e2, e3, plain_overlay_comap, overlay_toRun f as bs has hbs, plain_overlay_postmap]
  have : (fun a b => toForm D (f a b)) = fun a b => g (toForm D a) (toForm D b) := by
    funext a b; exact hfg a b
  rw [this]

/-- The head compiler over integer points and integer forms at denominator `D`. -/
def compileAtI (D : ℕ) : List ℤ → Pt → Pt → GExpr → Option (List (R F))
  | env, lo, hi, .affine a b _ => do
    let u ← cD D a env
    let v ← cD D b env
    some (single lo hi (u, v))
  | env, lo, hi, .integer a =>
    some ((integerRunsI env lo hi a).map fun r => ⟨r.lo, r.hi, constF D r.val⟩)
  | env, lo, hi, .add a b => do
    let x ← compileAtI D env lo hi a
    let y ← compileAtI D env lo hi b
    some (overlay addF x y)
  | env, lo, hi, .scale c a => do
    let x ← compileAtI D env lo hi a
    flatMapO (fun r => (scaleF c r.val).map fun f => [⟨r.lo, r.hi, f⟩]) x
  | env, lo, hi, .indexScale c a => do
    let x ← compileAtI D env lo hi a
    some (x.map fun r => ⟨r.lo, r.hi, iscaleF (c.eval env) r.val⟩)
  | env, lo, hi, .choose g a b =>
    flatMapO (fun p => if p.val then compileAtI D env p.lo p.hi a else compileAtI D env p.lo p.hi b)
      (guardRunsI env lo hi g)
  | env, lo, hi, .min a b => do
    let x ← compileAtI D env lo hi a
    let y ← compileAtI D env lo hi b
    some (extremaI true x y)
  | env, lo, hi, .max a b => do
    let x ← compileAtI D env lo hi a
    let y ← compileAtI D env lo hi b
    some (extremaI false x y)
  | env, lo, hi, .sum l h body =>
    flatMapO (fun p => foldlO (fun acc i => do
        let r ← compileAtI D (i :: env) p.lo p.hi body
        some (overlay addF acc r)) (single p.lo p.hi ((0 : ℤ), (0 : ℤ)))
        (GExpr.indices p.val.1 p.val.2))
      (overlay Prod.mk (integerRunsI env lo hi l) (integerRunsI env lo hi h))
  | env, lo, hi, .labels order body =>
    foldlO (fun acc i => do
      let r ← compileAtI D (i :: env) lo hi body
      some (overlay addF acc r)) (single lo hi ((0 : ℤ), (0 : ℤ))) order
  | env, lo, hi, .residue a => do
    let u ← cD D a.slope env
    let ic ← cD D a.intercept env
    some ((floorRunsI env lo hi a.toAffine).map fun r => ⟨r.lo, r.hi, (u, ic - r.val * (D : ℤ))⟩)
termination_by structural env lo hi E => E -- kernel-ok: explicit structural recursion on GExpr

private theorem flatMap_single_eq {α β : Type} (f : α → β) (xs : List α) :
    xs.flatMap (fun r => [f r]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [List.flatMap_cons, ih]

private theorem some_inj_aux {α : Type} {a b : α} (h : (some a : Option α) = some b) : a = b :=
  Option.some.inj h

theorem compileAtI_correct (hD : 0 < D) (E : GExpr) :
    ∀ (env : List ℤ) (lo hi : Pt), lo.Ok → hi.Ok → ∀ rs, compileAtI D env lo hi E = some rs →
      (∀ e ∈ rs, e.Ok) ∧
        rs.map (R.toRunF D) = GExpr.HeadCompile.Kernel.compileAt env lo.toRat hi.toRat E := by
  induction E with
  | affine a b o =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    cases hu : cD D a env with
    | none => simp [hu, bind, Option.bind] at h
    | some u =>
      cases hv : cD D b env with
      | none => simp [hu, hv, bind, Option.bind] at h
      | some v =>
        simp only [hu, hv, bind, Option.bind] at h
        have h' := some_inj_aux h
        subst h'
        refine ⟨single_ok _ _ _ hl hh, ?_⟩
        simp only [GExpr.HeadCompile.Kernel.compileAt]
        rw [single_toRunF hD lo hi hl hh, toForm_eq, ← cD_spec hD hu, ← cD_spec hD hv]
  | integer a =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    have h' := some_inj_aux h
    subst h'
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact integerRunsI_ok env lo hi hl hh a x hx
    · simp only [GExpr.HeadCompile.Kernel.compileAt]
      rw [← integerRunsI_toRun env lo hi hl hh a, List.map_map, List.map_map]
      apply List.map_congr_left
      intro x _
      simp [R.toRunF, R.toRun, Run.map, constF_spec hD]
  | add a b iha ihb =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    cases hx : compileAtI D env lo hi a with
    | none => simp [hx, bind, Option.bind] at h
    | some x =>
      cases hy : compileAtI D env lo hi b with
      | none => simp [hx, hy, bind, Option.bind] at h
      | some y =>
        simp only [hx, hy, bind, Option.bind] at h
        have h' := some_inj_aux h
        subst h'
        obtain ⟨hxo, hxe⟩ := iha env lo hi hl hh x hx
        obtain ⟨hyo, hye⟩ := ihb env lo hi hl hh y hy
        refine ⟨overlay_ok _ _ _ hxo hyo, ?_⟩
        simp only [GExpr.HeadCompile.Kernel.compileAt]
        rw [← hxe, ← hye]
        exact overlay_toRunF addF addForms (addF_spec D) x y hxo hyo
  | scale c a iha =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    cases hx : compileAtI D env lo hi a with
    | none => simp [hx, bind, Option.bind] at h
    | some x =>
      simp only [hx, bind, Option.bind] at h
      obtain ⟨hxo, hxe⟩ := iha env lo hi hl hh x hx
      have hsp := flatMapO_spec (D := D) (fun r : R F => (scaleF c r.val).map fun f => [⟨r.lo, r.hi, f⟩])
        (fun r => [Run.map (scaleForm c) (R.toRunF D r)]) x rs (by
          intro r hrx r' hr
          cases hs : scaleF c r.val with
          | none => simp [hs] at hr
          | some f =>
            simp only [hs, Option.map_some, Option.some.injEq] at hr
            subst hr
            refine ⟨?_, ?_⟩
            · intro e he
              simp only [List.mem_singleton] at he
              subst he
              exact hxo r hrx
            · simp [R.toRunF, Run.map, scaleF_spec hD hs]) h
      refine ⟨hsp.1, ?_⟩
      simp only [GExpr.HeadCompile.Kernel.compileAt]
      rw [hsp.2, ← hxe, List.map_map]
      exact flatMap_single_eq (fun r => Run.map (scaleForm c) (R.toRunF D r)) x
  | indexScale c a iha =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    cases hx : compileAtI D env lo hi a with
    | none => simp [hx, bind, Option.bind] at h
    | some x =>
      simp only [hx, bind, Option.bind] at h
      have h' := some_inj_aux h
      subst h'
      obtain ⟨hxo, hxe⟩ := iha env lo hi hl hh x hx
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
        exact hxo r hr
      · simp only [GExpr.HeadCompile.Kernel.compileAt]
        rw [← hxe, List.map_map, List.map_map]
        apply List.map_congr_left
        intro r _
        simp [R.toRunF, Run.map, iscaleF_spec]
  | choose g a b iha ihb =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    have hg := guardRunsI_ok env lo hi hl hh g
    have hsp := flatMapO_spec (D := D)
      (fun p : R Bool => if p.val then compileAtI D env p.lo p.hi a else compileAtI D env p.lo p.hi b)
      (fun p : R Bool => if p.val then GExpr.HeadCompile.Kernel.compileAt env p.lo.toRat p.hi.toRat a
        else GExpr.HeadCompile.Kernel.compileAt env p.lo.toRat p.hi.toRat b)
      (guardRunsI env lo hi g) rs (by
        intro p hp r hr
        have hpo := hg p hp
        by_cases hv : p.val = true
        · simp only [hv, if_true] at hr ⊢
          exact iha env p.lo p.hi hpo.1 hpo.2 r hr
        · simp only [hv, if_false] at hr ⊢
          exact ihb env p.lo p.hi hpo.1 hpo.2 r hr) h
    refine ⟨hsp.1, ?_⟩
    simp only [GExpr.HeadCompile.Kernel.compileAt]
    rw [hsp.2, ← guardRunsI_toRun env lo hi hl hh g, List.flatMap_map]
    rfl
  | min a b iha ihb =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    cases hx : compileAtI D env lo hi a with
    | none => simp [hx, bind, Option.bind] at h
    | some x =>
      cases hy : compileAtI D env lo hi b with
      | none => simp [hx, hy, bind, Option.bind] at h
      | some y =>
        simp only [hx, hy, bind, Option.bind] at h
        have h' := some_inj_aux h
        subst h'
        obtain ⟨hxo, hxe⟩ := iha env lo hi hl hh x hx
        obtain ⟨hyo, hye⟩ := ihb env lo hi hl hh y hy
        refine ⟨extremaI_ok true x y hxo hyo, ?_⟩
        simp only [GExpr.HeadCompile.Kernel.compileAt]
        rw [← hxe, ← hye]
        exact extremaI_toRun hD true x y hxo hyo
  | max a b iha ihb =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    cases hx : compileAtI D env lo hi a with
    | none => simp [hx, bind, Option.bind] at h
    | some x =>
      cases hy : compileAtI D env lo hi b with
      | none => simp [hx, hy, bind, Option.bind] at h
      | some y =>
        simp only [hx, hy, bind, Option.bind] at h
        have h' := some_inj_aux h
        subst h'
        obtain ⟨hxo, hxe⟩ := iha env lo hi hl hh x hx
        obtain ⟨hyo, hye⟩ := ihb env lo hi hl hh y hy
        refine ⟨extremaI_ok false x y hxo hyo, ?_⟩
        simp only [GExpr.HeadCompile.Kernel.compileAt]
        rw [← hxe, ← hye]
        exact extremaI_toRun hD false x y hxo hyo
  | sum l h' body ih =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    have hL := integerRunsI_ok env lo hi hl hh l
    have hH := integerRunsI_ok env lo hi hl hh h'
    have hP := overlay_ok Prod.mk _ _ hL hH
    have hsp := flatMapO_spec (D := D)
      (fun p : R (ℤ × ℤ) => foldlO (fun acc i => do
          let r ← compileAtI D (i :: env) p.lo p.hi body
          some (overlay addF acc r)) (single p.lo p.hi ((0 : ℤ), (0 : ℤ)))
          (GExpr.indices p.val.1 p.val.2))
      (fun p : R (ℤ × ℤ) => (GExpr.indices p.val.1 p.val.2).foldl
          (fun acc i => Run.overlay addForms acc
            (GExpr.HeadCompile.Kernel.compileAt (i :: env) p.lo.toRat p.hi.toRat body))
          (GExpr.HeadCompile.single p.lo.toRat p.hi.toRat ⟨0, 0⟩))
      (overlay Prod.mk (integerRunsI env lo hi l) (integerRunsI env lo hi h')) rs (by
        intro p hp r hr
        have hpo := hP p hp
        have hinit : ∀ e ∈ single p.lo p.hi ((0 : ℤ), (0 : ℤ)), e.Ok := single_ok _ _ _ hpo.1 hpo.2
        exact foldlO_spec (D := D) _ (fun acc i => Run.overlay addForms acc
            (GExpr.HeadCompile.Kernel.compileAt (i :: env) p.lo.toRat p.hi.toRat body))
          (GExpr.indices p.val.1 p.val.2) (by
          intro i _ acc r' hacc hr'
          cases hc : compileAtI D (i :: env) p.lo p.hi body with
          | none => simp [hc, bind, Option.bind] at hr'
          | some c =>
            simp only [hc, bind, Option.bind] at hr'
            have h'' := some_inj_aux hr'
            subst h''
            obtain ⟨hco, hce⟩ := ih (i :: env) p.lo p.hi hpo.1 hpo.2 c hc
            refine ⟨overlay_ok _ _ _ hacc hco, ?_⟩
            rw [overlay_toRunF addF addForms (addF_spec D) acc c hacc hco, hce]) _ _ hinit hr
          |> fun hh => ⟨hh.1, by
            rw [hh.2, single_toRunF hD p.lo p.hi hpo.1 hpo.2, zeroF_spec]⟩) h
    refine ⟨hsp.1, ?_⟩
    simp only [GExpr.HeadCompile.Kernel.compileAt]
    rw [hsp.2, ← integerRunsI_toRun env lo hi hl hh l, ← integerRunsI_toRun env lo hi hl hh h',
      ← overlay_toRun Prod.mk _ _ hL hH, List.flatMap_map]
    rfl
  | labels order body ih =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    have hinit : ∀ e ∈ single lo hi ((0 : ℤ), (0 : ℤ)), e.Ok := single_ok _ _ _ hl hh
    have := foldlO_spec (D := D) (fun acc i => do
          let r ← compileAtI D (i :: env) lo hi body
          some (overlay addF acc r))
        (fun acc i => Run.overlay addForms acc
          (GExpr.HeadCompile.Kernel.compileAt (i :: env) lo.toRat hi.toRat body)) order (by
          intro i _ acc r' hacc hr'
          cases hc : compileAtI D (i :: env) lo hi body with
          | none => simp [hc, bind, Option.bind] at hr'
          | some c =>
            simp only [hc, bind, Option.bind] at hr'
            have h'' := some_inj_aux hr'
            subst h''
            obtain ⟨hco, hce⟩ := ih (i :: env) lo hi hl hh c hc
            refine ⟨overlay_ok _ _ _ hacc hco, ?_⟩
            rw [overlay_toRunF addF addForms (addF_spec D) acc c hacc hco, hce]) _ _ hinit h
    refine ⟨this.1, ?_⟩
    simp only [GExpr.HeadCompile.Kernel.compileAt]
    rw [this.2, single_toRunF hD lo hi hl hh, zeroF_spec]
  | residue a =>
    intro env lo hi hl hh rs h
    simp only [compileAtI] at h
    cases hu : cD D a.slope env with
    | none => simp [hu, bind, Option.bind] at h
    | some u =>
      cases hv : cD D a.intercept env with
      | none => simp [hu, hv, bind, Option.bind] at h
      | some ic =>
        simp only [hu, hv, bind, Option.bind] at h
        have h' := some_inj_aux h
        subst h'
        refine ⟨?_, ?_⟩
        · intro e he
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
          exact floorRunsI_ok env lo hi a.toAffine hl hh x hx
        · simp only [GExpr.HeadCompile.Kernel.compileAt]
          rw [← floorRunsI_toRun env lo hi a.toAffine hl hh, List.map_map, List.map_map]
          apply List.map_congr_left
          intro x _
          have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
          have e1 := cD_spec hD hu
          have e2 := cD_spec hD hv
          have e3 : (((ic - x.val * (D : ℤ) : ℤ) : ℚ)) / (D : ℚ) =
              Coeff.eval env a.intercept - (x.val : ℚ) := by
            push_cast
            rw [sub_div, mul_div_cancel_right₀ _ hDq, e2]
          simp only [Function.comp, R.toRunF, R.toRun, Run.map, toForm_eq]
          rw [e1, e3]

/-! ### The drop-in head compiler -/

/-- Denominators of the literal coefficients, times the denominators of the enclosing scales. -/
def denomsAux : ℕ → GExpr → List ℕ
  | m, .affine a b _ => [m * a.factor.den, m * b.factor.den]
  | _, .integer _ => []
  | m, .add a b => denomsAux m a ++ denomsAux m b
  | m, .scale c a => denomsAux (m * c.den) a
  | m, .indexScale _ a => denomsAux m a
  | m, .choose _ a b => denomsAux m a ++ denomsAux m b
  | m, .min a b => denomsAux m a ++ denomsAux m b
  | m, .max a b => denomsAux m a ++ denomsAux m b
  | m, .sum _ _ a => denomsAux m a
  | m, .labels _ a => denomsAux m a
  | m, .residue a => [m * a.slope.factor.den, m * a.intercept.factor.den]

/-- A positive common denominator for `E`.  Only a PICK; the soundness of `compileAtI` does not read
it (a wrong `D` makes `compileAtI` return `none`). -/
def commonDen (E : GExpr) : ℕ := max 1 (commonDenList (denomsAux 1 E))

theorem commonDen_pos (E : GExpr) : 0 < commonDen E :=
  lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- The head compiler of the shared integrator, integer-scaled at the caller's denominator `D`, with
the plain compiler as the fallback when the integer one declines.  `D` is a numeric pick (for a
root, a literal); it is never traversed out of the template, so the lazy generator of a large
template is not forced. -/
def compileHeadFastD (D : ℕ) (E : GExpr) (X U : ℚ) : List GuardedAffineTerm :=
  if 0 < U ∧ 1 / U < X then
    match compileAtI D [] (Pt.ofRat (1 / U)) (Pt.ofRat X) E with
    | some rs => (rs.map (R.toRunF D)).map GExpr.HeadCompile.term
    | none => E.compileHead X U
  else []

theorem compileHeadFastD_eq (hD : 0 < D) : compileHeadFastD D = GExpr.compileHead := by
  funext E X U
  unfold compileHeadFastD
  by_cases hc : 0 < U ∧ 1 / U < X
  · rw [if_pos hc]
    cases hr : compileAtI D [] (Pt.ofRat (1 / U)) (Pt.ofRat X) E with
    | none => rfl
    | some rs =>
      have := compileAtI_correct hD E [] _ _ (Pt.ofRat_ok _) (Pt.ofRat_ok _) rs hr
      simp only [Pt.ofRat_toRat] at this
      show _ = (GExpr.HeadCompile.Kernel.runs E X U).map GExpr.HeadCompile.term
      unfold GExpr.HeadCompile.Kernel.runs
      rw [if_pos hc, ← this.2]
  · rw [if_neg hc]
    show _ = (GExpr.HeadCompile.Kernel.runs E X U).map GExpr.HeadCompile.term
    unfold GExpr.HeadCompile.Kernel.runs
    rw [if_neg hc]
    rfl

/-- The same with `D` picked from the expression (`commonDen` walks the WHOLE template, so use
`compileHeadFastD` with a literal `D` for a large lazily generated template). -/
def compileHeadFast (E : GExpr) (X U : ℚ) : List GuardedAffineTerm :=
  compileHeadFastD (commonDen E) E X U

theorem compileHeadFast_eq : compileHeadFast = GExpr.compileHead := by
  funext E X U
  exact congrFun (congrFun (congrFun (compileHeadFastD_eq (commonDen_pos E)) E) X) U

#print axioms compileAtI_correct
#print axioms compileHeadFastD_eq
#print axioms compileHeadFast_eq

end CatalanCore.Uniform.Content.Generic.UR.IntEval
