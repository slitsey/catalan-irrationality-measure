module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntFloor

/-! # Integer evaluator, IE4: guard runs

`guardRunsI` is `Kernel.guardRuns` over the integer run algebra: an affine atom is clipped from both
sides (`atomRunsI`), integer comparisons overlay the integer-expression runs, and the Boolean
connectives overlay.  `guardRunsI_toRun` gives exact equality with the plain guard runs.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)
open CatalanCore.Uniform.Content.BankShared.Check (sortFuel mergeFuel)

/-- Sorting runs of integer points by lower endpoint corresponds to sorting the plain runs. -/
theorem sortRuns_toRun {α : Type} (xs : List (R α)) (hok : ∀ r ∈ xs, r.Ok) :
    (sortFuel (fun x y : R α => x.lo.le y.lo) xs.length xs).map R.toRun =
      sortFuel (fun a b : Run α => decide (a.lower ≤ b.lower)) (xs.map R.toRun).length
        (xs.map R.toRun) := by
  have hcongr := sortFuel_congr (fun x y : R α => x.lo.le y.lo)
    (fun x y : R α => decide ((R.toRun x).lower ≤ (R.toRun y).lower)) xs.length xs (by
      intro x hx y hy
      have hxo := hok x hx
      have hyo := hok y hy
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact Pt.le_iff hxo.1 hyo.1)
  rw [hcongr, List.length_map]
  exact (sortFuel_map R.toRun (fun a b : Run α => decide (a.lower ≤ b.lower)) _ _).symm

theorem sortRuns_ok {α : Type} (xs : List (R α)) (hok : ∀ r ∈ xs, r.Ok) :
    ∀ r ∈ sortFuel (fun x y : R α => x.lo.le y.lo) xs.length xs, r.Ok :=
  fun r hr => hok r (mem_sortFuel _ _ _ r hr)

/-- Both sides of an atom, sorted by lower endpoint. -/
def atomRunsI (lo hi : Pt) (g : RootIntAtom) : List (R Bool) :=
  let runs := clippedI lo hi [g] true ++ clippedI lo hi [negI g] false
  sortFuel (fun x y => x.lo.le y.lo) runs.length runs

theorem atomRunsI_ok (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (g : RootIntAtom) :
    ∀ r ∈ atomRunsI lo hi g, r.Ok := by
  unfold atomRunsI
  simp only
  apply sortRuns_ok
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact clippedI_ok lo hi hl hh _ _ r hr
  · exact clippedI_ok lo hi hl hh _ _ r hr

theorem atomRunsI_toRun (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) (g' : RootIntAtom) (g : RootAtom)
    (h : AtomRep g' g.toScaledInt) :
    (atomRunsI lo hi g').map R.toRun = GExpr.HeadCompile.Kernel.atomRuns lo.toRat hi.toRat g := by
  unfold atomRunsI GExpr.HeadCompile.Kernel.atomRuns
  simp only
  have hok : ∀ r ∈ clippedI lo hi [g'] true ++ clippedI lo hi [negI g'] false, r.Ok := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact clippedI_ok lo hi hl hh _ _ r hr
    · exact clippedI_ok lo hi hl hh _ _ r hr
  rw [sortRuns_toRun _ hok, List.map_append]
  have e1 := clippedI_toRun lo hi hl hh [g'] [g] (AtomsRep.cons h AtomsRep.nil) true
  have e2 := clippedI_toRun lo hi hl hh [negI g'] [negateAtom g]
    (AtomsRep.cons (by rw [toScaledInt_neg]; exact atomRep_neg h) AtomsRep.nil) false
  rw [e1, e2]

/-- The guard runs over integer points. -/
def guardRunsI (env : List ℤ) (lo hi : Pt) : Guard → List (R Bool)
  | .affine a strict => atomRunsI lo hi (thrI a env 0 strict)
  | .integer a b strict => overlay (fun k j => if strict then decide (k < j) else decide (k ≤ j))
      (integerRunsI env lo hi a) (integerRunsI env lo hi b)
  | .and a b => overlay (· && ·) (guardRunsI env lo hi a) (guardRunsI env lo hi b)
  | .or a b => overlay (· || ·) (guardRunsI env lo hi a) (guardRunsI env lo hi b)
  | .not a => (guardRunsI env lo hi a).map fun r => ⟨r.lo, r.hi, !r.val⟩

theorem guardRunsI_ok (env : List ℤ) (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) :
    ∀ (g : Guard), ∀ r ∈ guardRunsI env lo hi g, r.Ok
  | .affine a strict => atomRunsI_ok lo hi hl hh _
  | .integer a b strict =>
    overlay_ok _ _ _ (integerRunsI_ok env lo hi hl hh a) (integerRunsI_ok env lo hi hl hh b)
  | .and a b => overlay_ok _ _ _ (guardRunsI_ok env lo hi hl hh a) (guardRunsI_ok env lo hi hl hh b)
  | .or a b => overlay_ok _ _ _ (guardRunsI_ok env lo hi hl hh a) (guardRunsI_ok env lo hi hl hh b)
  | .not a => by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact guardRunsI_ok env lo hi hl hh a x hx

theorem guardRunsI_toRun (env : List ℤ) (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) :
    ∀ (g : Guard), (guardRunsI env lo hi g).map R.toRun =
      GExpr.HeadCompile.Kernel.guardRuns env lo.toRat hi.toRat g
  | .affine a strict => by
    simp only [guardRunsI, GExpr.HeadCompile.Kernel.guardRuns]
    exact atomRunsI_toRun lo hi hl hh _ _ (thrI_rep a env 0 strict)
  | .integer a b strict => by
    simp only [guardRunsI, GExpr.HeadCompile.Kernel.guardRuns]
    rw [overlay_toRun _ _ _ (integerRunsI_ok env lo hi hl hh a) (integerRunsI_ok env lo hi hl hh b),
      integerRunsI_toRun env lo hi hl hh a, integerRunsI_toRun env lo hi hl hh b]
  | .and a b => by
    simp only [guardRunsI, GExpr.HeadCompile.Kernel.guardRuns]
    rw [overlay_toRun _ _ _ (guardRunsI_ok env lo hi hl hh a) (guardRunsI_ok env lo hi hl hh b),
      guardRunsI_toRun env lo hi hl hh a, guardRunsI_toRun env lo hi hl hh b]
  | .or a b => by
    simp only [guardRunsI, GExpr.HeadCompile.Kernel.guardRuns]
    rw [overlay_toRun _ _ _ (guardRunsI_ok env lo hi hl hh a) (guardRunsI_ok env lo hi hl hh b),
      guardRunsI_toRun env lo hi hl hh a, guardRunsI_toRun env lo hi hl hh b]
  | .not a => by
    simp only [guardRunsI, GExpr.HeadCompile.Kernel.guardRuns]
    rw [← guardRunsI_toRun env lo hi hl hh a, List.map_map, List.map_map]
    rfl

end CatalanCore.Uniform.Content.Generic.UR.IntEval
