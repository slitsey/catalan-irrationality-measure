module

public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
public import CatalanCore.Uniform.Content.Generic.UR.GExprCoreCombinators
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL GuardedDensity

private theorem armAtomCore (X : ℚ) (g : RootAtom) : GGuardCore (armGAtom g) X := by
  constructor
  · cases g.strict <;>
      simp [armGAtom, Guard.ZeroTies, Affine.GuardTie, Coeff.eval, ICoeff.eval]
  · exact fun _ _ => ⟨0, fun _ _ _ _ _ => trivial⟩

private theorem armTrueCore (X : ℚ) : GGuardCore armGTrue X :=
  ⟨⟨trivial, trivial⟩, fun _ _ => ⟨0, fun _ _ _ _ _ => ⟨trivial, trivial⟩⟩⟩

private theorem armAllCore (X : ℚ) (gs : List Guard) (h : ∀ g ∈ gs, GGuardCore g X) :
    GGuardCore (armGAll gs) X := by
  induction gs with
  | nil => exact armTrueCore X
  | cons g gs ih =>
    exact GGuardCore.and (h g List.mem_cons_self) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem armFloorCore (X : ℚ) (s : LownerCutSource) (k : ℤ) :
    GGuardCore (armGFloorGuard s k) X := by
  have hTie : (armGSourceFloor s).ZeroTies [] := by
    simp [armGSourceFloor, IExpr.ZeroTies, Affine.FloorTie, Coeff.eval, ICoeff.eval]
  refine ⟨⟨⟨hTie, trivial⟩, ⟨trivial, hTie⟩⟩, ?_⟩
  intro b hb
  obtain ⟨B, hB⟩ := IExpr.exists_compact_bound (armGSourceFloor s) [] b (X : ℝ) hb
  refine ⟨B, fun K hK x hx hxX => ?_⟩
  have h := abs_le.mp (hB x hx hxX)
  have hl : -(B : ℤ) ≤ (armGSourceFloor s).cont [] x := by exact_mod_cast h.1
  have hu : (armGSourceFloor s).cont [] x ≤ (B : ℤ) := by exact_mod_cast h.2
  have hbnd : (armGSourceFloor s).FloorBound K [] x := by
    unfold armGSourceFloor IExpr.FloorBound
    simp only [armGSourceFloor, IExpr.cont] at hl hu
    have hKB : (B : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    exact ⟨(neg_le_neg hKB).trans hl, hu.trans hKB⟩
  exact ⟨⟨hbnd, trivial⟩, ⟨trivial, hbnd⟩⟩

private theorem armWindowCore (X lo hi : ℚ) : GGuardCore (armGWindow lo hi) X :=
  GGuardCore.and (armAtomCore X _) (armAtomCore X _)

private theorem armIndexGuardCore (X : ℚ) (a : LownerArmClass) (i : LownerFormulaIndex) :
    GGuardCore (armGIndexGuard a i) X := by
  refine GGuardCore.and (armWindowCore X _ _) (GGuardCore.and (armAllCore X _ ?_) (armAllCore X _ ?_))
  · intro g hg
    obtain ⟨atom, _, rfl⟩ := List.mem_map.mp hg
    exact armAtomCore X atom
  · intro g hg
    obtain ⟨⟨s, k⟩, _, rfl⟩ := List.mem_map.mp hg
    exact armFloorCore X s k

private theorem armMaxListCore (X : ℚ) (hX : 0 < X) (fs : List Form) :
    GExprCore (armGMax fs) X := by
  induction fs with
  | nil => exact GExprCore.zero X hX
  | cons f fs ih =>
    cases fs with
    | nil => exact GExprCore.affine X hX f.u f.v
    | cons g fs => exact GExprCore.max (GExprCore.affine X hX f.u f.v) ih

private theorem armIndexCore (X : ℚ) (hX : 0 < X) (a : LownerArmClass) (debit : ℚ)
    (i : LownerFormulaIndex) (view : LownerCutGroups) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    GExprCore (armGIndex a debit i view heads sources) X :=
  GExprCore.choose (armIndexGuardCore X a i) (armMaxListCore X hX _) (GExprCore.zero X hX)

private theorem armLowCore (X : ℚ) (hX : 0 < X) (lo debit : ℚ) :
    GExprCore (armGLow lo debit) X :=
  GExprCore.choose (armWindowCore X _ _) (GExprCore.affine X hX _ _) (GExprCore.zero X hX)

private theorem armGExprCore_of_pos (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (X : ℚ) (hX : 0 < X) : GExprCore (armGExpr D M u) X := by
  unfold armGExpr
  split
  · unfold armGSimple
    dsimp only
    refine GExprCore.add (armLowCore X hX _ _) (GExprCore.sum X hX _ ?_)
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact armIndexCore X hX _ _ _ _ _ _
  · unfold armGHigher
    dsimp only
    refine GExprCore.add (armLowCore X hX _ _) (GExprCore.sum X hX _ ?_)
    intro e he
    obtain ⟨⟨mask, group⟩, _, rfl⟩ := List.mem_map.mp he
    dsimp only
    split
    · exact GExprCore.zero X hX
    · refine GExprCore.sum X hX _ ?_
      intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact armIndexCore X hX _ _ _ _ _ _

/-- All arm floor sites are bounded on compact physical intervals. Zero offsets
give stable ties and the same bounded envelope in both interpretations. -/
noncomputable def armGExpr_wfCore (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (X : ℚ) (hX : 0 < X) : (armGExpr D M u).WFCore X :=
  (armGExprCore_of_pos D M u X hX).toWFCore hX fun n p hn _ => armGExpr_disc_eq D M u n p hn

end CatalanCore.Uniform.Content.Generic.UR
