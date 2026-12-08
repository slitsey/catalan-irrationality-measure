module
public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Encode
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffinePlaneDescriptors
public import CatalanCore.Uniform.Content.Machine.OrderOneReduction
public import CatalanMeasure.CellCert.RawInts
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Encode
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.PlaneSymbolic
open Content.Generic.UR.GuardedDensity

deriving instance DecidableEq for GuardedAffineInterval
deriving instance DecidableEq for AffineDigit

/-- The single mode of a one-mode affine design. -/
def planeMode (A : TranslatedArmAffineDesign) : TranslatedArmMode := A.modes.headD ⟨0, []⟩

/-- The class of unit `u` in the single mode. -/
def planeCls (A : TranslatedArmAffineDesign) (u : ℕ) : PlaneSymbolic.LownerAffineClass :=
  PlaneSymbolic.lownerAffineClass A (planeMode A) u

theorem planeModes_single (A : TranslatedArmAffineDesign) (h : A.modes.length = 1) :
    A.modes = [planeMode A] := by
  unfold planeMode
  generalize A.modes = l at *
  match l, h with
  | [x], _ => rfl

/-- The generic template, on a one-mode design, with the class terms of unit `u` supplied. -/
theorem planeGenericTemplate_of_terms (A : TranslatedArmAffineDesign)
    (hM : A.modes = [planeMode A]) (u : ℕ) (ts : List GuardedAffineInterval)
    (h : planeGenericClassTerms (planeCls A u) = some ts) :
    planeGenericTemplate A u =
      .add (.add (armGSum (ts.map planeGInterval))
        (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩ ⟨-(armHigherDebit A.skeleton (planeMode A) : ℚ), .constant 1⟩))
        (.choose (translatedPeriodGuard (translatedClosedStart A.skeleton)) armGZero armGZero) := by
  unfold planeGenericTemplate planeGenericCounted
  rw [hM]
  simp only [List.map_cons, List.map_nil, List.foldl_nil, planeCls] at h ⊢
  simp only [h, Option.getD_some]

theorem planeMapM_of_map {α β : Type} (f : α → Option β) (l : List α) (r : List β)
    (h : l.map f = r.map some) : l.mapM f = some r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp at h
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.mapM_cons, h.1, ih r h.2]
      rfl

theorem planeGenericTable_of_reads (a : PlaneSymbolic.LownerAffineClass) (reads : List (PlaneSymSide × PlaneSymSide))
    (h : (planeGenericKeys a).map (planeGenericRead a) = reads.map some) :
    planeGenericTable a = some ((planeGenericKeys a).zip reads) := by
  unfold planeGenericTable
  rw [planeMapM_of_map _ _ _ h]
  rfl

theorem planeGenericRead_eq (a : PlaneSymbolic.LownerAffineClass) (n d : ℕ) (src : List (List AffineDigit))
    (hn : a.geometry.periods = n) (hd : PlaneSymbolic.affineDigitScale a * PlaneSymbolic.affineWeightDenominator a.terms = d)
    (hs : planeGenericSources a = src) :
    planeGenericRead a = planeSymWindowRead n d src := by
  funext k
  unfold planeGenericRead
  rw [hn, hd, hs]

/-- Class terms from a literal table. -/
theorem planeGenericClassTerms_of_table (a : PlaneSymbolic.LownerAffineClass) (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)))
    (ts : List GuardedAffineInterval)
    (hT : planeGenericTable a = some table)
    (hs : planeGenericClassTermsOfTable a table = ts) :
    planeGenericClassTerms a = some ts := by
  unfold planeGenericClassTerms
  rw [hT]
  simp only [Option.map_some, hs]

/-- The value of a one-mode design from its unit values. -/
theorem planeGenericValue_of_unitValues (A : TranslatedArmAffineDesign)
    (hM : A.modes = [planeMode A]) (us : List ℕ) (hu : lownerArmUnits A.shifts = us)
    (hres : unitResidues (lownerArmConductor A.shifts) = us)
    (hterms : ∀ u ∈ us, (planeGenericClassTerms (planeCls A u)).isSome = true)
    (vals : List ClosedExpr)
    (hU : List.Forall₂ (fun u v =>
      (planeGenericTemplate A u).integrateSparse (translatedWindow A.skeleton) = some v) us vals) :
    planeGenericValue A = some ((ClosedExpr.smul ((us.length : ℚ)⁻¹)
      (vals.foldr ClosedExpr.add ⟨0, [], [], [], []⟩)).collapseDigammaGrids) := by
  have hc : (A.modes.all (fun M => (lownerArmUnits A.shifts).all fun u =>
      (planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u)).isSome)) = true := by
    rw [hM, hu]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.mpr hterms
  unfold planeGenericValue
  rw [if_pos hc, ← classIntegrateSparseC_eq]
  have h := classIntegrateSparseC_of_unitValues (lownerArmConductor A.shifts)
    (planeGenericTemplate A) (translatedWindow A.skeleton) vals (by rw [hres]; exact hU)
  rw [hres] at h
  exact h

#print axioms planeGenericTemplate_of_terms
#print axioms planeGenericTable_of_reads
#print axioms planeGenericValue_of_unitValues
end CatalanCore.Uniform.ClassD
