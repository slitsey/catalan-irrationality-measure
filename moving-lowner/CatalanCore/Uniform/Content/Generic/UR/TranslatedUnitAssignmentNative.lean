module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPolarNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPolarNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherEntryNative
import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPolar
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open Finset HOL GaussField Copied

/-- The ordinary uneliminated assignment law. All weights are constructed
from the native physical labels; no pivot normalization is present. -/
private theorem translatedUnitAssignment_native_of_cover
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n p : ℕ) [Fact p.Prime] (hn : 0<n) (deleted : List ℕ)
    (hUnits : ∀ a ∈ lownerActiveTerms (armNativePolarSource D),
      ¬p ∣ a.1.den ∧ ¬p ∣ ((armNativePolarSource D).netCoeff a.1 a.2).den)
    (hLarge : (armNativePolarParams D M n).heightFactor (armNativePolarSource D)*n < p^2)
    (hBulk : (armNativeFrame D M n deleted (betaGaussX p)).BulkRange p)
    (rowWeight colWeight : ℤ → ℕ)
    (hCover : ∀ (i j : Fin (armNativeFrame D M n deleted (betaGaussX p)).n),
      translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
        0 p (armHigherOrder D)
        ((armNativeFrame D M n deleted (betaGaussX p)).xs i)
        ((armNativeFrame D M n deleted (betaGaussX p)).ys j) ≤
      rowWeight ((armNativeFrame D M n deleted (betaGaussX p)).xs i) +
        colWeight ((armNativeFrame D M n deleted (betaGaussX p)).ys j)) :
    let F := armNativeFrame D M n deleted (betaGaussX p)
    ((-(((∑ i, rowWeight (F.xs i))+(∑ j, colWeight (F.ys j)) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  classical
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let rows := fun i : Fin F.n => -(rowWeight (F.xs i) : ℤ)
  let cols := fun j : Fin F.n => -(colWeight (F.ys j) : ℤ)
  have hedge (i j : Fin F.n) : ((rows i+cols j : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (F.lowner i j) := by
    have hv := native_polarCost_of (Fact.out : p.Prime) (gaussVal_padicVal p Unit)
      D hD M hM n (armHigherOrder D) hn (betaGaussX p) (betaGaussX_nonneg p) deleted
      (native_shared D M n) (fun _ ha => native_order_bound D ha) hUnits hLarge
      (Function.Embedding.refl (Fin F.n)) (Function.Embedding.refl (Fin F.n)) hBulk i j
    have h := (translatedLowner_negDebit_anti (hCover i j)).trans hv
    have he : rows i+cols j = -((rowWeight (F.xs i)+colWeight (F.ys j) : ℕ) : ℤ) := by
      dsimp [rows,cols]
      push_cast
      ring
    rw [he]
    exact h
  have hdet := lownerTranslated_assignment_bound (gaussVal p Unit) F.lowner rows cols hedge
  rw [armNativeValuation,dif_pos (Fact.out : p.Prime)]
  simpa only [rows,cols,Finset.sum_neg_distrib,←Nat.cast_sum,←Nat.cast_add,←neg_add] using hdet

#print axioms translatedUnitAssignment_native_of_cover
end CatalanCore.Uniform.Content.Generic.UR
