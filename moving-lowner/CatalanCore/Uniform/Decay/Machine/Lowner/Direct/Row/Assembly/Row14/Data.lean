module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row14Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row14
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row14
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)

noncomputable abbrev data : CertifiedRowData := RowCases.Row14Ends.row s hs (HelperTables.Row14.helperSlots_for_parameter s hs)

theorem design_eq : (data s hs).design=(Rows.row14Design s hs) := rfl

theorem rate_eq : ContentBounds.row14.rateRat=Lowner.Banded.Root.Row14.rate := by decide +kernel

theorem rho_eq : ContentBounds.row14.rhoRat=Lowner.Banded.Root.Row14.rho := by decide +kernel

theorem withBounds_eq : (data s hs).withBounds ContentBounds.row14=(data s hs) := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

theorem measure_of_checked (hc : (data s hs).check checkers=true) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(247.841 : ℝ)) < |(if s = 1/4 then 24 * CatalanLambda.Decay.catalanG + 13 * Real.pi ^ 2 / 6 else 24 * CatalanLambda.Decay.catalanG - 13 * Real.pi ^ 2 / 6) - (p:ℝ)/q| :=
  Content.Row14.measure_of_check s hs (data s hs) checkers (design_eq s hs) (by rw [withBounds_eq]; exact hc)

#print axioms design_eq
#print axioms measure_of_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
