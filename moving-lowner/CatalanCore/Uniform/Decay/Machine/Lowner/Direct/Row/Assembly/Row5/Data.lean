module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row5Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row5
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row5
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row5
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

noncomputable abbrev data : CertifiedRowData := RowCases.Row5Ends.row s hs (HelperTables.Row5.helperSlots_for_parameter s hs)

theorem design_eq : (data s hs).design=(Rows.row5Design s hs) := rfl

theorem rate_eq : ContentBounds.row5.rateRat=Lowner.Banded.Root.Row5.rate := by decide +kernel

theorem rho_eq : ContentBounds.row5.rhoRat=Lowner.Banded.Root.Row5.rho := by decide +kernel

theorem withBounds_eq : (data s hs).withBounds ContentBounds.row5=(data s hs) := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

theorem measure_of_checked (hc : (data s hs).check checkers=true) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.047 : ℝ)) < |(if s = 1/3 then chi3L2 + 2 * Real.pi ^ 2 / 27 else chi3L2 - 2 * Real.pi ^ 2 / 27) - (p:ℝ)/q| :=
  Content.Row5.measure_of_check s hs (data s hs) checkers (design_eq s hs) (by rw [withBounds_eq]; exact hc)

#print axioms design_eq
#print axioms measure_of_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row5
