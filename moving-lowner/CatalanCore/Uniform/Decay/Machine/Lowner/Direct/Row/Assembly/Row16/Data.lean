module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row16Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row16
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row16
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row16
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false


noncomputable abbrev data : CertifiedRowData := RowCases.Row16Ends.row  (HelperTables.Row16.helperSlots_checked)

theorem design_eq : data.design=(Rows.row16Design) := rfl

theorem rate_eq : ContentBounds.row16.rateRat=Lowner.Banded.Root.Row16.rate := by decide +kernel

theorem rho_eq : ContentBounds.row16.rhoRat=Lowner.Banded.Root.Row16.rho := by decide +kernel

theorem withBounds_eq : data.withBounds ContentBounds.row16=data := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

theorem measure_of_checked (hc : data.check checkers=true) :
    ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(5.895:ℝ)) < |CatalanCore.Uniform.Zeta2FirstTale.zeta2-(p:ℝ)/q| :=
  Content.Row16.measure_of_check data checkers design_eq (by rw [withBounds_eq]; exact hc)

#print axioms design_eq
#print axioms measure_of_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row16
