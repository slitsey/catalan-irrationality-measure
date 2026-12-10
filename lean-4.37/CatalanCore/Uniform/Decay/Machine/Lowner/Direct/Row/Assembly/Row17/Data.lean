module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row17Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row17
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row17
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false


noncomputable abbrev data : CertifiedRowData := RowCases.Row17Ends.row  (HelperTables.Row17.helperSlots_checked)

theorem design_eq : data.design=(Rows.row17Design) := rfl

theorem rate_eq : ContentBounds.row17.rateRat=Lowner.Banded.Root.Row17.rate := by decide +kernel

theorem rho_eq : ContentBounds.row17.rhoRat=Lowner.Banded.Root.Row17.rho := by decide +kernel

theorem withBounds_eq : data.withBounds ContentBounds.row17=data := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

theorem measure_of_checked (hc : data.check checkers=true) :
    ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(5.654:ℝ)) < |(riemannZeta 3).re-(p:ℝ)/q| :=
  Content.Row17.measure_of_check data checkers design_eq (by rw [withBounds_eq]; exact hc)

#print axioms design_eq
#print axioms measure_of_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
