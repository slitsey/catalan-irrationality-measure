module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row8Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row8
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row8
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row8
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

noncomputable abbrev data : CertifiedRowData := RowCases.Row8Ends.row a ha hb (HelperTables.Row8.helperSlots_for_parameter a ha hb)

theorem design_eq : (data a ha hb).design=(Rows.row8Design a ha hb) := rfl

theorem rate_eq : ContentBounds.row8.rateRat=Lowner.Banded.Root.Row8.rate := by decide +kernel

theorem rho_eq : ContentBounds.row8.rhoRat=Lowner.Banded.Root.Row8.rho := by decide +kernel

theorem withBounds_eq : (data a ha hb).withBounds ContentBounds.row8=(data a ha hb) := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

theorem measure_of_checked (hc : (data a ha hb).check checkers=true) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.607 : ℝ)) < |(hurwitzTail2 ((a:ℚ)/5) - CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p:ℝ)/q| :=
  Content.Row8.measure_of_check a ha hb (data a ha hb) checkers (design_eq a ha hb) (by rw [withBounds_eq]; exact hc)

#print axioms design_eq
#print axioms measure_of_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row8
