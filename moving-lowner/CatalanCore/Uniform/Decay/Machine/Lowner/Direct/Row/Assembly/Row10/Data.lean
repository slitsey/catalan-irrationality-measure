module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row10Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row10
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row10
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

noncomputable abbrev data : CertifiedRowData := RowCases.Row10Ends.row a ha hb (HelperTables.Row10.helperSlots_for_parameter a ha hb)

theorem design_eq : (data a ha hb).design=(Rows.row10Design a 1 ha hb one_ne_zero unit_ne_neg_one) := rfl

theorem rate_eq : ContentBounds.row10.rateRat=Lowner.Banded.Root.Row10.rate := by decide +kernel

theorem rho_eq : ContentBounds.row10.rhoRat=Lowner.Banded.Root.Row10.rho := by decide +kernel

theorem withBounds_eq : (data a ha hb).withBounds ContentBounds.row10=(data a ha hb) := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

theorem measure_of_checked (hc : (data a ha hb).check checkers=true) :
    ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(669.271:ℝ)) < |(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2)-(p:ℝ)/q| :=
  Content.Row10.measure_of_check a ha hb (data a ha hb) checkers (design_eq a ha hb) (by rw [withBounds_eq]; exact hc)

#print axioms design_eq
#print axioms measure_of_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row10
