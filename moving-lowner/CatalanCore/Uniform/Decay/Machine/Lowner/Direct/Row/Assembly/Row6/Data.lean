module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row6Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row6
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row6
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row6
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

noncomputable abbrev data : CertifiedRowData := RowCases.Row6Ends.row s hs (HelperTables.Row6.helperSlots_for_parameter s hs)

theorem design_eq : (data s hs).design=(Rows.row6Design s 1 hs one_ne_zero unit_ne_neg_one) := rfl

theorem rate_eq : ContentBounds.row6.rateRat=Lowner.Banded.Root.Row6.rate := by decide +kernel

theorem rho_eq : ContentBounds.row6.rhoRat=Lowner.Banded.Root.Row6.rho := by decide +kernel

theorem withBounds_eq : (data s hs).withBounds ContentBounds.row6=(data s hs) := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

theorem measure_of_checked (hc : (data s hs).check checkers=true) :
    ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(16.720:ℝ)) < |(chi3L2+(if s=1/3 then (1/9+2*(T:ℝ)/27) else -(1/9+2*(T:ℝ)/27))*Real.pi^2)-(p:ℝ)/q| :=
  Content.Row6.measure_of_check s hs (data s hs) checkers (design_eq s hs) (by rw [withBounds_eq]; exact hc)

#print axioms design_eq
#print axioms measure_of_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row6
