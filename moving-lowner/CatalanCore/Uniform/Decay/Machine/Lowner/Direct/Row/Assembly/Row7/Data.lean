module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row7Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row7
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row7
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

noncomputable abbrev data : CertifiedRowData := RowCases.Row7Ends.row s hs (HelperTables.Row7.helperSlots_for_parameter s hs)

theorem design_eq : (data s hs).design=Rows.row7Design s hs := rfl

theorem rate_eq : ContentBounds.row7.rateRat=Lowner.Banded.Root.Row7.rate := by decide +kernel

theorem rho_eq : ContentBounds.row7.rhoRat=Lowner.Banded.Root.Row7.rho := by decide +kernel

theorem withBounds_eq : (data s hs).withBounds ContentBounds.row7=(data s hs) := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

theorem third_measure_of_checked (hc : (data (1/3) (Or.inl rfl)).check checkers=true) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (1/6) - (p : ℝ)/q| :=
  Content.Row7.third_measure_of_check (data (1/3) (Or.inl rfl)) checkers (design_eq (1/3) (Or.inl rfl)) (by rw [withBounds_eq]; exact hc)

#print axioms third_measure_of_checked

theorem twoThirds_measure_of_checked (hc : (data (2/3) (Or.inr rfl)).check checkers=true) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (5/6) - (p : ℝ)/q| :=
  Content.Row7.twoThirds_measure_of_check (data (2/3) (Or.inr rfl)) checkers (design_eq (2/3) (Or.inr rfl)) (by rw [withBounds_eq]; exact hc)

#print axioms twoThirds_measure_of_checked

#print axioms design_eq
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row7
