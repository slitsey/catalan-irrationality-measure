module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row13InnerEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row13Inner
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row13Inner
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

noncomputable abbrev data : CertifiedRowData := RowCases.Row13InnerEnds.row a ha hb (HelperTables.Row13Inner.helperSlots_for_parameter a ha hb)

theorem design_eq : (data a ha hb ).design=(Rows.row13Design a ha hb) := rfl

theorem rate_eq : ContentBounds.row13Inner.rateRat=Lowner.Banded.Root.Row13Inner.rate := by decide +kernel

theorem rho_eq : ContentBounds.row13Inner.rhoRat=Lowner.Banded.Root.Row13Inner.rho := by decide +kernel

theorem withBounds_eq : (data a ha hb ).withBounds ContentBounds.row13Inner=(data a ha hb ) := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

#print axioms design_eq
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
