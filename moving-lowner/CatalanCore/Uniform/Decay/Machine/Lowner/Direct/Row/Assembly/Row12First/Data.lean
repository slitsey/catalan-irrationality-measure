module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row12FirstEnds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Row12First
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row12First
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
open Lowner Lowner.Numbers.Box Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

noncomputable abbrev data : CertifiedRowData := RowCases.Row12FirstEnds.row a ha hb (HelperTables.Row12First.helperSlots_for_parameter a ha hb)

theorem design_eq : (data a ha hb ).design=(Rows.row12Design a ha hb) := rfl

theorem rate_eq : ContentBounds.row12First.rateRat=Lowner.Banded.Root.Row12First.rate := by decide +kernel

theorem rho_eq : ContentBounds.row12First.rhoRat=Lowner.Banded.Root.Row12First.rho := by decide +kernel

theorem withBounds_eq : (data a ha hb ).withBounds ContentBounds.row12First=(data a ha hb ) := by
  unfold RowData.withBounds
  rw [rate_eq,rho_eq]
  rfl

#print axioms design_eq
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
