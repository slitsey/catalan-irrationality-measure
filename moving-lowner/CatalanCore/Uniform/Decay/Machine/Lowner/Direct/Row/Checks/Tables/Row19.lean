module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Helpers.Choices
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Bindings
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.HigherGeometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row19
open Lowner
open CatalanCore.Uniform.Decay.Class
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def helperSlots : List (Nat×Nat) := [(0,0),(0,1),(1,2)]
theorem helperSlots_checked : Helpers.tableCheck (Lowner.Rows.row19Design) helperSlots=true := by
  decide +kernel

#print axioms helperSlots_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row19
