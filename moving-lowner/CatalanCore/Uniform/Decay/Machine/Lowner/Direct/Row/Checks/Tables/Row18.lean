module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Helpers.Choices
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Bindings
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.HigherGeometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row18
open Lowner
open CatalanCore.Uniform.Decay.Class
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def helperSlots : List (Nat×Nat) := [(0,0),(1,0),(2,1)]
theorem helperSlots_checked : Helpers.tableCheck (Lowner.Rows.row18Design) helperSlots=true := by
  decide +kernel

#print axioms helperSlots_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row18
