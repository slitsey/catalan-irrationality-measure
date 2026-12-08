module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Helpers.Choices
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Bindings
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row14
open Lowner
open CatalanCore.Uniform.Decay.Class
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def helperSlots : List (Nat×Nat) := [(0,0),(1,0),(2,0)]
def parameters : List ℚ := [1/4,3/4]
noncomputable def parameterDesigns (s : ℚ) (hp : s∈parameters) : ClassDRationalDesign :=
  Lowner.Rows.row14Design s (Helpers.mem_two_cases hp)
theorem helperSlots_checked : Helpers.choicesCheck parameters parameterDesigns helperSlots=true := by
  decide +kernel
theorem helperSlots_for_parameter (s : ℚ) (hs : s=1/4 ∨ s=3/4) :
    Helpers.tableCheck (Lowner.Rows.row14Design s hs) helperSlots=true :=
  Helpers.choicesCheck_sound parameters parameterDesigns helperSlots helperSlots_checked s (Helpers.two_cases_mem hs)

#print axioms helperSlots_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row14
