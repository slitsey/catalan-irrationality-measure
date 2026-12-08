module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Planes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Helpers.Choices
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Bindings
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row10
open Lowner
open CatalanCore.Uniform.Decay.Class
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def helperSlots : List (Nat×Nat) := [(0,0),(1,0),(2,0)]
def parameters : List Nat := List.range' 1 4
noncomputable def parameterDesigns (a : Nat) (hp : a∈parameters) : ClassDRationalDesign :=
  Lowner.Rows.row10Design a 1 (Helpers.mem_range_from_one hp).1 (Helpers.mem_range_from_one hp).2 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))
theorem helperSlots_checked : Helpers.choicesCheck parameters parameterDesigns helperSlots=true := by
  decide +kernel
theorem helperSlots_for_parameter (a : Nat) (ha : 1≤a) (hb : a≤4) :
    Helpers.tableCheck (Lowner.Rows.row10Design a 1 ha hb (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))) helperSlots=true :=
  Helpers.choicesCheck_sound parameters parameterDesigns helperSlots helperSlots_checked a (Helpers.range_from_one_mem ha hb)

#print axioms helperSlots_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row10
