module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Planes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Helpers.Choices
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Bindings
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row6
open Lowner
open CatalanCore.Uniform.Decay.Class
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def helperSlots : List (Nat×Nat) := [(0,0),(1,0),(2,0)]
def parameters : List ℚ := [1/3,2/3]
noncomputable def parameterDesigns (s : ℚ) (hp : s∈parameters) : ClassDRationalDesign :=
  Lowner.Rows.row6Design s 1 (Helpers.mem_two_cases hp) (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))
theorem helperSlots_checked : Helpers.choicesCheck parameters parameterDesigns helperSlots=true := by
  decide +kernel
theorem helperSlots_for_parameter (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    Helpers.tableCheck (Lowner.Rows.row6Design s 1 hs (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))) helperSlots=true :=
  Helpers.choicesCheck_sound parameters parameterDesigns helperSlots helperSlots_checked s (Helpers.two_cases_mem hs)

#print axioms helperSlots_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperTables.Row6
