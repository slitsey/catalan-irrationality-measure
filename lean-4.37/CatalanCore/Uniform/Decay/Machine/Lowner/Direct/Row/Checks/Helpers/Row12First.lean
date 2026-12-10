module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row12First
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row12First
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Endpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row12First
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable def rows : Fin 4 → CertifiedRowData := ![
  RowCases.Row12First.row 1 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true)) (HelperTables.Row12First.helperSlots_for_parameter 1 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))),
  RowCases.Row12First.row 2 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true)) (HelperTables.Row12First.helperSlots_for_parameter 2 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))),
  RowCases.Row12First.row 3 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true)) (HelperTables.Row12First.helperSlots_for_parameter 3 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))),
  RowCases.Row12First.row 4 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true)) (HelperTables.Row12First.helperSlots_for_parameter 4 (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true)))]
theorem endpoint_layout_checked : (List.finRange 4).all
    (fun i => EndpointSyntax.check (rows i).format (rows i).program (rows i).endpoint)=true := by
  decide +kernel
#print axioms endpoint_layout_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row12First
