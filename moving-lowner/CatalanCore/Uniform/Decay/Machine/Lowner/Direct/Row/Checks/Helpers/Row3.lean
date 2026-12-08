module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row3
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row3
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Endpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row3
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable def rows : Fin 2 → CertifiedRowData := ![
  RowCases.Row3.row (1/3) (Or.inl rfl) (HelperTables.Row3.helperSlots_for_parameter (1/3) (Or.inl rfl)),
  RowCases.Row3.row (2/3) (Or.inr rfl) (HelperTables.Row3.helperSlots_for_parameter (2/3) (Or.inr rfl))]
theorem endpoint_layout_checked : (List.finRange 2).all
    (fun i => EndpointSyntax.check (rows i).format (rows i).program (rows i).endpoint)=true := by
  decide +kernel
#print axioms endpoint_layout_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row3
