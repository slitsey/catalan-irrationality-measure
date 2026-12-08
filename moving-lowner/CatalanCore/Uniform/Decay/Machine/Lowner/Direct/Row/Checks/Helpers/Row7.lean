module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row7
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row7
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Endpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row7
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable def rows : Fin 2 → CertifiedRowData := ![
  RowCases.Row7.row (1/3) (Or.inl rfl) (HelperTables.Row7.helperSlots_for_parameter (1/3) (Or.inl rfl)),
  RowCases.Row7.row (2/3) (Or.inr rfl) (HelperTables.Row7.helperSlots_for_parameter (2/3) (Or.inr rfl))]
theorem endpoint_layout_checked : (List.finRange 2).all
    (fun i => EndpointSyntax.check (rows i).format (rows i).program (rows i).endpoint)=true := by
  decide +kernel
#print axioms endpoint_layout_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row7
