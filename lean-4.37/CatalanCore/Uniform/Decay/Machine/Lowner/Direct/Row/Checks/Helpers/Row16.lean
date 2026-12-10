module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row16
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row16
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Endpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row16
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable def rows : Fin 1 → CertifiedRowData := ![
  RowCases.Row16.row  (HelperTables.Row16.helperSlots_checked)]
theorem endpoint_layout_checked : (List.finRange 1).all
    (fun i => EndpointSyntax.check (rows i).format (rows i).program (rows i).endpoint)=true := by
  decide +kernel
#print axioms endpoint_layout_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row16
