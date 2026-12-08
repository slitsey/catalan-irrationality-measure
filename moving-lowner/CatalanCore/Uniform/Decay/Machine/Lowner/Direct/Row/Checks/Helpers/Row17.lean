module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Cases.Row17
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Tables.Row17
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Endpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row17
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
noncomputable def rows : Fin 1 → CertifiedRowData := ![
  RowCases.Row17.row  (HelperTables.Row17.helperSlots_checked)]
theorem endpoint_layout_checked : (List.finRange 1).all
    (fun i => EndpointSyntax.check (rows i).format (rows i).program (rows i).endpoint)=true := by
  decide +kernel
#print axioms endpoint_layout_checked
end CatalanCore.Uniform.Decay.Machine.Direct.HelperChecks.Row17
