module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Certificate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Data
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct

/-- The fixed pure-data instantiation used by the one emitter and every row. -/
abbrev CertifiedRowData := RowData PeriodCertificate IntegralCertificate
abbrev CertifiedCheckers := Checkers PeriodCertificate IntegralCertificate

namespace CertifiedRowData
abbrev check (r : CertifiedRowData) (kernel : CertifiedCheckers) : Bool := RowData.check r kernel

theorem curve_of_check (r : CertifiedRowData) (kernel : CertifiedCheckers)
    (hc : r.check kernel=true) :
    Nonempty (Lowner.Rows.SolvingCurve r.design (r.rate : ℝ) (r.rho : ℝ)) :=
  RowData.curve_of_check r kernel hc
end CertifiedRowData

#print axioms CertifiedRowData.curve_of_check
end CatalanCore.Uniform.Decay.Machine.Direct
