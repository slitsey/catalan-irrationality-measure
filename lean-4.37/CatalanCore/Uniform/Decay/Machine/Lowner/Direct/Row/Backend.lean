module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Certificates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Endpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box

/-- Factory soundness may use the already checked algebra/trace/phase/value
layout. Guard once at the producer adapter boundary; RowData stays pure data. -/
def guardedCheckers
    (cacheCheck : CertifiedRowData → Bool)
    (valueCheck : (r : CertifiedRowData) → Fin r.format.values.leaves.length → Bool)
    (valueSound : ∀ r,cacheCheck r=true → r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true →
      ValuesSound r.format r.lo r.hi r.intervals (valueCheck r))
    (periodCheck : CertifiedRowData → Bool)
    (periodSound : ∀ r,cacheCheck r=true → r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true →
      periodCheck r=true → ExactSolution r.format r.lo r.hi) : CertifiedCheckers :=
  checkersWithCache cacheCheck
    (fun r j => r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval && valueCheck r j)
    (by
      intro r hcache j hj x hx hr
      have hs : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true ∧ valueCheck r j=true := by
        simpa only [Bool.and_eq_true] using hj
      exact valueSound r hcache hs.1 j hs.2 x hx hr)
    (fun r => r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval && periodCheck r)
    (by
      intro r hcache hc
      have hs : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true ∧ periodCheck r=true := by
        simpa only [Bool.and_eq_true] using hc
      exact periodSound r hcache hs.1 hs.2)

#print axioms guardedCheckers
end CatalanCore.Uniform.Decay.Machine.Direct
