module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Rate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class

theorem measure_of_scientific_parts (r : CertifiedRowData) (s : ScientificBounds)
    {D : ClassDRationalDesign} (hd : r.design=D) {Claim : Prop}
    (hrate : r.rate=s.rateRat) (hrho : r.rho=s.rhoRat)
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (cache : checkers.cacheCheck r=true) (values : valuesCheck (checkers.valueCheck r)=true)
    (period : checkers.periodCheck r=true) (rate : RateAtSolutions r program)
    (content : ∀N : Numbers D,RateCheck N s.rateReal s.rhoReal→Claim) : Claim := by
  subst D
  obtain ⟨N,hN⟩ := numbers_rate_of_parts r program cache values period rate
  apply content N
  rw [←s.rate_cast,←s.rho_cast,←hrate,←hrho]
  exact hN

#print axioms measure_of_scientific_parts
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
