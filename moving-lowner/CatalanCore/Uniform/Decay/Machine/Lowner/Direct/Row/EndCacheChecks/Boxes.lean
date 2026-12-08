module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Check
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks
open SolveAux Lowner.Numbers.Box
 def boxLo (c : PeriodCertificate) (region : PeriodRegion) : Fin c.dimension→ℚ :=
  fun j=>((c.coordinates j).enclosure (RowPeriod.sourceLo c region) (RowPeriod.sourceHi c region)).value.lo
 def boxHi (c : PeriodCertificate) (region : PeriodRegion) : Fin c.dimension→ℚ :=
  fun j=>((c.coordinates j).enclosure (RowPeriod.sourceLo c region) (RowPeriod.sourceHi c region)).value.hi
 def boxCheck (c : PeriodCertificate) (region : PeriodRegion) (lo hi : Fin c.dimension→ℚ) : Bool :=
  (List.finRange c.dimension).all (fun j=>decide (boxLo c region j≤lo j ∧ lo j≤boxLo c region j ∧ boxHi c region j≤hi j ∧ hi j≤boxHi c region j))
 theorem imageLo_of_boxCheck (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (region : PeriodRegion) (lo hi : Fin r.period.dimension→ℚ)
    (hc : boxCheck r.period region lo hi=true) :
    RowPeriod.imageLo r hd region=fun j=>lo (Fin.cast hd.symm j) := by
  funext j
  have h := of_decide_eq_true (List.all_eq_true.mp hc (Fin.cast hd.symm j) (by simp))
  exact le_antisymm h.1 h.2.1
 theorem imageHi_of_boxCheck (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (region : PeriodRegion) (lo hi : Fin r.period.dimension→ℚ)
    (hc : boxCheck r.period region lo hi=true) :
    RowPeriod.imageHi r hd region=fun j=>hi (Fin.cast hd.symm j) := by
  funext j
  have h := of_decide_eq_true (List.all_eq_true.mp hc (Fin.cast hd.symm j) (by simp))
  exact le_antisymm h.2.2.1 h.2.2.2
#print axioms imageLo_of_boxCheck
#print axioms imageHi_of_boxCheck
end CatalanCore.Uniform.Decay.Machine.Direct.EndCacheChecks
