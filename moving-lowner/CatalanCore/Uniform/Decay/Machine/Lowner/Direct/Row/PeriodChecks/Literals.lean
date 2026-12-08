module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PeriodLiterals
open SolveAux Lowner.Numbers.Box
def restoredLo (c : PeriodCertificate) (right : Bool) : Fin c.dimension → ℚ :=
  fun j => ((c.coordinates j).enclosure
    (RowPeriod.sourceLo c (if right then .right else .left))
    (RowPeriod.sourceHi c (if right then .right else .left))).value.lo
def restoredHi (c : PeriodCertificate) (right : Bool) : Fin c.dimension → ℚ :=
  fun j => ((c.coordinates j).enclosure
    (RowPeriod.sourceLo c (if right then .right else .left))
    (RowPeriod.sourceHi c (if right then .right else .left))).value.hi
end CatalanCore.Uniform.Decay.Machine.Direct.PeriodLiterals
