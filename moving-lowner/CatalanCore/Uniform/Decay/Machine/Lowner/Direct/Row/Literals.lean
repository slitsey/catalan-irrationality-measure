module
public import CatalanMeasure.CellCert.RawInts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Certificate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Structure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowLiterals
def useLayout {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (B : Lowner.Numbers.Box.BoxFormat D)
    (values : Lowner.Numbers.Box.ValueLayout B.dimension)
    (hJ : values.J=B.values.J) (hP : values.probeLeft=B.values.probeLeft) :
    Lowner.Numbers.Box.BoxFormat D :=
  { B with values := values, junction := hJ.trans B.junction, probe := hP.trans B.probe }
def frameLayout {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (f : RowFrame D) (values : Lowner.Numbers.Box.ValueLayout f.format.dimension)
    (hJ : values.J=f.format.values.J) (hP : values.probeLeft=f.format.values.probeLeft) : RowFrame D :=
  ⟨f.shape,useLayout f.format values hJ hP,⟨f.program.trace,f.program.phase⟩⟩
end CatalanCore.Uniform.Decay.Machine.Direct.RowLiterals
