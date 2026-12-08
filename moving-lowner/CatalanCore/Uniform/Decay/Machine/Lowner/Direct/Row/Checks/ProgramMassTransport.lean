module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CheckAssembly
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.MassTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux
open CatalanCore.Uniform.Decay.Class
theorem shapeMassCheck_of_geometry {D : ClassDRationalDesign} (s : DesignShape D)
    (g : GeometryFormat) (mass : ℚ) (he : 1+s.extension=g.e)
    (hm : 1+(g.e-1)/2=mass) : shapeMassCheck s mass=true := by
  unfold shapeMassCheck
  simp only [decide_eq_true_eq]
  calc
    1+s.extension/2 = 1+((1+s.extension)-1)/2 := by ring
    _ = mass := by rw [he]; exact hm
end CatalanCore.Uniform.Decay.Machine.Direct
