module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row18OfNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Content.Row18
open Lowner Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem measure_of_check  {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=(Rows.row18Design)) (hc : (r.withBounds ContentBounds.row18).check kernel=true) :
        ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(149.965:ℝ)) < |((riemannZeta 3).re + Real.pi^2/6)-(p:ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row18 hdesign Rows.row18_measure_of_numbers hc
#print axioms measure_of_check
end CatalanCore.Uniform.Decay.Machine.Direct.Content.Row18
