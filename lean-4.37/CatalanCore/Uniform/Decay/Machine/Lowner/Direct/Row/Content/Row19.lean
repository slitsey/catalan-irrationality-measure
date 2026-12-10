module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row19OfNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Content.Row19
open Lowner Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem measure_of_check  {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=(Rows.row19Design)) (hc : (r.withBounds ContentBounds.row19).check kernel=true) :
        ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(53.661:ℝ)) < |((riemannZeta 3).re - Real.pi^4/30)-(p:ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row19 hdesign Rows.row19_measure_of_numbers hc
#print axioms measure_of_check
end CatalanCore.Uniform.Decay.Machine.Direct.Content.Row19
