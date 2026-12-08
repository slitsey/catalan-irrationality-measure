module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.OfNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Content.Row16
open Lowner Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem measure_of_check  {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=(Rows.row16Design)) (hc : (r.withBounds ContentBounds.row16).check kernel=true) :
        ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(5.895:ℝ)) < |CatalanCore.Uniform.Zeta2FirstTale.zeta2-(p:ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row16 hdesign Rows.row16_measure_of_numbers hc
#print axioms measure_of_check
end CatalanCore.Uniform.Decay.Machine.Direct.Content.Row16
