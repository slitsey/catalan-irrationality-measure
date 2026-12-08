module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.OfNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Content.Row14
open Lowner Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem measure_of_check (s : ℚ) (hs : s=1/4 ∨ s=3/4) {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=(Rows.row14Design s hs)) (hc : (r.withBounds ContentBounds.row14).check kernel=true) :
        ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(247.841 : ℝ)) < |(if s = 1/4 then 24 * CatalanLambda.Decay.catalanG + 13 * Real.pi ^ 2 / 6 else 24 * CatalanLambda.Decay.catalanG - 13 * Real.pi ^ 2 / 6) - (p:ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row14 hdesign (Rows.row14_measure_of_numbers s hs) hc
#print axioms measure_of_check
end CatalanCore.Uniform.Decay.Machine.Direct.Content.Row14
