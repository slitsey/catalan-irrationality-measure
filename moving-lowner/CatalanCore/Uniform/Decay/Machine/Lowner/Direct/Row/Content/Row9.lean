module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.OfNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Content.Row9
open Lowner Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem measure_of_check (a : ℕ) (ha : 1≤a) (hb : a≤4) {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=(Rows.row9Design a ha hb)) (hc : (r.withBounds ContentBounds.row9).check kernel=true) :
        ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(414.642 : ℝ)) < |(hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2 / 2) - (p:ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row9 hdesign (Rows.row9_measure_of_numbers a ha hb) hc
#print axioms measure_of_check
end CatalanCore.Uniform.Decay.Machine.Direct.Content.Row9
