module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.OfNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Content.Row7
open Lowner Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem third_measure_of_check {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=Rows.row7Design (1/3) (Or.inl rfl))
    (hc : (r.withBounds ContentBounds.row7).check kernel=true) :
        ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (1/6) - (p : ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row7 hdesign Rows.row7Third_measure_of_numbers hc
#print axioms third_measure_of_check
theorem twoThirds_measure_of_check {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=Rows.row7Design (2/3) (Or.inr rfl))
    (hc : (r.withBounds ContentBounds.row7).check kernel=true) :
        ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (5/6) - (p : ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row7 hdesign Rows.row7TwoThirds_measure_of_numbers hc
#print axioms twoThirds_measure_of_check
end CatalanCore.Uniform.Decay.Machine.Direct.Content.Row7
