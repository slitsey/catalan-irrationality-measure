module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.OfNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Content.Row6
open Lowner Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem measure_of_check (s : ℚ) (hs : s=1/3 ∨ s=2/3) {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=(Rows.row6Design s 1 hs one_ne_zero unit_ne_neg_one)) (hc : (r.withBounds ContentBounds.row6).check kernel=true) :
        ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(16.720:ℝ)) < |(chi3L2+(if s=1/3 then (1/9+2*(T:ℝ)/27) else -(1/9+2*(T:ℝ)/27))*Real.pi^2)-(p:ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row6 hdesign (Rows.row6_measure_of_numbers s hs) hc
#print axioms measure_of_check
end CatalanCore.Uniform.Decay.Machine.Direct.Content.Row6
