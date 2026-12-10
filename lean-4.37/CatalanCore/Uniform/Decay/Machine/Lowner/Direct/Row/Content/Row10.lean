module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Content.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.OfNumbers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Content.Row10
open Lowner Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem measure_of_check (a : ℕ) (ha : 1≤a) (hb : a≤4) {P I : Type} (r : RowData P I) (kernel : Checkers P I)
    (hdesign : r.design=(Rows.row10Design a 1 ha hb one_ne_zero unit_ne_neg_one)) (hc : (r.withBounds ContentBounds.row10).check kernel=true) :
        ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(669.271:ℝ)) < |(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2)-(p:ℝ)/q| :=
  r.measure_of_scientific_design_check kernel ContentBounds.row10 hdesign (Rows.row10_measure_of_numbers a ha hb) hc
#print axioms measure_of_check
end CatalanCore.Uniform.Decay.Machine.Direct.Content.Row10
