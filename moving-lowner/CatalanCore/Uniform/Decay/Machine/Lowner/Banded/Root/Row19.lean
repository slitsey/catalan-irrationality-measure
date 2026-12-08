module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Higher19
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class
/-- Kept separate from the other higher row to avoid its unrelated literal
kernel instance collision. -/
theorem row19_measure_of_charge (n : Numbers row19Design) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n 3.658698 7.38254) :
    ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(53.661:ℝ)) < |((riemannZeta 3).re - Real.pi^4/30)-(p:ℝ)/q| := by
  exact row19_measure_of_curve (Banded.Root.solvingCurve_of_charge n c 3.658698 7.38254 hRate)
#print axioms row19_measure_of_charge
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
