module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Higher19
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row19
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class
theorem row19_measure_of_numbers (n : Numbers row19Design) 
    (hRate : Banded.Root.RateCheck n 3.658698 7.38254) :
    ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(53.661:ℝ)) < |((riemannZeta 3).re - Real.pi^4/30)-(p:ℝ)/q| := by
  exact row19_measure_of_charge n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row19_measure_of_numbers
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows

