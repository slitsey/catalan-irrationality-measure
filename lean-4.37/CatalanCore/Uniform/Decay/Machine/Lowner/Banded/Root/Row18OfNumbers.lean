module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Higher18
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row18
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class
theorem row18_measure_of_numbers (n : Numbers row18Design) 
    (hRate : Banded.Root.RateCheck n 3.683006 7.34852) :
    ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(149.965:ℝ)) < |((riemannZeta 3).re + Real.pi^2/6)-(p:ℝ)/q| := by
  exact row18_measure_of_charge n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row18_measure_of_numbers
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows

