module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.Result
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12
open Lowner Lowner.Numbers.Box Lowner.Banded.Root Filter
open CatalanCore.Uniform.ClassD CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6
theorem measure (a : ℕ) (ha : 1≤a) (hb : a≤4) : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
    (q : ℝ)^(-(87.443 : ℝ)) < |(4 * hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2) - (p:ℝ)/q| :=
  Row12First.measure a ha hb
#print axioms measure
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12
