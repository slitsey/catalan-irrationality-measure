module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightArithmetic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

def alternatingSum : List ℤ → ℤ
  | [] => 0
  | a::cs => a-alternatingSum cs

def endpointRaw (p : Kernel.Poly) (start : Bool) : ℤ×ℤ :=
  let read := fun x => readIntegers p.width p.count x
  let value := fun cs => if start then (-1:ℤ)^p.pole*alternatingSum cs else cs.sum
  (value (read p.packed.1),value (read p.packed.2))

def pairL1 (z : ℤ×ℤ) : ℕ := z.1.natAbs+z.2.natAbs
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
