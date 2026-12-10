module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Program

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Program

def quadraticFactor {A : Type*} (o : Operations A) (a b w : A) : A :=
  o.normalize (o.add (o.add b (o.neg a)) (o.mul o.coordinate
    (o.add (o.mul (o.integer 2) (o.add a b)) (o.mul (o.integer (-4)) w))))

def quadraticPoint {A : Type*} (o : Operations A) (a b w : A) : A :=
  o.normalize (o.add w (o.mul o.coordinate (quadraticFactor o a b w)))

def quadraticDerivative {A : Type*} (o : Operations A) (a b w : A) : A :=
  o.normalize (o.add (o.add b (o.neg a)) (o.mul (o.mul (o.integer 2) o.coordinate)
    (o.add (o.mul (o.integer 2) (o.add a b)) (o.mul (o.integer (-4)) w))))

/- The node division uses the same exact Taylor identity as Program.transformedCoefficients,
with the path factor supplied by a general quadratic through two real anchors. -/
def quadraticTransformed {A : Type*} (o : Operations A) (cs : List (List A)) (a b w yw : A) : List A :=
  let x := o.coordinate
  let T := quadraticFactor o a b w
  let t := quadraticPoint o a b w
  let h0 := yTaylorCoefficients o 0 yw cs 0
  let h1 := yTaylorCoefficients o 1 yw cs 0
  let h2 := yTaylorCoefficients o 2 yw cs 0
  let h3 := yTaylorCoefficients o 3 yw cs 0
  let h4 := yTaylorCoefficients o 4 yw cs 0
  let j0 := nodeTaylor o t w h0
  let j1 := nodeTaylor o t w h1
  let result := [o.mul (o.pow T 2) j0.2.2,
    o.mul T (o.add j1.2.1 (o.mul (o.mul x T) j1.2.2)),
    horner o t h2,o.mul x (horner o t h3),o.mul (o.pow x 2) (horner o t h4)]
  result.map o.normalize

def quadraticRegular {A : Type*} (o : Operations A) (cs : List (List A)) (a b w : A) : List A :=
  let t := quadraticPoint o a b w
  cs.map (fun row => o.normalize (horner o t row))

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
