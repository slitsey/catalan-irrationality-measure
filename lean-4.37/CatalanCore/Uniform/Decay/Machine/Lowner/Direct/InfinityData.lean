module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelOrder
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.InfinityInput
open SolveAux Lowner.Integrals Lowner.Numbers.Box Lowner.Numbers.Box.DivisionLists
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

def kernelBall (p : InfinityInput) (A : Arithmetic) (geometry : GeometryFormat) (parameters : Fin geometry.unknownCount → Ball)
    (m : ℕ) (t : Ball) : Ball :=
  A.homogeneous parameters
    (p.numTime A m t) (denTime A m t) geometry.kernel geometry.kernelDegree

theorem Encloses.kernelBall {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    {A : Arithmetic} (H : A.Sound) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (parameters : Fin B.dimension → Ball) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hparameters : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (p : InfinityInput) (hp : p.Encloses a h (InfinityFactors.fromData (B.family.data x)))
    (t : Ball) (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) :
    Ball.Encloses a h (p.kernelBall A B.geometry parameters m t)
      (fun s => ((InfinityFactors.fromData (B.family.data x)).homogeneousNumerator m
        (InfinityFactors.numeratorOrder (B.family.data x))
        ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ))).eval (s : ℂ)) := by
  let g := InfinityFactors.fromData (B.family.data x)
  have hn : Ball.Encloses a h (p.numTime A m t) (fun s => (g.compactNumPolynomial m).eval (s : ℂ)) :=
    Arithmetic.encloses_congr (hp.numTime H ht m) (fun s => (g.compactNumPolynomial_eval m s).symm)
  have hd : Ball.Encloses a h (denTime A m t) (fun s => (InfinityFactors.compactDenPolynomial m).eval (s : ℂ)) :=
    Arithmetic.encloses_congr (denTime_encloses H ht m) (fun s => (InfinityFactors.compactDenPolynomial_eval m s).symm)
  have he := H.homogeneous_polynomials parameters x a h hparameters
    (p.numTime A m t) (denTime A m t) (g.compactNumPolynomial m) (InfinityFactors.compactDenPolynomial m)
    hn hd B.geometry.kernel B.geometry.kernelDegree
  have hk := B.kernel_polynomial lo hi x hx hrows ha hheads
  have ho := kernel_order B.agreement x (B.algebra lo hi x hx hrows ha).admissible hheads
  simpa only [InfinityInput.kernelBall,InfinityFactors.homogeneousNumerator,g,hk,←ho] using he

def packet (p : InfinityInput) (A : Arithmetic) (geometry : GeometryFormat) (parameters : Fin geometry.unknownCount → Ball) (t : Ball) (level : Bool) : Ball×Ball×Ball :=
  let kernel := p.kernelBall A geometry parameters 2 t
  (if level then p.levelNumerator A 2 t kernel else p.phaseNumerator A 2 t kernel,
    p.denominator A 2 t,p.radicand A 2 t)

/-- The exact function-level target of Direct.Row.Values: phase and level at
m=2, on any piece and any accepted algebraic parameter box. -/
theorem Encloses.packet {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    {A : Arithmetic} (H : A.Sound) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (parameters : Fin B.dimension → Ball) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hparameters : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (p : InfinityInput) (hp : p.Encloses a h (InfinityFactors.fromData (B.family.data x)))
    (t : Ball) (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (level : Bool) :
    let bs := p.packet A B.geometry parameters t level
    let I := infinityData (B.family.data x) level
    Ball.Encloses a h bs.1 I.numerator ∧ Ball.Encloses a h bs.2.1 I.denominator ∧
      Ball.Encloses a h bs.2.2 I.radicand := by
  let d := B.family.data x
  let g := InfinityFactors.fromData d
  have hk := hp.kernelBall H B lo hi parameters x a h hx hrows ha hheads hparameters p t ht 2
  have hD := hp.denominator H ht 2
  have hS := hp.radicand H ht 2
  have hP := hp.phaseNumerator H ht 2 (InfinityFactors.numeratorOrder d)
    ((canceledCritical d).map (algebraMap ℝ ℂ)) hk
  have hL := hp.levelNumerator H ht 2 (InfinityFactors.numeratorOrder d)
    ((canceledCritical d).map (algebraMap ℝ ℂ)) hk
  cases level with
  | false => exact ⟨hP,hD,hS⟩
  | true => exact ⟨hL,hD,hS⟩

#print axioms Encloses.kernelBall
#print axioms Encloses.packet
end CatalanCore.Uniform.Decay.Machine.Direct.InfinityInput

