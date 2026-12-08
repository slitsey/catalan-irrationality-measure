module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Checks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.Class
/-- The complete real value vocabulary: no finite phase leaf. -/
inductive ValueLeaf (n : ℕ) where
  | reW (q : Scalar n)
  | imW (q : Scalar n)
  | V (q : Scalar n)
  | rePhaseInf
  | imPhaseInf
  | L
namespace ValueLeaf
noncomputable def actualValue {n : ℕ} {D : ClassDRationalDesign} (leaf : ValueLeaf n)
    (a : NumbersAlgebra D) (x : Fin n → ℝ) : ℝ :=
  match leaf with
  | .reW q => a.U (q.eval x)
  | .imW q => (rawPhase a.data a.potential (q.eval x)).im
  | .V q => a.V (q.eval x)
  | .rePhaseInf => a.phaseValue.re
  | .imPhaseInf => a.phaseValue.im
  | .L => a.levelValue
noncomputable def descriptor {n : ℕ} {D : ClassDRationalDesign} (leaf : ValueLeaf n)
    (a : NumbersAlgebra D) (x : Fin n → ℝ) : NumbersAlgebra.CertifiedValue :=
  match leaf with
  | .reW q | .imW q => a.firstDescriptor (q.eval x)
  | .V q => a.secondDescriptor (q.eval x)
  | .rePhaseInf | .imPhaseInf => a.phaseDescriptor
  | .L => a.levelDescriptor
def component {n : ℕ} (leaf : ValueLeaf n) (v : ℂ) : ℝ :=
  match leaf with
  | .reW _ | .V _ | .rePhaseInf => v.re
  | .imW _ | .imPhaseInf => v.im
  | .L => -v.re
 theorem descriptor_value {n : ℕ} {D : ClassDRationalDesign} (leaf : ValueLeaf n)
    (a : NumbersAlgebra D) (x : Fin n → ℝ) :
    leaf.component (leaf.descriptor a x).value=leaf.actualValue a x := by
  cases leaf with
  | reW q => exact congrArg Complex.re (a.firstDescriptor_value (q.eval x))
  | imW q => exact congrArg Complex.im (a.firstDescriptor_value (q.eval x))
  | V q => exact a.secondDescriptor_value (q.eval x)
  | rePhaseInf => exact congrArg Complex.re a.phaseDescriptor_value
  | imPhaseInf => exact congrArg Complex.im a.phaseDescriptor_value
  | L => exact a.levelDescriptor_value
end ValueLeaf
noncomputable def actualValues {n : ℕ} {D : ClassDRationalDesign} (leaves : List (ValueLeaf n))
    (a : NumbersAlgebra D) (x : Fin n → ℝ) : Fin leaves.length → ℝ :=
  fun i => (leaves.get i).actualValue a x
 theorem actualValues_eq {n : ℕ} {D : ClassDRationalDesign} (leaves : List (ValueLeaf n))
    (a : NumbersAlgebra D) (x : Fin n → ℝ) (i : Fin leaves.length) {leaf : ValueLeaf n}
    (hi : leaves.get i=leaf) : actualValues leaves a x i=leaf.actualValue a x := by
  change (leaves.get i).actualValue a x=_
  rw [hi]
 theorem value_guards_sound {n : ℕ} {D : ClassDRationalDesign} (leaves : List (ValueLeaf n))
    (a : NumbersAlgebra D) (x : Fin n → ℝ) (lo hi : Fin n → ℚ) (hx : InBox lo hi x)
    (values : Fin leaves.length → CatalanCore.Uniform.Decay.CurveSign.RatInterval)
    (hv : ∀ j,(values j).Contains (actualValues leaves a x j))
    (guards : List (Guard n leaves.length)) (hc : checkAll guards lo hi values=true) :
    ∀ g∈guards,g.Holds x (actualValues leaves a x) :=
  checkAll_sound guards lo hi values hx hv hc
#print axioms ValueLeaf.descriptor_value
#print axioms value_guards_sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
