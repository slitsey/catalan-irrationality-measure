module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Final
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Kernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Check
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux SolveAux.Period
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

/-- Assemble independently checked list entries without evaluating them again. -/
theorem all_of_get {α : Type} (xs : List α) (f : α → Bool)
    (h : ∀i : Fin xs.length,f (xs.get i)=true) : xs.all f=true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
  simpa only [hi] using h i

theorem guards_of_get {n m : ℕ} (guards : List (Guard n m))
    (lo hi : Fin n → ℚ) (values : Fin m → RatInterval)
    (h : ∀i : Fin guards.length,(guards.get i).check lo hi values=true) :
    checkAll guards lo hi values=true :=
  all_of_get guards (fun g => g.check lo hi values) h

/-- Proof-only literal receipt list: no arithmetic is rerun during assembly. -/
inductive CheckedList {α : Type} (f : α → Bool) : List α → Prop where
  | nil : CheckedList f []
  | cons {x xs} : f x=true → CheckedList f xs → CheckedList f (x::xs)

theorem CheckedList.checked {α : Type} {f : α → Bool} {xs : List α}
    (h : CheckedList f xs) : xs.all f=true := by
  induction h with
  | nil => rfl
  | cons hx _ ih => simp only [List.all_cons,hx,ih,Bool.true_and]

theorem family_check_of_receipts {n : ℕ} (f : AlgebraicFamily n) (lo hi : Fin n → ℚ)
    (coordinates : f.coordinates.check lo hi=true) (degree : f.degreeCheck=true)
    (guards : CheckedList (fun g : Guard n 0 => g.check lo hi (fun j => Fin.elim0 j)) f.basicGuards) :
    f.algebraCheck lo hi=true := by
  simp only [AlgebraicFamily.algebraCheck,Bool.and_eq_true]
  exact ⟨⟨coordinates,degree⟩,guards.checked⟩

theorem trace_check_of_receipts {n : ℕ} (T : Signs.TraceTable n) (f : AlgebraicFamily n)
    (lo hi : Fin n → ℚ)
    (manifest : Signs.expressionCoverCheck (Signs.criticalExpressions f) T.cuts=true)
    (chain : Signs.sampleChainCheck T.cuts (T.samples.map Signs.TraceSample.expression) lo hi=true)
    (samples : CheckedList (fun s => Signs.sampleCheck f s lo hi) T.samples)
    (coordinates : f.coordinates.check lo hi=true) : T.check f lo hi=true := by
  simp only [Signs.TraceTable.check,Bool.and_eq_true]
  exact ⟨⟨⟨manifest,chain⟩,samples.checked⟩,coordinates⟩

/-- Reuse an algebraic certificate at new end-value intervals. Only the new
strict sign Boolean is checked; Krawczyk and inclusion receipts are reused. -/
theorem certificate_with_values_checked {n : ℕ} (c : Certificate n)
    (equations : Fin n → Scalar (n+1)) (left right : RatInterval)
    (old : c.check equations=true)
    (signs : ((left.hi<0 ∧ 0<right.lo) ∨ (right.hi<0 ∧ 0<left.lo))) :
    ({c with leftValue:=left,rightValue:=right} : Certificate n).check equations=true := by
  have h := c.check_spec equations old
  simpa only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using
    And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1
      (And.intro h.2.2.2.2.1 (And.intro h.2.2.2.2.2.1 signs)))))

theorem family_check_of_parts {n : ℕ} (f : AlgebraicFamily n) (lo hi : Fin n → ℚ)
    (coordinates : f.coordinates.check lo hi=true) (degree : f.degreeCheck=true)
    (guards : ∀i : Fin f.basicGuards.length,(f.basicGuards.get i).check lo hi (fun j => Fin.elim0 j)=true) :
    f.algebraCheck lo hi=true := by
  simp only [AlgebraicFamily.algebraCheck,Bool.and_eq_true]
  exact ⟨⟨coordinates,degree⟩,guards_of_get _ lo hi _ guards⟩

theorem trace_check_of_parts {n : ℕ} (T : Signs.TraceTable n) (f : AlgebraicFamily n)
    (lo hi : Fin n → ℚ)
    (manifest : Signs.expressionCoverCheck (Signs.criticalExpressions f) T.cuts=true)
    (chain : Signs.sampleChainCheck T.cuts (T.samples.map Signs.TraceSample.expression) lo hi=true)
    (samples : ∀i : Fin T.samples.length,Signs.sampleCheck f (T.samples.get i) lo hi=true)
    (coordinates : f.coordinates.check lo hi=true) : T.check f lo hi=true := by
  simp only [Signs.TraceTable.check,Bool.and_eq_true]
  exact ⟨⟨⟨manifest,chain⟩,all_of_get T.samples _ samples⟩,coordinates⟩

theorem format_check_of_parts {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension → ℚ) (top : B.geometry.topMatch=true)
    (common : commonCheck D=true) (family : B.family.algebraCheck lo hi=true) :
    B.algebraCheck lo hi=true := by
  simp only [BoxFormat.algebraCheck,Bool.and_eq_true]
  exact ⟨⟨top,common⟩,family⟩

theorem program_check_of_parts {D : ClassDRationalDesign} (B : BoxFormat D) (P : BoxProgram B)
    (lo hi : Fin B.dimension → ℚ) (rho loss : ℚ)
    (values : Fin B.values.leaves.length → RatInterval) (pi : RatInterval)
    (algebra : B.algebraCheck lo hi=true) (trace : P.trace.check B.family lo hi=true)
    (valuesChecked : B.values.check rho loss lo hi values pi=true)
    (phase : P.phase.check B.family lo hi=true) :
    P.check rho loss lo hi values pi=true := by
  simp only [BoxProgram.check,BoxFormat.baseCheck,Bool.and_eq_true]
  exact ⟨⟨⟨algebra,trace⟩,valuesChecked⟩,phase⟩

namespace RowData
variable {P I : Type} (r : RowData P I) (kernel : Checkers P I)
theorem check_of_components (h : r.CheckReceipts kernel) : r.check kernel=true := by
  simp only [check,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨h.program,h.values⟩,h.period⟩,h.endpoint⟩,h.rate⟩,h.cache⟩

theorem values_check_of_leaves
    (h : ∀j : Fin r.format.values.leaves.length,kernel.valueCheck r j=true) :
    valuesCheck (kernel.valueCheck r)=true := by
  apply List.all_eq_true.mpr
  intro j _
  exact h j
end RowData

/-- Program receipts are shared with every guarded leaf and the period.
This is proof composition only; the kernel does not rerun program.check. -/
theorem packed_check_of_parts (factory : LeafFactorFactory) (hs : NumericSound packedNumericTest)
    (periodCheck : CertifiedRowData → Bool)
    (periodSound : ∀r,factoryCacheCheck factory r=true →
      r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true →
      periodCheck r=true → ExactSolution r.format r.lo r.hi)
    (r : CertifiedRowData)
    (cache : factoryCacheCheck factory r=true)
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (leaves : ∀j : Fin r.format.values.leaves.length,actualValueCheck factory packedNumericTest r j=true)
    (period : periodCheck r=true)
    (endpoint : EndpointSyntax.check r.format r.program r.endpoint=true)
    (rate : r.endpoint.check r.rate r.loss r.lo r.hi r.intervals piInterval=true) :
    r.check (packedRowCheckers factory hs periodCheck periodSound)=true := by
  apply r.check_of_components
  constructor
  · exact program
  · apply r.values_check_of_leaves
    intro j
    change (_ && _)=true
    simpa only [Bool.and_eq_true] using And.intro program (leaves j)
  · change (_ && _)=true
    simpa only [Bool.and_eq_true] using And.intro program period
  · exact endpoint
  · exact rate
  · exact cache

namespace RowPeriod
/-- Split the exact-period check into structural, algebraic, two end-integral
and family-residual receipts; all large computations are separate declarations. -/
theorem check_of_parts (cacheCheck : CertifiedRowData → Bool) (integralTest : IntegralTest) (residualTest : ResidualTest)
    (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (coordinates : coordinateCheck r hd=true)
    (cover : Signs.expressionCoverCheck
      (r.format.geometry.characteristicRows.map (substitute (coordinateExpressions r hd)))
      (List.ofFn r.period.equations)=true)
    (algebra : r.period.algebra.check r.period.equations=true)
    (wide : r.format.algebraCheck (imageLo r hd .wide) (imageHi r hd .wide)=true)
    (selection : finiteLeafCheck r.format.geometry (.reW r.format.values.J)
      (imageLo r hd .wide) (imageHi r hd .wide)=true)
    (leftCache : cacheCheck (endpointRow r hd false)=true)
    (rightCache : cacheCheck (endpointRow r hd true)=true)
    (left : integralTest (endpointRow r hd false) (imageLo r hd .left) (imageHi r hd .left)
      r.period.leftIntegral r.period.algebra.leftValue=true)
    (right : integralTest (endpointRow r hd true) (imageLo r hd .right) (imageHi r hd .right)
      r.period.rightIntegral r.period.algebra.rightValue=true)
    (family : residualTest r (imageLo r hd .wide) (imageHi r hd .wide) r.period.familyIntegral=true) :
    check cacheCheck integralTest residualTest r=true := by
  simp only [check,dif_pos hd,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨coordinates,cover⟩,algebra⟩,wide⟩,selection⟩,leftCache⟩,rightCache⟩,left⟩,right⟩,family⟩
end RowPeriod
#print axioms all_of_get
#print axioms program_check_of_parts
#print axioms packed_check_of_parts
#print axioms RowPeriod.check_of_parts
end CatalanCore.Uniform.Decay.Machine.Direct
