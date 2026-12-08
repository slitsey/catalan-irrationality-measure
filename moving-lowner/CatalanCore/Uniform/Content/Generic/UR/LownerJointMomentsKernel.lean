module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaLevels
public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import Batteries.Data.List.Perm
import Mathlib.LinearAlgebra.Pi
import all CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryFormulaFrameShape
public import CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryFormulaKernelZero

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open Matrix Finset
open scoped Classical


variable {K : Type} [Field K] [DecidableEq K]

private def lownerJointRationalStepField (_ p b a d : K) : Option K :=
  some (b - a * d / p)

/-- Proof-side field version of the same simultaneous rational recurrence. -/
def lownerJointMomentsReferenceField (A : LownerJointFrame K) :
    Option (List (K × K) × List (K × K)) :=
  readJoint lownerJointRationalStepField (fun _ p => p) A.columns.length 1 A

/-- A field-valued block with its two row and column loads, in the producer's
    simultaneous-frame ordering. Loads are general during Schur recursion. -/
def lownerJointFrameOfMatrixField {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (rowLoad : Fin m → K × K) (columnLoad : Fin n → K × K) : LownerJointFrame K :=
  ⟨List.ofFn columnLoad, List.ofFn (fun i => ⟨rowLoad i, List.ofFn (A i)⟩)⟩

/-- The ordered projections of two loads on the coordinate kernel basis. -/
noncomputable def lownerJointKernelMomentsField {r c : Type*} [Fintype c]
    (A : Matrix r c K) (load : c → K × K) {d : ℕ}
    (e : (Fin d → K) ≃ₗ[K] A.mulVecLin.ker) : List (K × K) :=
  List.ofFn fun i : Fin d =>
    let v := (e (Pi.single i 1)).val
    ((fun j => (load j).1) ⬝ᵥ v, (fun j => (load j).2) ⬝ᵥ v)

theorem lownerJointKernelMoments_lengthField {r c : Type*} [Fintype c]
    (A : Matrix r c K) (load : c → K × K) {d : ℕ}
    (e : (Fin d → K) ≃ₗ[K] A.mulVecLin.ker) :
    (lownerJointKernelMomentsField A load e).length = d := by
  simp only [lownerJointKernelMomentsField, List.length_ofFn]

/-- Exact meaning to be constructed for the producer's reference read: both
    lists are projections of actual kernel bases, retaining multiplicity/order. -/
def LownerJointKernelMeaningField {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (rowLoad : Fin m → K × K) (columnLoad : Fin n → K × K)
    (moments : List (K × K) × List (K × K)) : Prop :=
  ∃ (dc dr : ℕ)
    (ec : (Fin dc → K) ≃ₗ[K] A.mulVecLin.ker)
    (er : (Fin dr → K) ≃ₗ[K] A.transpose.mulVecLin.ker),
    moments = (lownerJointKernelMomentsField A columnLoad ec,
      lownerJointKernelMomentsField A.transpose rowLoad er)

private theorem jointKernel_reindex_memField
    {r c r' c' : Type*} [Fintype r] [Fintype c] [Fintype r'] [Fintype c']
    (A : Matrix r' c' K) (er : r ≃ r') (ec : c ≃ c') (x : c' → K) :
    x ∈ A.mulVecLin.ker ↔ (x ∘ ec) ∈ (A.submatrix er ec).mulVecLin.ker := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
  constructor
  · intro h i
    rw [Matrix.mulVec, dotProduct]
    exact (ec.sum_comp (fun j => A (er i) j * x j)).trans (h (er i))
  · intro h i
    obtain ⟨k, rfl⟩ := er.surjective i
    rw [Matrix.mulVec, dotProduct, ← ec.sum_comp (fun j => A (er k) j * x j)]
    exact h k

/-- The pure reindexing equivalence ported from RowLownerRankEval.evalReindex;
    the retired evaluator itself is not imported. -/
noncomputable def lownerJointKernelReindexField
    {r c r' c' : Type*} [Fintype r] [Fintype c] [Fintype r'] [Fintype c']
    (A : Matrix r' c' K) (er : r ≃ r') (ec : c ≃ c') :
    (A.submatrix er ec).mulVecLin.ker ≃ₗ[K] A.mulVecLin.ker where
  toFun x := ⟨x.val ∘ ec.symm, (jointKernel_reindex_memField A er ec _).mpr (by
    have h : (x.val ∘ ec.symm) ∘ ec = x.val := by funext j; simp
    rw [h]
    exact x.property)⟩
  invFun x := ⟨x.val ∘ ec, (jointKernel_reindex_memField A er ec _).mp x.property⟩
  left_inv x := by apply Subtype.ext; funext j; simp
  right_inv x := by apply Subtype.ext; funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindexing preserves both ordered kernel moments, not merely their span. -/
theorem lownerJointKernelMoments_reindexField
    {r c r' c' : Type*} [Fintype r] [Fintype c] [Fintype r'] [Fintype c']
    (A : Matrix r' c' K) (er : r ≃ r') (ec : c ≃ c') (load : c' → K × K)
    {d : ℕ} (e : (Fin d → K) ≃ₗ[K] A.mulVecLin.ker) :
    lownerJointKernelMomentsField (A.submatrix er ec) (load ∘ ec)
      (e.trans (lownerJointKernelReindexField A er ec).symm) =
        lownerJointKernelMomentsField A load e := by
  apply congrArg (fun f : Fin d → K × K => List.ofFn f)
  funext i
  apply Prod.ext
  · change (∑ j : c, (load (ec j)).1 * (e (Pi.single i 1)).val (ec j)) =
      ∑ j : c', (load j).1 * (e (Pi.single i 1)).val j
    exact ec.sum_comp (fun j : c' => (load j).1 * (e (Pi.single i (1 : K))).val j)
  · change (∑ j : c, (load (ec j)).2 * (e (Pi.single i 1)).val (ec j)) =
      ∑ j : c', (load j).2 * (e (Pi.single i 1)).val j
    exact ec.sum_comp (fun j : c' => (load j).2 * (e (Pi.single i (1 : K))).val j)

/-- Apply the two existing Schur right-hand-side updates together. -/
def lownerJointSchurLoadField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (load : Fin (m + 1) → K × K) :
    Fin m → K × K := fun i =>
  (lownerOrdinarySchurRhsField A (fun j => (load j).1) i,
   lownerOrdinarySchurRhsField A (fun j => (load j).2) i)

/-- The ordered moment list is unchanged under pivot kernel transport when
    both loads receive the producer's simultaneous Schur update. -/
theorem lownerJointKernelMoments_pivotField {m n d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0)
    (load : Fin (n + 1) → K × K)
    (e : (Fin d → K) ≃ₗ[K] (lownerOrdinarySchurField A).mulVecLin.ker) :
    lownerJointKernelMomentsField A load (e.trans (lownerOrdinarySchurKernelEquivField A hp)) =
      lownerJointKernelMomentsField (lownerOrdinarySchurField A) (lownerJointSchurLoadField A.transpose load) e := by
  apply congrArg (fun f : Fin d → K × K => List.ofFn f)
  funext i
  apply Prod.ext
  · exact lownerOrdinarySchurKernelEquiv_momentField A hp (fun j => (load j).1) (e (Pi.single i 1))
  · exact lownerOrdinarySchurKernelEquiv_momentField A hp (fun j => (load j).2) (e (Pi.single i 1))

/-- The existing list-permutation index bijection also handles repeated rows;
    no injectivity or nonzero condition on the rational block is needed. -/
private noncomputable def jointListIndexEquiv {α : Type} (xs ys : List α) (h : xs.Perm ys) :
    Fin ys.length ≃ Fin xs.length := by
  classical
  exact {
    toFun := h.symm.idxBij
    invFun := h.idxBij
    left_inv := h.idxBij_leftInverse_idxBij_symm
    right_inv := h.idxBij_rightInverse_idxBij_symm }

private theorem jointListIndexEquiv_get {α : Type} (xs ys : List α) (h : xs.Perm ys)
    (i : Fin ys.length) : xs[(jointListIndexEquiv xs ys h i).val] = ys[i.val] := by
  classical
  exact h.getElem_idxBij_symm_eq_getElem i
private noncomputable def jointCoordinateSplitField (d : ℕ) :
    (Fin (d + 1) → K) ≃ₗ[K] K × (Fin d → K) :=
  (LinearEquiv.piCongrLeft K (fun _ : Option (Fin d) => K) (finSuccEquiv d)).trans
    (LinearEquiv.piOptionEquivProd K)

private theorem jointCoordinateSplit_applyField (d : ℕ) (v : Fin (d + 1) → K) :
    jointCoordinateSplitField d v = (v 0, Fin.tail v) := by
  apply Prod.ext
  · change v ((finSuccEquiv d).symm none) = v 0
    rw [finSuccEquiv_symm_none]
  · funext i
    change v ((finSuccEquiv d).symm (some i)) = v i.succ
    rw [finSuccEquiv_symm_some]

/-- The existing zero-column kernel transport with the new free coordinate
    placed first, exactly as the simultaneous reader emits it. -/
noncomputable def lownerJointFreeKernelBasisField {m n d : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0)
    (e : (Fin d → K) ≃ₗ[K] (lownerOrdinaryZeroColumnTailField A).mulVecLin.ker) :
    (Fin (d + 1) → K) ≃ₗ[K] A.mulVecLin.ker :=
  (jointCoordinateSplitField d).trans
    (((LinearEquiv.refl K K).prodCongr e).trans (lownerOrdinaryZeroColumnKernelEquivField A h))

private theorem jointFreeKernelBasis_applyField {m n d : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0)
    (e : (Fin d → K) ≃ₗ[K] (lownerOrdinaryZeroColumnTailField A).mulVecLin.ker)
    (v : Fin (d + 1) → K) :
    (lownerJointFreeKernelBasisField A h e v).val = Fin.cons (v 0) (e (Fin.tail v)).val := by
  change (lownerOrdinaryZeroColumnKernelEquivField A h
    (((LinearEquiv.refl K K).prodCongr e) (jointCoordinateSplitField d v))).val = _
  rw [jointCoordinateSplit_applyField, LinearEquiv.prodCongr_apply]
  rfl

/-- A free first column emits its own moment first, then the residual ordered
    basis moments. This matches the source recurrence's cons exactly. -/
theorem lownerJointKernelMoments_freeField {m n d : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0)
    (load : Fin (n + 1) → K × K)
    (e : (Fin d → K) ≃ₗ[K] (lownerOrdinaryZeroColumnTailField A).mulVecLin.ker) :
    lownerJointKernelMomentsField A load (lownerJointFreeKernelBasisField A h e) =
      load 0 :: lownerJointKernelMomentsField (lownerOrdinaryZeroColumnTailField A) (Fin.tail load) e := by
  unfold lownerJointKernelMomentsField
  rw [List.ofFn_succ]
  congr 1
  · have ht : Fin.tail (Pi.single (0 : Fin (d + 1)) (1 : K) : Fin (d + 1) → K) = 0 := by
      funext i
      simp [Fin.tail, Pi.single_apply]
    rw [jointFreeKernelBasis_applyField, ht]
    apply Prod.ext <;>
      simp [dotProduct, Fin.sum_univ_succ]
  · apply congrArg (fun f : Fin d → K × K => List.ofFn f)
    funext i
    have ht : Fin.tail (Pi.single i.succ (1 : K) : Fin (d + 1) → K) = (Pi.single i 1 : Fin d → K) := by
      funext j
      simp [Fin.tail, Pi.single_apply]
    rw [jointFreeKernelBasis_applyField, ht]
    apply Prod.ext <;>
      simp [dotProduct, Fin.sum_univ_succ, Fin.tail, Pi.single_apply]
private noncomputable def jointEmptyRowsKernelBasisField {n : ℕ}
    (A : Matrix (Fin 0) (Fin n) K) : (Fin n → K) ≃ₗ[K] A.mulVecLin.ker where
  toFun v := ⟨v, by
    apply LinearMap.mem_ker.mpr
    ext i
    exact Fin.elim0 i⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv v := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def jointEmptyColumnsKernelBasisField {m : ℕ}
    (A : Matrix (Fin m) (Fin 0) K) : (Fin 0 → K) ≃ₗ[K] A.mulVecLin.ker where
  toFun v := ⟨v, by
    apply LinearMap.mem_ker.mpr
    ext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv v := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem jointEmptyRows_momentsField {n : ℕ} (A : Matrix (Fin 0) (Fin n) K)
    (load : Fin n → K × K) :
    lownerJointKernelMomentsField A load (jointEmptyRowsKernelBasisField A) = List.ofFn load := by
  apply congrArg (fun f : Fin n → K × K => List.ofFn f)
  funext i
  apply Prod.ext <;>
    simp [jointEmptyRowsKernelBasisField, dotProduct, Pi.single_apply]

/-- Base case of the shared producer-reference kernel interpretation. Both
    lists retain the source ordering, including all zero/duplicate row moments. -/
theorem lownerJointMomentsReference_kernel_emptyField {m : ℕ}
    (A : Matrix (Fin m) (Fin 0) K) (rowLoad : Fin m → K × K)
    (columnLoad : Fin 0 → K × K) :
    ∃ moments, lownerJointMomentsReferenceField (lownerJointFrameOfMatrixField A rowLoad columnLoad) =
      some moments ∧ LownerJointKernelMeaningField A rowLoad columnLoad moments := by
  refine ⟨([], List.ofFn rowLoad), ?_, 0, m,
    jointEmptyColumnsKernelBasisField A, jointEmptyRowsKernelBasisField A.transpose, ?_⟩
  · simp [lownerJointMomentsReferenceField, lownerJointFrameOfMatrixField, readJoint, List.map_ofFn, Function.comp_def]
  · change ([], List.ofFn rowLoad) =
      ([], lownerJointKernelMomentsField A.transpose rowLoad (jointEmptyRowsKernelBasisField A.transpose))
    exact congrArg (fun ys : List (K × K) => ([], ys))
      (jointEmptyRows_momentsField A.transpose rowLoad).symm
private theorem jointZip_ofFn {α β : Type} (n : ℕ) (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    change (f 0, g 0) :: ((List.ofFn (fun i => f i.succ)).zip
      (List.ofFn (fun i => g i.succ))) = _
    rw [ih]

private theorem jointMapM_ofFn_some {α β : Type} (n : ℕ) (f : Fin n → α)
    (g : α → Option β) (out : Fin n → β) (h : ∀ i, g (f i) = some (out i)) :
    (List.ofFn f).mapM g = some (List.ofFn out) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => out i.succ) (fun i => h i.succ)
    simp only [List.ofFn_succ, List.mapM_cons, h 0, ht]
    rfl

private theorem jointUpdateRow_ofMatrixField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (load : Fin (m + 1) → K × K)
    (q : K) (i : Fin m) :
    updateJointRow (lownerJointRationalStepField q (A 0 0))
      ⟨load 0, List.ofFn (A 0)⟩ ⟨load i.succ, List.ofFn (A i.succ)⟩ =
      some ⟨lownerJointSchurLoadField A load i, List.ofFn (lownerOrdinarySchurField A i)⟩ := by
  have he : (List.ofFn (fun j : Fin n => (A i.succ j.succ, A 0 j.succ))).mapM
      (fun a => lownerJointRationalStepField q (A 0 0) a.1 (A i.succ 0) a.2) =
      some (List.ofFn (lownerOrdinarySchurField A i)) := by
    apply jointMapM_ofFn_some
    intro j
    apply congrArg Option.some
    simp only [lownerJointRationalStepField, lownerOrdinarySchurField]
    ring
  simp only [updateJointRow, List.ofFn_succ, List.headD_cons, List.tail_cons,
    updatePair, lownerJointRationalStepField, Option.bind_some, jointZip_ofFn] at ⊢
  change ((List.ofFn (fun j : Fin n => (A i.succ j.succ, A 0 j.succ))).mapM
    (fun a => lownerJointRationalStepField q (A 0 0) a.1 (A i.succ 0) a.2)).bind _ = _
  rw [he, Option.bind_some]
  apply congrArg (fun value : K × K =>
    some (⟨value, List.ofFn (lownerOrdinarySchurField A i)⟩ : LownerJointRow K))
  apply Prod.ext <;> simp only [lownerJointSchurLoadField, lownerOrdinarySchurRhsField] <;> ring

/-- The rational simultaneous frame update is exactly the already-written
    head-row Schur matrix and both paired right-hand-side updates. No pivot
    nonzero hypothesis is needed for this algebraic representation identity. -/
private theorem jointUpdateFrame_ofMatrixField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    (rowLoad : Fin (m + 1) → K × K) (columnLoad : Fin (n + 1) → K × K) (q : K) :
    updateFrame (lownerJointRationalStepField q (A 0 0)) (columnLoad 0)
      (List.ofFn (fun j : Fin n => columnLoad j.succ))
      ⟨rowLoad 0, List.ofFn (A 0)⟩
      (List.ofFn (fun i : Fin m => ⟨rowLoad i.succ, List.ofFn (A i.succ)⟩)) =
      some (lownerJointFrameOfMatrixField (lownerOrdinarySchurField A)
        (lownerJointSchurLoadField A rowLoad) (lownerJointSchurLoadField A.transpose columnLoad)) := by
  have hc : ((List.ofFn (fun j : Fin n => columnLoad j.succ)).zip
      (List.ofFn (A 0)).tail).mapM
      (fun a => updatePair (lownerJointRationalStepField q (A 0 0)) a.1 (columnLoad 0) a.2) =
      some (List.ofFn (lownerJointSchurLoadField A.transpose columnLoad)) := by
    simp only [List.ofFn_succ, List.tail_cons, jointZip_ofFn]
    apply jointMapM_ofFn_some
    intro j
    simp only [updatePair, lownerJointRationalStepField, Option.bind_some]
    apply congrArg Option.some
    apply Prod.ext <;>
      simp only [lownerJointSchurLoadField, lownerOrdinarySchurRhsField, Matrix.transpose_apply] <;> ring
  have hr : (List.ofFn (fun i : Fin m =>
      (⟨rowLoad i.succ, List.ofFn (A i.succ)⟩ : LownerJointRow K))).mapM
      (updateJointRow (lownerJointRationalStepField q (A 0 0)) ⟨rowLoad 0, List.ofFn (A 0)⟩) =
      some (List.ofFn (fun i =>
        (⟨lownerJointSchurLoadField A rowLoad i, List.ofFn (lownerOrdinarySchurField A i)⟩ :
          LownerJointRow K))) := by
    apply jointMapM_ofFn_some
    intro i
    exact jointUpdateRow_ofMatrixField A rowLoad q i
  unfold updateFrame
  rw [hc, Option.bind_some, hr, Option.bind_some]
  rfl
private theorem jointZeroColumn_transpose_kernelField {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0)
    (x : Fin m → K) :
    x ∈ (lownerOrdinaryZeroColumnTailField A).transpose.mulVecLin.ker ↔
      x ∈ A.transpose.mulVecLin.ker := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
  constructor
  · intro hx j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h]
    · exact hx k
  · intro hx j
    exact hx j.succ

private noncomputable def jointZeroColumnTransposeEquivField {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0) :
    (lownerOrdinaryZeroColumnTailField A).transpose.mulVecLin.ker ≃ₗ[K]
      A.transpose.mulVecLin.ker where
  toFun x := ⟨x.val, (jointZeroColumn_transpose_kernelField A h x.val).mp x.property⟩
  invFun x := ⟨x.val, (jointZeroColumn_transpose_kernelField A h x.val).mpr x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem jointKernelMoments_zeroColumn_transposeField {m n d : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0)
    (load : Fin m → K × K)
    (e : (Fin d → K) ≃ₗ[K] (lownerOrdinaryZeroColumnTailField A).transpose.mulVecLin.ker) :
    lownerJointKernelMomentsField A.transpose load
      (e.trans (jointZeroColumnTransposeEquivField A h)) =
      lownerJointKernelMomentsField (lownerOrdinaryZeroColumnTailField A).transpose load e := rfl

private theorem jointSchur_transposeField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) :
    lownerOrdinarySchurField A.transpose = (lownerOrdinarySchurField A).transpose :=
  lownerOrdinarySchur_transposeField A

private theorem jointChoosePivot_none {α : Type} [Zero α] [DecidableEq α]
    (rows : List (LownerJointRow α)) (h : choosePivot rows = none) :
    ∀ r ∈ rows, r.entries.headD 0 = 0 := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    by_cases hz : r.entries.headD 0 = 0
    · simp only [choosePivot, if_pos hz, Option.map_eq_none_iff] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hz
      · exact ih h t ht
    · simp only [choosePivot, if_neg hz] at h
      cases h

private theorem jointDropFirstColumn_ofMatrixField {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (load : Fin m → K × K) :
    dropFirstColumn (List.ofFn (fun i =>
      (⟨load i, List.ofFn (A i)⟩ : LownerJointRow K))) =
      List.ofFn (fun i => ⟨load i, List.ofFn (lownerOrdinaryZeroColumnTailField A i)⟩) := by
  simp only [dropFirstColumn, List.map_ofFn, Function.comp_def]
  apply congrArg (fun f : Fin m → LownerJointRow K => List.ofFn f)
  funext i
  simp only [List.ofFn_succ, List.tail_cons]
  rfl

private noncomputable def jointPivotRowEquivField {m : ℕ}
    (f : Fin m → LownerJointRow K) (pivot : LownerJointRow K)
    (rest : List (LownerJointRow K)) (h : (List.ofFn f).Perm (pivot :: rest)) :
    Fin (rest.length + 1) ≃ Fin m :=
  (finCongr (by simp)).trans
    ((jointListIndexEquiv (List.ofFn f) (pivot :: rest) h).trans
      (finCongr (List.length_ofFn)))

private theorem jointPivotRowEquiv_getField {m : ℕ}
    (f : Fin m → LownerJointRow K) (pivot : LownerJointRow K)
    (rest : List (LownerJointRow K)) (h : (List.ofFn f).Perm (pivot :: rest))
    (i : Fin (rest.length + 1)) :
    f (jointPivotRowEquivField f pivot rest h i) = (pivot :: rest)[i.val] := by
  have hg := jointListIndexEquiv_get (List.ofFn f) (pivot :: rest) h
    ((finCongr (by simp)) i)
  simpa only [List.getElem_ofFn, jointPivotRowEquivField, Equiv.trans_apply,
    finCongr_apply, Fin.val_cast, Fin.cast] using hg

private theorem jointPivotRowEquiv_headField {m : ℕ}
    (f : Fin m → LownerJointRow K) (pivot : LownerJointRow K)
    (rest : List (LownerJointRow K)) (h : (List.ofFn f).Perm (pivot :: rest)) :
    f (jointPivotRowEquivField f pivot rest h 0) = pivot := by
  simpa only [Fin.val_zero, List.getElem_cons_zero] using
    jointPivotRowEquiv_getField f pivot rest h 0

private theorem jointPivotRowEquiv_tailField {m : ℕ}
    (f : Fin m → LownerJointRow K) (pivot : LownerJointRow K)
    (rest : List (LownerJointRow K)) (h : (List.ofFn f).Perm (pivot :: rest)) :
    List.ofFn (fun i : Fin rest.length => f (jointPivotRowEquivField f pivot rest h i.succ)) =
      rest := by
  calc
    _ = List.ofFn (fun i : Fin rest.length => rest[i.val]) := by
      apply congrArg (fun g : Fin rest.length → LownerJointRow K => List.ofFn g)
      funext i
      simpa only [Fin.val_succ, List.getElem_cons_succ] using
        jointPivotRowEquiv_getField f pivot rest h i.succ
    _ = rest := List.ofFn_getElem

private theorem jointKernelMeaning_freeField {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0)
    (R : Fin m → K × K) (C : Fin (n + 1) → K × K)
    (M : List (K × K) × List (K × K))
    (hM : LownerJointKernelMeaningField (lownerOrdinaryZeroColumnTailField A) R (Fin.tail C) M) :
    LownerJointKernelMeaningField A R C (C 0 :: M.1, M.2) := by
  obtain ⟨dc, dr, ec, er, rfl⟩ := hM
  refine ⟨dc + 1, dr, lownerJointFreeKernelBasisField A h ec,
    er.trans (jointZeroColumnTransposeEquivField A h), ?_⟩
  rw [lownerJointKernelMoments_freeField, jointKernelMoments_zeroColumn_transposeField]

private noncomputable def jointKernelMatrixCongrField {r c : Type*} [Fintype c]
    (A B : Matrix r c K) (h : A = B) : A.mulVecLin.ker ≃ₗ[K] B.mulVecLin.ker where
  toFun x := ⟨x.val, by rw [← h]; exact x.property⟩
  invFun x := ⟨x.val, by rw [h]; exact x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem jointKernelMeaning_pivotField {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K) (hp : A 0 0 ≠ 0)
    (R : Fin (m + 1) → K × K) (C : Fin (n + 1) → K × K)
    (M : List (K × K) × List (K × K))
    (hM : LownerJointKernelMeaningField (lownerOrdinarySchurField A)
      (lownerJointSchurLoadField A R) (lownerJointSchurLoadField A.transpose C) M) :
    LownerJointKernelMeaningField A R C M := by
  obtain ⟨dc, dr, ec, er, rfl⟩ := hM
  let er' := er.trans (jointKernelMatrixCongrField (lownerOrdinarySchurField A).transpose
    (lownerOrdinarySchurField A.transpose) (jointSchur_transposeField A).symm)
  refine ⟨dc, dr, ec.trans (lownerOrdinarySchurKernelEquivField A hp),
    er'.trans (lownerOrdinarySchurKernelEquivField A.transpose hp), ?_⟩
  apply Prod.ext
  · exact (lownerJointKernelMoments_pivotField A hp C ec).symm
  · have ht := lownerJointKernelMoments_pivotField A.transpose hp R er'
    have he : lownerJointKernelMomentsField (lownerOrdinarySchurField A.transpose)
        (lownerJointSchurLoadField A R) er' =
        lownerJointKernelMomentsField (lownerOrdinarySchurField A).transpose
          (lownerJointSchurLoadField A R) er := rfl
    rw [Matrix.transpose_transpose] at ht
    exact he.symm.trans ht.symm

private theorem jointKernelMeaning_reindexField {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (e : Fin k ≃ Fin m)
    (R : Fin m → K × K) (C : Fin n → K × K)
    (M : List (K × K) × List (K × K))
    (hM : LownerJointKernelMeaningField (A.submatrix e (Equiv.refl _)) (R ∘ e) C M) :
    LownerJointKernelMeaningField A R C M := by
  obtain ⟨dc, dr, ec, er, rfl⟩ := hM
  let ec' := ec.trans (lownerJointKernelReindexField A e (Equiv.refl _))
  let er' := er.trans (lownerJointKernelReindexField A.transpose (Equiv.refl _) e)
  refine ⟨dc, dr, ec', er', ?_⟩
  apply Prod.ext
  · have hc := lownerJointKernelMoments_reindexField A e (Equiv.refl _) C ec'
    have hcancel : ec'.trans (lownerJointKernelReindexField A e (Equiv.refl _)).symm = ec := by
      apply LinearEquiv.ext
      intro v
      exact (lownerJointKernelReindexField A e (Equiv.refl _)).symm_apply_apply (ec v)
    rw [hcancel] at hc
    simpa only [Equiv.coe_refl, Function.comp_id] using hc
  · have hr := lownerJointKernelMoments_reindexField A.transpose (Equiv.refl _) e R er'
    have hcancel : er'.trans (lownerJointKernelReindexField A.transpose (Equiv.refl _) e).symm = er := by
      apply LinearEquiv.ext
      intro v
      exact (lownerJointKernelReindexField A.transpose (Equiv.refl _) e).symm_apply_apply (er v)
    rw [hcancel] at hr
    exact hr

private theorem jointRead_kernelField (n : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (R : Fin m → K × K)
    (C : Fin n → K × K) (q : K) :
    ∃ M, readJoint lownerJointRationalStepField (fun _ p => p) n q (lownerJointFrameOfMatrixField A R C) =
      some M ∧ LownerJointKernelMeaningField A R C M := by
  induction n generalizing m q with
  | zero =>
    obtain ⟨M, hr, hM⟩ := lownerJointMomentsReference_kernel_emptyField A R C
    refine ⟨M, ?_, hM⟩
    simpa [lownerJointMomentsReferenceField, lownerJointFrameOfMatrixField, readJoint] using hr
  | succ n ih =>
    let rows := List.ofFn (fun i => (⟨R i, List.ofFn (A i)⟩ : LownerJointRow K))
    cases hx : choosePivot rows with
    | none =>
      have hz : ∀ i, A i 0 = 0 := by
        intro i
        have hr := jointChoosePivot_none rows hx
          ⟨R i, List.ofFn (A i)⟩ (List.mem_ofFn.mpr ⟨i, rfl⟩)
        simpa only [List.ofFn_succ, List.headD_cons] using hr
      obtain ⟨M, hr, hM⟩ := ih (lownerOrdinaryZeroColumnTailField A) R (Fin.tail C) q
      refine ⟨(C 0 :: M.1, M.2), ?_, jointKernelMeaning_freeField A hz R C M hM⟩
      change readJoint lownerJointRationalStepField (fun _ p => p) (n + 1) q
        ⟨List.ofFn C, rows⟩ = _
      rw [List.ofFn_succ]
      rw [readJoint, hx]
      dsimp only
      have hf : (⟨List.ofFn (fun i : Fin n => C i.succ), dropFirstColumn rows⟩ : LownerJointFrame K) =
          lownerJointFrameOfMatrixField (lownerOrdinaryZeroColumnTailField A) R (Fin.tail C) := by
        rw [show dropFirstColumn rows = _ from jointDropFirstColumn_ofMatrixField A R]
        rfl
      rw [hf, hr]
      rfl
    | some pair =>
      obtain ⟨pivot, rest⟩ := pair
      have hp := ordinaryChoosePivot_perm rows pivot rest hx
      let e := jointPivotRowEquivField (fun i => ⟨R i, List.ofFn (A i)⟩) pivot rest hp
      let B : Matrix (Fin (rest.length + 1)) (Fin (n + 1)) K :=
        A.submatrix e (Equiv.refl _)
      let R' : Fin (rest.length + 1) → K × K := R ∘ e
      have hhead : (⟨R' 0, List.ofFn (B 0)⟩ : LownerJointRow K) = pivot :=
        jointPivotRowEquiv_headField (fun i => ⟨R i, List.ofFn (A i)⟩) pivot rest hp
      have htail : List.ofFn (fun i : Fin rest.length =>
          (⟨R' i.succ, List.ofFn (B i.succ)⟩ : LownerJointRow K)) = rest :=
        jointPivotRowEquiv_tailField (fun i => ⟨R i, List.ofFn (A i)⟩) pivot rest hp
      have hlead : pivot.entries.headD 0 = B 0 0 := by
        rw [← hhead]
        simp only [List.ofFn_succ, List.headD_cons]
      have hn : B 0 0 ≠ 0 := by
        rw [← hlead]
        exact choosePivot_nonzero hx
      obtain ⟨M, hr, hM⟩ := ih (lownerOrdinarySchurField B)
        (lownerJointSchurLoadField B R') (lownerJointSchurLoadField B.transpose C) (B 0 0)
      refine ⟨M, ?_, jointKernelMeaning_reindexField A e R C M
        (jointKernelMeaning_pivotField B hn R' C M hM)⟩
      have hu := jointUpdateFrame_ofMatrixField B R' C q
      rw [hhead, htail] at hu
      change readJoint lownerJointRationalStepField (fun _ p => p) (n + 1) q
        ⟨List.ofFn C, rows⟩ = _
      rw [List.ofFn_succ]
      rw [readJoint, hx]
      dsimp only
      rw [hlead]
      rw [hu, Option.bind_some]
      exact hr

/-- For every field-valued block, the simultaneous reference reader succeeds and
    its two ordered lists are projections of actual right and left kernel bases.
    Loads may be arbitrary paired field-valued functionals; no rank or data premise
    is used. -/
theorem lownerJointMomentsReference_kernelField {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (rowLoad : Fin m → K × K)
    (columnLoad : Fin n → K × K) :
    ∃ moments, lownerJointMomentsReferenceField (lownerJointFrameOfMatrixField A rowLoad columnLoad) =
      some moments ∧ LownerJointKernelMeaningField A rowLoad columnLoad moments := by
  simpa only [lownerJointMomentsReferenceField, lownerJointFrameOfMatrixField, List.length_ofFn]
    using jointRead_kernelField n A rowLoad columnLoad 1


/-- Both ordered field-valued lists retain the actual kernel nullities. -/
theorem LownerJointKernelMeaningField.lengths {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} {R : Fin m → K × K} {C : Fin n → K × K}
    {M : List (K × K) × List (K × K)} (h : LownerJointKernelMeaningField A R C M) :
    M.1.length = Module.finrank K A.mulVecLin.ker ∧
      M.2.length = Module.finrank K A.transpose.mulVecLin.ker := by
  obtain ⟨dc, dr, ec, er, rfl⟩ := h
  have hc : Module.finrank K A.mulVecLin.ker = dc := by
    rw [← ec.finrank_eq, Module.finrank_pi_fintype]
    simp
  have hr : Module.finrank K A.transpose.mulVecLin.ker = dr := by
    rw [← er.finrank_eq, Module.finrank_pi_fintype]
    simp
  simp only [lownerJointKernelMoments_lengthField, hc, hr, and_self]

/- Rational compatibility wrappers: all original signatures are retained. -/
def lownerJointFrameOfMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (rowLoad : Fin m → ℚ × ℚ) (columnLoad : Fin n → ℚ × ℚ) : LownerJointFrame ℚ :=
  ⟨List.ofFn columnLoad, List.ofFn (fun i => ⟨rowLoad i, List.ofFn (A i)⟩)⟩


noncomputable def lownerJointKernelMoments {r c : Type*} [Fintype c]
    (A : Matrix r c ℚ) (load : c → ℚ × ℚ) {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker) : List (ℚ × ℚ) :=
  List.ofFn fun i : Fin d =>
    let v := (e (Pi.single i 1)).val
    ((fun j => (load j).1) ⬝ᵥ v, (fun j => (load j).2) ⬝ᵥ v)

theorem lownerJointKernelMoments_length {r c : Type*} [Fintype c]
    (A : Matrix r c ℚ) (load : c → ℚ × ℚ) {d : ℕ}
    (e : (Fin d → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker) :
    (lownerJointKernelMoments A load e).length = d :=
  lownerJointKernelMoments_lengthField A load e

def LownerJointKernelMeaning {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (rowLoad : Fin m → ℚ × ℚ) (columnLoad : Fin n → ℚ × ℚ)
    (moments : List (ℚ × ℚ) × List (ℚ × ℚ)) : Prop :=
  ∃ (dc dr : ℕ)
    (ec : (Fin dc → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker)
    (er : (Fin dr → ℚ) ≃ₗ[ℚ] A.transpose.mulVecLin.ker),
    moments = (lownerJointKernelMoments A columnLoad ec,
      lownerJointKernelMoments A.transpose rowLoad er)

private theorem jointKernel_reindex_mem
    {r c r' c' : Type*} [Fintype r] [Fintype c] [Fintype r'] [Fintype c']
    (A : Matrix r' c' ℚ) (er : r ≃ r') (ec : c ≃ c') (x : c' → ℚ) :
    x ∈ A.mulVecLin.ker ↔ (x ∘ ec) ∈ (A.submatrix er ec).mulVecLin.ker :=
  jointKernel_reindex_memField A er ec x

noncomputable def lownerJointKernelReindex
    {r c r' c' : Type*} [Fintype r] [Fintype c] [Fintype r'] [Fintype c']
    (A : Matrix r' c' ℚ) (er : r ≃ r') (ec : c ≃ c') :
    (A.submatrix er ec).mulVecLin.ker ≃ₗ[ℚ] A.mulVecLin.ker :=
  lownerJointKernelReindexField A er ec

theorem lownerJointKernelMoments_reindex
    {r c r' c' : Type*} [Fintype r] [Fintype c] [Fintype r'] [Fintype c']
    (A : Matrix r' c' ℚ) (er : r ≃ r') (ec : c ≃ c') (load : c' → ℚ × ℚ)
    {d : ℕ} (e : (Fin d → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker) :
    lownerJointKernelMoments (A.submatrix er ec) (load ∘ ec)
      (e.trans (lownerJointKernelReindex A er ec).symm) =
        lownerJointKernelMoments A load e :=
  lownerJointKernelMoments_reindexField A er ec load e

def lownerJointSchurLoad {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (load : Fin (m + 1) → ℚ × ℚ) :
    Fin m → ℚ × ℚ := fun i =>
  (lownerOrdinarySchurRhs A (fun j => (load j).1) i,
   lownerOrdinarySchurRhs A (fun j => (load j).2) i)


theorem lownerJointKernelMoments_pivot {m n d : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (hp : A 0 0 ≠ 0)
    (load : Fin (n + 1) → ℚ × ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (lownerOrdinarySchur A).mulVecLin.ker) :
    lownerJointKernelMoments A load (e.trans (lownerOrdinarySchurKernelEquiv A hp)) =
      lownerJointKernelMoments (lownerOrdinarySchur A) (lownerJointSchurLoad A.transpose load) e :=
  lownerJointKernelMoments_pivotField A hp load e

private noncomputable def jointCoordinateSplit (d : ℕ) :
    (Fin (d + 1) → ℚ) ≃ₗ[ℚ] ℚ × (Fin d → ℚ) :=
  jointCoordinateSplitField d

private theorem jointCoordinateSplit_apply (d : ℕ) (v : Fin (d + 1) → ℚ) :
    jointCoordinateSplit d v = (v 0, Fin.tail v) :=
  jointCoordinateSplit_applyField d v

noncomputable def lownerJointFreeKernelBasis {m n d : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (lownerOrdinaryZeroColumnTail A).mulVecLin.ker) :
    (Fin (d + 1) → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker :=
  lownerJointFreeKernelBasisField A h e

private theorem jointFreeKernelBasis_apply {m n d : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (lownerOrdinaryZeroColumnTail A).mulVecLin.ker)
    (v : Fin (d + 1) → ℚ) :
    (lownerJointFreeKernelBasis A h e v).val = Fin.cons (v 0) (e (Fin.tail v)).val :=
  jointFreeKernelBasis_applyField A h e v

theorem lownerJointKernelMoments_free {m n d : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0)
    (load : Fin (n + 1) → ℚ × ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (lownerOrdinaryZeroColumnTail A).mulVecLin.ker) :
    lownerJointKernelMoments A load (lownerJointFreeKernelBasis A h e) =
      load 0 :: lownerJointKernelMoments (lownerOrdinaryZeroColumnTail A) (Fin.tail load) e :=
  lownerJointKernelMoments_freeField A h load e

private noncomputable def jointEmptyRowsKernelBasis {n : ℕ}
    (A : Matrix (Fin 0) (Fin n) ℚ) : (Fin n → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker :=
  jointEmptyRowsKernelBasisField A

private noncomputable def jointEmptyColumnsKernelBasis {m : ℕ}
    (A : Matrix (Fin m) (Fin 0) ℚ) : (Fin 0 → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker :=
  jointEmptyColumnsKernelBasisField A

private theorem jointEmptyRows_moments {n : ℕ} (A : Matrix (Fin 0) (Fin n) ℚ)
    (load : Fin n → ℚ × ℚ) :
    lownerJointKernelMoments A load (jointEmptyRowsKernelBasis A) = List.ofFn load :=
  jointEmptyRows_momentsField A load

theorem lownerJointMomentsReference_kernel_empty {m : ℕ}
    (A : Matrix (Fin m) (Fin 0) ℚ) (rowLoad : Fin m → ℚ × ℚ)
    (columnLoad : Fin 0 → ℚ × ℚ) :
    ∃ moments, lownerJointMomentsReference (lownerJointFrameOfMatrix A rowLoad columnLoad) =
      some moments ∧ LownerJointKernelMeaning A rowLoad columnLoad moments :=
  lownerJointMomentsReference_kernel_emptyField A rowLoad columnLoad

private theorem jointUpdateRow_ofMatrix {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (load : Fin (m + 1) → ℚ × ℚ)
    (q : ℚ) (i : Fin m) :
    updateJointRow (rationalStep q (A 0 0))
      ⟨load 0, List.ofFn (A 0)⟩ ⟨load i.succ, List.ofFn (A i.succ)⟩ =
      some ⟨lownerJointSchurLoad A load i, List.ofFn (lownerOrdinarySchur A i)⟩ :=
  jointUpdateRow_ofMatrixField A load q i

private theorem jointUpdateFrame_ofMatrix {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ)
    (rowLoad : Fin (m + 1) → ℚ × ℚ) (columnLoad : Fin (n + 1) → ℚ × ℚ) (q : ℚ) :
    updateFrame (rationalStep q (A 0 0)) (columnLoad 0)
      (List.ofFn (fun j : Fin n => columnLoad j.succ))
      ⟨rowLoad 0, List.ofFn (A 0)⟩
      (List.ofFn (fun i : Fin m => ⟨rowLoad i.succ, List.ofFn (A i.succ)⟩)) =
      some (lownerJointFrameOfMatrix (lownerOrdinarySchur A)
        (lownerJointSchurLoad A rowLoad) (lownerJointSchurLoad A.transpose columnLoad)) :=
  jointUpdateFrame_ofMatrixField A rowLoad columnLoad q

private theorem jointZeroColumn_transpose_kernel {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0)
    (x : Fin m → ℚ) :
    x ∈ (lownerOrdinaryZeroColumnTail A).transpose.mulVecLin.ker ↔
      x ∈ A.transpose.mulVecLin.ker :=
  jointZeroColumn_transpose_kernelField A h x

private noncomputable def jointZeroColumnTransposeEquiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0) :
    (lownerOrdinaryZeroColumnTail A).transpose.mulVecLin.ker ≃ₗ[ℚ]
      A.transpose.mulVecLin.ker :=
  jointZeroColumnTransposeEquivField A h

private theorem jointKernelMoments_zeroColumn_transpose {m n d : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0)
    (load : Fin m → ℚ × ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (lownerOrdinaryZeroColumnTail A).transpose.mulVecLin.ker) :
    lownerJointKernelMoments A.transpose load
      (e.trans (jointZeroColumnTransposeEquiv A h)) =
      lownerJointKernelMoments (lownerOrdinaryZeroColumnTail A).transpose load e :=
  jointKernelMoments_zeroColumn_transposeField A h load e

private theorem jointSchur_transpose {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) :
    lownerOrdinarySchur A.transpose = (lownerOrdinarySchur A).transpose :=
  jointSchur_transposeField A

private theorem jointDropFirstColumn_ofMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (load : Fin m → ℚ × ℚ) :
    dropFirstColumn (List.ofFn (fun i =>
      (⟨load i, List.ofFn (A i)⟩ : LownerJointRow ℚ))) =
      List.ofFn (fun i => ⟨load i, List.ofFn (lownerOrdinaryZeroColumnTail A i)⟩) :=
  jointDropFirstColumn_ofMatrixField A load

private noncomputable def jointPivotRowEquiv {m : ℕ}
    (f : Fin m → LownerJointRow ℚ) (pivot : LownerJointRow ℚ)
    (rest : List (LownerJointRow ℚ)) (h : (List.ofFn f).Perm (pivot :: rest)) :
    Fin (rest.length + 1) ≃ Fin m :=
  jointPivotRowEquivField f pivot rest h

private theorem jointPivotRowEquiv_get {m : ℕ}
    (f : Fin m → LownerJointRow ℚ) (pivot : LownerJointRow ℚ)
    (rest : List (LownerJointRow ℚ)) (h : (List.ofFn f).Perm (pivot :: rest))
    (i : Fin (rest.length + 1)) :
    f (jointPivotRowEquiv f pivot rest h i) = (pivot :: rest)[i.val] :=
  jointPivotRowEquiv_getField f pivot rest h i

private theorem jointPivotRowEquiv_head {m : ℕ}
    (f : Fin m → LownerJointRow ℚ) (pivot : LownerJointRow ℚ)
    (rest : List (LownerJointRow ℚ)) (h : (List.ofFn f).Perm (pivot :: rest)) :
    f (jointPivotRowEquiv f pivot rest h 0) = pivot :=
  jointPivotRowEquiv_headField f pivot rest h

private theorem jointPivotRowEquiv_tail {m : ℕ}
    (f : Fin m → LownerJointRow ℚ) (pivot : LownerJointRow ℚ)
    (rest : List (LownerJointRow ℚ)) (h : (List.ofFn f).Perm (pivot :: rest)) :
    List.ofFn (fun i : Fin rest.length => f (jointPivotRowEquiv f pivot rest h i.succ)) =
      rest :=
  jointPivotRowEquiv_tailField f pivot rest h

private theorem jointKernelMeaning_free {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0)
    (R : Fin m → ℚ × ℚ) (C : Fin (n + 1) → ℚ × ℚ)
    (M : List (ℚ × ℚ) × List (ℚ × ℚ))
    (hM : LownerJointKernelMeaning (lownerOrdinaryZeroColumnTail A) R (Fin.tail C) M) :
    LownerJointKernelMeaning A R C (C 0 :: M.1, M.2) :=
  jointKernelMeaning_freeField A h R C M hM

private noncomputable def jointKernelMatrixCongr {r c : Type*} [Fintype c]
    (A B : Matrix r c ℚ) (h : A = B) : A.mulVecLin.ker ≃ₗ[ℚ] B.mulVecLin.ker :=
  jointKernelMatrixCongrField A B h

private theorem jointKernelMeaning_pivot {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ) (hp : A 0 0 ≠ 0)
    (R : Fin (m + 1) → ℚ × ℚ) (C : Fin (n + 1) → ℚ × ℚ)
    (M : List (ℚ × ℚ) × List (ℚ × ℚ))
    (hM : LownerJointKernelMeaning (lownerOrdinarySchur A)
      (lownerJointSchurLoad A R) (lownerJointSchurLoad A.transpose C) M) :
    LownerJointKernelMeaning A R C M :=
  jointKernelMeaning_pivotField A hp R C M hM

private theorem jointKernelMeaning_reindex {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (e : Fin k ≃ Fin m)
    (R : Fin m → ℚ × ℚ) (C : Fin n → ℚ × ℚ)
    (M : List (ℚ × ℚ) × List (ℚ × ℚ))
    (hM : LownerJointKernelMeaning (A.submatrix e (Equiv.refl _)) (R ∘ e) C M) :
    LownerJointKernelMeaning A R C M :=
  jointKernelMeaning_reindexField A e R C M hM

private theorem jointRead_kernel (n : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (R : Fin m → ℚ × ℚ)
    (C : Fin n → ℚ × ℚ) (q : ℚ) :
    ∃ M, readJoint rationalStep (fun _ p => p) n q (lownerJointFrameOfMatrix A R C) =
      some M ∧ LownerJointKernelMeaning A R C M :=
  jointRead_kernelField n A R C q

theorem lownerJointMomentsReference_kernel {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (rowLoad : Fin m → ℚ × ℚ)
    (columnLoad : Fin n → ℚ × ℚ) :
    ∃ moments, lownerJointMomentsReference (lownerJointFrameOfMatrix A rowLoad columnLoad) =
      some moments ∧ LownerJointKernelMeaning A rowLoad columnLoad moments :=
  lownerJointMomentsReference_kernelField A rowLoad columnLoad

private theorem jointKernel_finrank {r c : Type*} [Fintype c] {d : ℕ}
    {A : Matrix r c ℚ} (e : (Fin d → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker) :
    Module.finrank ℚ A.mulVecLin.ker = d := by
  rw [← e.finrank_eq, Module.finrank_pi_fintype]
  simp

/-- The actual basis interpretation includes both nullities, with multiplicity. -/
theorem LownerJointKernelMeaning.lengths {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ} {R : Fin m → ℚ × ℚ} {C : Fin n → ℚ × ℚ}
    {M : List (ℚ × ℚ) × List (ℚ × ℚ)} (h : LownerJointKernelMeaning A R C M) :
    M.1.length = Module.finrank ℚ A.mulVecLin.ker ∧
      M.2.length = Module.finrank ℚ A.transpose.mulVecLin.ker := by
  obtain ⟨dc, dr, ec, er, rfl⟩ := h
  simp only [lownerJointKernelMoments_length, jointKernel_finrank ec, jointKernel_finrank er,
    and_self]

/-- The checked integer reader has the same actual-kernel interpretation. -/
theorem lownerJointMoments_kernel {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (R : Fin m → ℚ × ℚ) (C : Fin n → ℚ × ℚ) :
    LownerJointKernelMeaning A R C (lownerJointMoments (lownerJointFrameOfMatrix A R C)) := by
  obtain ⟨M, hr, hM⟩ := lownerJointMomentsReference_kernel A R C
  rw [lownerJointMoments_eq_reference, hr]
  exact hM

private theorem jointBasisLinearMapZero {r c : Type*} [Fintype c] {d : ℕ}
    (A : Matrix r c ℚ) (e : (Fin d → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker)
    (L : A.mulVecLin.ker →ₗ[ℚ] ℚ) :
    L = 0 ↔ ∀ i : Fin d, L (e (Pi.single i 1)) = 0 := by
  constructor
  · intro h i
    rw [h, LinearMap.zero_apply]
  · intro h
    let b := (Pi.basisFun ℚ (Fin d)).map e
    apply b.ext
    intro i
    simpa [b, Pi.basisFun_apply] using h i

/-- Testing every returned ordered moment is exactly the old level-load test. -/
theorem lownerJointKernelMoments_level {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (V : Fin n → ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker) (z : ℚ) :
    lownerLambdaLevelLoad A V z = 0 ↔
      ∀ t ∈ lownerJointKernelMoments A (fun j => (1, V j)) e, t.2 = z * t.1 := by
  rw [jointBasisLinearMapZero A e]
  have hi (i : Fin d) :
      lownerLambdaLevelLoad A V z (e (Pi.single i 1)) = 0 ↔
        (∑ j, V j * (e (Pi.single i 1)).val j) =
          z * ∑ j, (e (Pi.single i 1)).val j := by
    simp only [lownerLambdaLevelLoad_apply, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, sub_eq_zero]
  constructor
  · intro h t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    simpa only [dotProduct, one_mul] using (hi i).mp (h i)
  · intro h i
    apply (hi i).mpr
    have ht := h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa only [dotProduct, one_mul] using ht

/-- The held dimension at every rational level is the source's dimension-minus-
    one test on these exact ordered moments. -/
theorem lownerJointKernelMoments_held {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (V : Fin n → ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker) (z : ℚ) :
    lownerLambdaHeld A V z =
      (lownerJointKernelMoments A (fun j => (1, V j)) e).length -
        if (∀ t ∈ lownerJointKernelMoments A (fun j => (1, V j)) e, t.2 = z * t.1)
        then 0 else 1 := by
  classical
  have h := lownerLambdaHeld_add_drop A V z
  rw [jointKernel_finrank e, lownerJointKernelMoments_level A V e] at h
  rw [lownerJointKernelMoments_length]
  split_ifs at * <;> omega

/-- Both sides of the joint fast reader recover the canonical held counts at
    every rational level. All dimensions and zero loads are included. -/
theorem lownerJointMoments_held {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (R : Fin m → ℚ) (C : Fin n → ℚ) (z : ℚ) :
    let M := lownerJointMoments (lownerJointFrameOfMatrix A (fun i => (1, R i)) (fun j => (1, C j)))
    (lownerLambdaHeld A C z = M.1.length -
      if (∀ t ∈ M.1, t.2 = z * t.1) then 0 else 1) ∧
    (lownerLambdaHeld A.transpose R z = M.2.length -
      if (∀ t ∈ M.2, t.2 = z * t.1) then 0 else 1) := by
  classical
  obtain ⟨dc, dr, ec, er, he⟩ :=
    lownerJointMoments_kernel A (fun i => (1, R i)) (fun j => (1, C j))
  dsimp only
  rw [he]
  exact ⟨lownerJointKernelMoments_held A C ec z,
    lownerJointKernelMoments_held A.transpose R er z⟩

#print axioms lownerJointMomentsReference_kernelField
#print axioms lownerJointMoments_held
#print axioms lownerJointMomentsReference_kernel
#print axioms lownerJointKernelMoments_reindex
#print axioms lownerJointMomentsReference_kernel_empty
#print axioms lownerJointKernelMoments_free
#print axioms lownerJointKernelMoments_pivot
end CatalanCore.Uniform.Content.Generic.UR





















