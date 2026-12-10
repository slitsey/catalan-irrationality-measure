module

public import CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryFormulaKernelStep

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open Matrix Finset


variable {K : Type} [Field K] [DecidableEq K]

/-- The residual matrix at a free first column. -/
def lownerOrdinaryZeroColumnTailField {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) K) :
    Matrix (Fin m) (Fin n) K := fun i j => A i j.succ

private theorem ordinaryZeroColumn_kernelField {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0)
    (x : Fin (n + 1) → K) :
    A *ᵥ x = 0 ↔ lownerOrdinaryZeroColumnTailField A *ᵥ Fin.tail x = 0 := by
  simp only [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    h, zero_mul, zero_add, Pi.zero_apply, lownerOrdinaryZeroColumnTailField, Fin.tail]

/-- At a free column the independent head coordinate is retained. This is the
    written evalEquivZero construction, expressed without a chosen basis. -/
noncomputable def lownerOrdinaryZeroColumnKernelEquivField {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0) :
    (K × (lownerOrdinaryZeroColumnTailField A).mulVecLin.ker) ≃ₗ[K] A.mulVecLin.ker where
  toFun x := ⟨Fin.cons x.1 x.2.val, LinearMap.mem_ker.mpr ((ordinaryZeroColumn_kernelField A h _).mpr (by
    simpa only [Fin.tail_cons, Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp x.2.property))⟩
  invFun x := (x.val 0, ⟨Fin.tail x.val, LinearMap.mem_ker.mpr ((ordinaryZeroColumn_kernelField A h _).mp (LinearMap.mem_ker.mp x.property))⟩)
  left_inv x := by
    apply Prod.ext
    · simp
    · apply Subtype.ext; simp
  right_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  map_add' x y := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  map_smul' a x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

theorem lownerOrdinaryZeroColumnKernelEquiv_momentField {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) K) (h : ∀ i, A i 0 = 0)
    (W : Fin (n + 1) → K) (x : K × (lownerOrdinaryZeroColumnTailField A).mulVecLin.ker) :
    W ⬝ᵥ (lownerOrdinaryZeroColumnKernelEquivField A h x).val =
      W 0 * x.1 + Fin.tail W ⬝ᵥ x.2.val := by
  have hv : (lownerOrdinaryZeroColumnKernelEquivField A h x).val = Fin.cons x.1 x.2.val := rfl
  rw [hv]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

def lownerOrdinaryZeroColumnTail {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) :
    Matrix (Fin m) (Fin n) ℚ := fun i j => A i j.succ

private theorem ordinaryZeroColumn_kernel {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0)
    (x : Fin (n + 1) → ℚ) :
    A *ᵥ x = 0 ↔ lownerOrdinaryZeroColumnTail A *ᵥ Fin.tail x = 0 :=
  ordinaryZeroColumn_kernelField A h x

noncomputable def lownerOrdinaryZeroColumnKernelEquiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0) :
    (ℚ × (lownerOrdinaryZeroColumnTail A).mulVecLin.ker) ≃ₗ[ℚ] A.mulVecLin.ker :=
  lownerOrdinaryZeroColumnKernelEquivField A h

theorem lownerOrdinaryZeroColumnKernelEquiv_moment {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (h : ∀ i, A i 0 = 0)
    (W : Fin (n + 1) → ℚ) (x : ℚ × (lownerOrdinaryZeroColumnTail A).mulVecLin.ker) :
    W ⬝ᵥ (lownerOrdinaryZeroColumnKernelEquiv A h x).val =
      W 0 * x.1 + Fin.tail W ⬝ᵥ x.2.val :=
  lownerOrdinaryZeroColumnKernelEquiv_momentField A h W x

#print axioms lownerOrdinaryZeroColumnKernelEquiv_momentField
#print axioms lownerOrdinaryZeroColumnKernelEquiv_moment
end CatalanCore.Uniform.Content.Generic.UR
