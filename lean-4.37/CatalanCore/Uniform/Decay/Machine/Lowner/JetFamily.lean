module
public import CatalanCore.Uniform.Decay.Machine.Lowner.SymmetricKernel
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open scoped BigOperators

noncomputable def jetFamilyForm {I : Type*} [Fintype I] {m : ℕ} (w : I → ℂ)
    (A : I → ((Fin m → ℂ) →ₗ[ℂ] ℂ)) : LinearMap.BilinForm ℂ (Fin m → ℂ) :=
  ∑ i,w i • (LinearMap.mul ℂ ℂ).compl₁₂ (A i) (A i)

theorem jetFamilyForm_apply {I : Type*} [Fintype I] {m : ℕ} (w : I → ℂ)
    (A : I → ((Fin m → ℂ) →ₗ[ℂ] ℂ)) (u v : Fin m → ℂ) :
    jetFamilyForm w A u v=∑ i,w i*A i u*A i v := by
  simp only [jetFamilyForm,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.compl₁₂_apply,LinearMap.mul_apply',smul_eq_mul,mul_assoc]

theorem jetFamilyForm_symmetric {I : Type*} [Fintype I] {m : ℕ} (w : I → ℂ)
    (A : I → ((Fin m → ℂ) →ₗ[ℂ] ℂ)) : LinearMap.IsSymm (jetFamilyForm w A) := by
  constructor
  intro u v
  simp only [RingHom.id_apply,jetFamilyForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Compress any finite signed collection of jets to its ambient jet dimension. -/
theorem jet_family_compression {I : Type*} [Fintype I] {m : ℕ} (w : I → ℂ)
    (A : I → ((Fin m → ℂ) →ₗ[ℂ] ℂ)) :
    ∃ w' : Fin m → ℂ,∃ A' : Fin m → ((Fin m → ℂ) →ₗ[ℂ] ℂ),
      ∀ u v,(∑ i,w i*A i u*A i v)=∑ s,w' s*A' s u*A' s v := by
  simpa only [jetFamilyForm_apply] using
    symmetric_kernel_rankOne m (jetFamilyForm w A) (jetFamilyForm_symmetric w A)

/-- Over the complex numbers the finite kernel may use unit weights; all
constant coefficients are absorbed into the row linear forms. -/
theorem jet_family_sumSquares {I : Type*} [Fintype I] {m : ℕ} (w : I → ℂ)
    (A : I → ((Fin m → ℂ) →ₗ[ℂ] ℂ)) :
    ∃ A' : Fin m → ((Fin m → ℂ) →ₗ[ℂ] ℂ),
      ∀ u v,(∑ i,w i*A i u*A i v)=∑ s,A' s u*A' s v := by
  classical
  obtain ⟨w',A',h⟩ := jet_family_compression w A
  let r : Fin m → ℂ := fun s => Classical.choose (IsAlgClosed.isSquare (w' s))
  have hr (s : Fin m) : w' s=r s*r s := Classical.choose_spec (IsAlgClosed.isSquare (w' s))
  refine ⟨fun s => r s • A' s,?_⟩
  intro u v
  rw [h]
  apply Finset.sum_congr rfl
  intro s _
  simp only [LinearMap.smul_apply,smul_eq_mul,hr]
  ring

theorem linearForm_eq_sum_coeff {m : ℕ} (A : (Fin m → ℂ) →ₗ[ℂ] ℂ) (u : Fin m → ℂ) :
    A u=∑ j,A (Pi.single j 1)*u j := by
  classical
  have hs (i : Fin m) : (fun j : Fin m => if i=j then (1 : ℂ) else 0)=Pi.single i 1 := by
    funext j
    by_cases h : i=j
    · subst j; simp
    · simp [h,Pi.single_eq_of_ne (Ne.symm h)]
  simpa only [hs,smul_eq_mul,mul_comm] using LinearMap.pi_apply_eq_sum_univ A u

theorem jet_family_coeff_bound {m : ℕ} (w : Fin m → ℂ)
    (A : Fin m → ((Fin m → ℂ) →ₗ[ℂ] ℂ)) :
    ∃ C : ℝ,0<C ∧ (∀ i,‖w i‖≤C) ∧ ∀ i j,‖A i (Pi.single j 1)‖≤C := by
  classical
  let W : ℝ := ∑ i,‖w i‖
  let L : ℝ := ∑ i,∑ j,‖A i (Pi.single j 1)‖
  have hW : 0≤W := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hL : 0≤L := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  refine ⟨1+W+L,by linarith,?_,?_⟩
  · intro i
    have hi : ‖w i‖≤W := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  · intro i j
    have hj := Finset.single_le_sum (fun l (_ : l∈(Finset.univ : Finset (Fin m))) =>
      norm_nonneg (A i (Pi.single l 1))) (Finset.mem_univ j)
    have hi : (∑ l,‖A i (Pi.single l 1)‖)≤L := Finset.single_le_sum
      (f := fun s : Fin m => ∑ l : Fin m,‖A s (Pi.single l 1)‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
    linarith

#print axioms jet_family_compression
#print axioms jet_family_coeff_bound
end CatalanCore.Uniform.Decay.Machine.Lowner
