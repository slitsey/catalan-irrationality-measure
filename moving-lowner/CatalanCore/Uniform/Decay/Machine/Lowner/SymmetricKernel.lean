module
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open scoped BigOperators

/-- Every symmetric jet kernel on m coordinates has at most m rank-one labels,
including degenerate kernels and cancellation of leading coefficients. -/
theorem symmetric_kernel_rankOne (m : ℕ)
    (B : LinearMap.BilinForm ℂ (Fin m → ℂ)) (hB : B.IsSymm) :
    ∃ w : Fin m → ℂ,∃ A : Fin m → ((Fin m → ℂ) →ₗ[ℂ] ℂ),
      ∀ u v,B u v=∑ s,w s*A s u*A s v := by
  classical
  have hb : ∃ b : Module.Basis (Fin m) ℂ (Fin m → ℂ),B.IsOrthoᵢ b := by
    obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
    have hdim : Module.finrank ℂ (Fin m → ℂ)=m := Module.finrank_fin_fun ℂ
    refine ⟨b.reindex (finCongr hdim),?_⟩
    intro i j hij
    simpa only [Function.onFun,Module.Basis.reindex_apply] using
      hb ((finCongr hdim).symm.injective.ne hij)
  obtain ⟨b,hb⟩ := hb
  refine ⟨fun s => B (b s) (b s),fun s => b.coord s,?_⟩
  intro u v
  have hexp := LinearMap.sum_repr_mul_repr_mul b b (B := B) u v
  have hexp' : (∑ i,∑ j,b.repr u i*b.repr v j*B (b i) (b j))=B u v := by
    simpa [Finsupp.sum_fintype,smul_eq_mul,mul_assoc] using hexp
  rw [← hexp']
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [Module.Basis.coord_apply]
    ring
  · intro j _ hji
    have hz := hb (Ne.symm hji)
    simp only [hz,mul_zero]
  · simp

#print axioms symmetric_kernel_rankOne
end CatalanCore.Uniform.Decay.Machine.Lowner
