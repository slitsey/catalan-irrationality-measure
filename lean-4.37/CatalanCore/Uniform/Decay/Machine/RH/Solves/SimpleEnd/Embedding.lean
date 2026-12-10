module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Block

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Matrix Set
open scoped Matrix.Norms.Operator

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ

def place (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (A B : Mat2) : Mat4 :=
  Matrix.reindexRingEquiv ℂ e.symm (Matrix.fromBlocks A 0 0 B)

theorem place_mul (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (A B C D : Mat2) :
    place e A B * place e C D = place e (A * C) (B * D) := by
  unfold place
  rw [← map_mul]
  simp [Matrix.fromBlocks_multiply]

theorem place_unit (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) {A B : Mat2}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (place e A B) := by
  apply IsUnit.map (Matrix.reindexRingEquiv ℂ e.symm).toMonoidHom
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_fromBlocks_zero₂₁]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hA).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp hB)

theorem place_jump (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) {A A' B B' J K : Mat2}
    (hA : A = A' * J) (hB : B = B' * K) :
    place e A B = place e A' B' * place e J K := by
  rw [place_mul, hA, hB]

theorem place_differentiableOn (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2))
    {U : Set ℂ} {A B : ℂ → Mat2} (hA : DifferentiableOn ℂ A U)
    (hB : DifferentiableOn ℂ B U) :
    DifferentiableOn ℂ (fun z => place e (A z) (B z)) U := by
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  change DifferentiableOn ℂ
    (fun z => (Matrix.fromBlocks (A z) 0 0 (B z)) (e i) (e j)) U
  cases e i with
  | inl a =>
    cases e j with
    | inl b => exact differentiableOn_pi.mp (differentiableOn_pi.mp hA a) b
    | inr b => exact differentiableOn_const (0 : ℂ)
  | inr a =>
    cases e j with
    | inl b => exact differentiableOn_const (0 : ℂ)
    | inr b => exact differentiableOn_pi.mp (differentiableOn_pi.mp hB a) b

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
