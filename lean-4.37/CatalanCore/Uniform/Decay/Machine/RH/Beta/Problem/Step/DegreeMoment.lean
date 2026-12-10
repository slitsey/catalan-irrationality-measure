module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Representation
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.BorderShift

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Matrix Set Filter Topology

noncomputable def degreeMoment (p : Tuple) (t k u v w : ℂ) (c : ℕ) : ℂ :=
  u * moment p t k ((p.n : ℤ) - p.g) c + v * moment p t k (-1 - p.g) c + w * constantMoment p c

theorem solved_next_moment {p : Tuple} (hp : p.Adm) (t k u v w : ℂ) :
    (∫ s in Icc (0 : ℝ) 1,
      fullDensity p t k u v w (solveFullMoments p t k u v w 0) s * (s : ℂ)^p.n) =
      degreeMoment p t k u v w p.n -
        dotProduct (fun c : Fin p.n => degreeMoment p t k u v w c)
          ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n)) := by
  have hx : solveFullMoments p t k u v w 0 =
      -((fun c : Fin p.n => degreeMoment p t k u v w c) ᵥ* (A p t k)⁻¹) := by
    unfold solveFullMoments solveMoments
    have hf : fullMomentTarget p t k u v w 0 = -(fun c : Fin p.n => degreeMoment p t k u v w c) := by
      funext c
      simp [fullMomentTarget, degreeMoment]
    rw [hf, Matrix.neg_vecMul]
  rw [fullDensity_moment hp t k u v w]
  change degreeMoment p t k u v w p.n +
    dotProduct (solveFullMoments p t k u v w 0) (fun r : Fin p.n => entry p t k r p.n) = _
  rw [hx, neg_dotProduct, ← dotProduct_mulVec]
  rfl

theorem solved_next_moment_n {p : Tuple} (hp : p.Adm) (t k u : ℂ) :
    (∫ s in Icc (0 : ℝ) 1,
      fullDensity p t k u 0 0 (solveFullMoments p t k u 0 0 0) s * (s : ℂ)^p.n) =
      u * (entry p t k p.n p.n - dotProduct (fun c : Fin p.n => entry p t k p.n c)
        ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n))) := by
  rw [solved_next_moment hp]
  simp only [degreeMoment, zero_mul, add_zero, ← entry_eq_moment]
  unfold dotProduct
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem solved_next_moment_ng {p : Tuple} (hp : p.Adm) (t k v : ℂ) :
    (∫ s in Icc (0 : ℝ) 1,
      fullDensity p t k 0 v 0 (solveFullMoments p t k 0 v 0 0) s * (s : ℂ)^p.n) =
      v * (entry (Move.ng.step p) t k 0 p.n -
        dotProduct (fun c : Fin p.n => entry (Move.ng.step p) t k 0 c)
          ((A p t k)⁻¹ *ᵥ (fun r : Fin p.n => entry p t k r p.n))) := by
  have he (c : ℕ) : moment p t k (-1 - p.g) c = entry (Move.ng.step p) t k 0 c := by
    simp only [entry_eq_moment, Move.step, Nat.cast_zero, zero_sub]
    have h : -1 - p.g = -(p.g + 1) := by ring
    rw [h]
    rfl
  rw [solved_next_moment hp]
  simp only [degreeMoment, zero_mul, zero_add, add_zero, he]
  unfold dotProduct
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  ring

#print axioms solved_next_moment_n
#print axioms solved_next_moment_ng
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
