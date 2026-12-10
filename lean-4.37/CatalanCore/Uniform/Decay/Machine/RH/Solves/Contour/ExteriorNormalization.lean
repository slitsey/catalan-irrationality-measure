module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorPhases
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem exterior_weight_phase {P : Parameters} (C : Curve P) (j : ℕ) (t : ℂ) (o : Offset P)
    (I : Fin 9) (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ} (hx : x ∈ C.interval I) (a : Fin 4) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g a x)-C.g a x)) =
      weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t I a x := by
  rcases hI with rfl | rfl | rfl
  · have hh := left_exterior_phase C j hx a
    fin_cases a <;> simpa [weights] using hh
  · fin_cases a
    · simpa [weights] using positive_gap_first_phase C j hx
    · simpa [weights] using positive_gap_second_phase C j hx
    · simpa [weights] using second_diagonal_phase C j 6 (Or.inr (Or.inr (Or.inr rfl))) hx
    · simpa [weights] using third_diagonal_phase C j 6 (by norm_num) hx
  · have hh := right_exterior_phase C j hx a
    fin_cases a <;> simpa [weights] using hh

theorem exterior_identity_normalization {P : Parameters} (C : Curve P) (j : ℕ) (t : ℂ) (o : Offset P)
    (I : Fin 9) (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ} (hx : x ∈ C.interval I) :
    outerSide C j false x * (outerSide C j true x)⁻¹ = model P C j t o I x := by
  let d : Fin 4 → ℂ := fun a => outerSide C j false x a a
  let e : Fin 4 → ℂ := fun a => outerSide C j true x a a
  have hd : diagonal d = outerSide C j false x := by simp only [d,outerSide,Matrix.diagonal_apply_eq]
  have he : diagonal e = outerSide C j true x := by simp only [e,outerSide,Matrix.diagonal_apply_eq]
  have hs : ∀ a, Ends.sheet I a = a := by rcases hI with rfl | rfl | rfl <;> simp [Ends.sheet]
  ext r a
  have hh := diagonal_sandwich d e (outerSide_entry_ne_zero C j true x) (1 : Mat) r a
  rw [hd,he] at hh
  simp only [Matrix.mul_one] at hh
  rw [hh]
  dsimp only [d,e]
  by_cases hr : r = a
  · subst r
    simp only [Matrix.one_apply_eq,mul_one,model,hs,ite_true]
    rw [outer_diagonal_ratio,exterior_weight_phase C j t o I hI hx]
  · simp [Matrix.one_apply,hr,model,hs]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

