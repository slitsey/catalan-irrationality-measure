module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FinitePairProfile
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.ResidueOrder
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Polynomial

theorem zeroMatching_remaining_factors {p : ℂ[X]} {L A B : ℂ} (hL : L≠0)
    (c : Fin 4 → ℂ) (hf : p=C L*∏ i : Fin 4,(X-C (c i)))
    (hp : p=C L*(X-C A)^2*X*(X-C B)) (h0 : c 0=A) (h1 : c 1=A) :
    (c 2=0 ∧ c 3=B) ∨ (c 2=B ∧ c 3=0) := by
  have hn : C L*(X-C A)^2 ≠ (0:ℂ[X]) :=
    mul_ne_zero (C_ne_zero.mpr hL) (pow_ne_zero _ (X_sub_C_ne_zero A))
  have he : (X-C (c 2))*(X-C (c 3))=X*(X-C B) := by
    apply mul_left_cancel₀ hn
    calc
      _ = p := by rw [hf]; simp only [Fin.prod_univ_succ]; simp [h0,h1]; ring
      _ = _ := by rw [hp]; ring
  have hprod : c 2*c 3=0 := by
    have hh:=congrArg (Polynomial.eval 0) he
    simp only [eval_mul,eval_sub,eval_X,eval_C] at hh
    linear_combination hh
  have hsum : c 2+c 3=B := by
    have hh:=congrArg (Polynomial.eval 1) he
    simp only [eval_mul,eval_sub,eval_X,eval_C] at hh
    linear_combination -hh+hprod
  rcases mul_eq_zero.mp hprod with he2|he3
  · left
    exact ⟨he2,by simpa only [he2,zero_add] using hsum⟩
  · right
    exact ⟨by simpa only [he3,add_zero] using hsum,he3⟩

#print axioms zeroMatching_remaining_factors
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
