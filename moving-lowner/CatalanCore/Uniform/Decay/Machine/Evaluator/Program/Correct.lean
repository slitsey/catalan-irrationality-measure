module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.March
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Complete
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Geometry
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Enclosure
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Tail

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open MeasureTheory Set

theorem evaluate_correct_aux {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) (I : ℚ × ℚ)
    (h : evaluate A lo hi p = some I) :
    ∀ x : Fin n → ℝ, InBox lo hi x → ∀ y, A.IsBranch x y → A.Bounded x y →
      (I.1 : ℝ) ≤ (∫ t in Ioo (0 : ℝ) 1, A.integrand x y t).re ∧
      (∫ t in Ioo (0 : ℝ) 1, A.integrand x y t).re ≤ I.2 := by
  intro x hx y hy hb
  rw [evaluate] at h
  split_ifs at h with hg
  · let η := cutoff A.s p.L
    let d₁ : ℚ := (1 / 2 - η) / p.H
    let d₀ : ℚ := -(1 / 2 - η) / p.H
    let e : ℚ := 2 * p.ε + tailBudget A.C A.s p.L
    change (match starter A lo hi p with
      | none => none
      | some c => match march (stepper A lo hi p) d₁ p.H (1 / 2) c,
          march (stepper A lo hi p) d₀ p.H (1 / 2) c with
        | some J₁, some J₀ => some (J₁.1 - J₀.1 - e, J₁.1 - J₀.1 + e)
        | _, _ => none) = some I at h
    cases hc : starter A lo hi p with
    | none => simp only [hc, reduceCtorEq] at h
    | some c =>
      cases hm₁ : march (stepper A lo hi p) d₁ p.H (1 / 2) c with
      | none => simp only [hc, hm₁, reduceCtorEq] at h
      | some I₁ =>
        cases hm₀ : march (stepper A lo hi p) d₀ p.H (1 / 2) c with
        | none => simp only [hc, hm₁, hm₀, reduceCtorEq] at h
        | some I₀ =>
          simp only [hc, hm₁, hm₀, Option.some.injEq] at h
          subst I
          obtain ⟨hη, hη'⟩ := cutoff_bounds A.s hg.2.1
          have hpH := hg.2.2.1
          have hgrid₁ : ∀ j ≤ p.H, (((1 / 2 : ℚ) + j * d₁ : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
            intro j hj
            have hb := (grid_bounds hη hη' hpH hj).1
            have he : (((1 / 2 : ℚ) + j * d₁ : ℚ) : ℝ) = 1 / 2 + (j : ℝ) * ((1 / 2 - (η : ℝ)) / p.H) := by dsimp [d₁]; push_cast; ring
            rw [he]
            constructor <;> dsimp [η] at * <;> linarith [hb.1, hb.2]
          have hgrid₀ : ∀ j ≤ p.H, (((1 / 2 : ℚ) + j * d₀ : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
            intro j hj
            have hb := (grid_bounds hη hη' hpH hj).2
            have he : (((1 / 2 : ℚ) + j * d₀ : ℚ) : ℝ) = 1 / 2 + (j : ℝ) * (-(1 / 2 - (η : ℝ)) / p.H) := by dsimp [d₀]; push_cast; ring
            rw [he]
            constructor <;> dsimp [η] at * <;> linarith [hb.1, hb.2]
          have hstart : ‖toC c - y ((1 / 2 : ℚ) : ℝ)‖ ≤ p.ρ := by
            have hs := starter_sound hc x hx y hy
            simpa only [norm_sub_rev, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hs
          have h₁ := march_error (fun a b w s ha hb hs => stepper_sound ha hb hs) hx hy d₁ p.H (1 / 2) c I₁ hgrid₁ hstart hm₁
          have h₀ := march_error (fun a b w s ha hb hs => stepper_sound ha hb hs) hx hy d₀ p.H (1 / 2) c I₀ hgrid₀ hstart hm₀
          have hend := grid_ends η hpH
          have hmesh := mesh_size η hpH hη'
          change (HAdd.hAdd (1 / 2 : ℚ) (p.H * d₁) = 1 - η) ∧
            (HAdd.hAdd (1 / 2 : ℚ) (p.H * d₀) = η) at hend
          rw [hend.1] at h₁
          rw [hend.2] at h₀
          change (p.H : ℝ) * |(d₁ : ℝ)| = 1 / 2 - η ∧
            (p.H : ℝ) * |(d₀ : ℝ)| = 1 / 2 - η at hmesh
          rw [hmesh.1] at h₁
          rw [hmesh.2] at h₀
          norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sub] at h₁ h₀
          have hε : 0 ≤ (p.ε : ℝ) := by nlinarith [norm_nonneg ((∫ t in (1 / 2 : ℝ)..(1 - (η : ℝ)), A.integrand x y t) - toC I₁)]
          have hnum := numeric_enclosure hy hb hη hη' h₁ h₀
          rw [← tailBudget_eq A.C hg.1 p.L] at hnum
          have habs : |(∫ t in Ioo (0 : ℝ) 1, A.integrand x y t).re - ((I₁.1 : ℝ) - I₀.1)| ≤ (e : ℝ) := by
            apply hnum.trans
            dsimp [e]
            push_cast
            nlinarith [mul_nonneg hε hη.le]
          have ha := abs_le.mp habs
          simp only [Rat.cast_sub, Rat.cast_add]
          constructor <;> linarith

end CatalanCore.Uniform.Decay.Machine.ProgramAux
