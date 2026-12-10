module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Core
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Step

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open MeasureTheory Set

def stepper {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (a b : ℚ) (w : ℚ × ℚ) : Option Step :=
  (Guess.step (Guess.prepare A lo hi p) a b w).orElse fun _ => Search.step A lo hi p a b w

def starter {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) : Option (ℚ × ℚ) :=
  (Guess.start (Guess.prepare A lo hi p)).orElse fun _ => Search.start A lo hi p

theorem stepper_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {a b : ℚ} {w : ℚ × ℚ} {s : Step}
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (hb : (b : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h : stepper A lo hi p a b w = some s) : s.Sound A lo hi p a b w := by
  have ha' : 0 < a ∧ a < 1 := ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
  have hb' : 0 < b ∧ b < 1 := ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  cases hg : Guess.step (Guess.prepare A lo hi p) a b w with
  | none => exact Search.step_sound ha' hb' (by simpa [stepper, hg] using h)
  | some v =>
    have hv : v = s := by simpa [stepper, hg] using h
    subst s
    exact Guess.step_sound ha' hb' hg

theorem starter_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params} {c : ℚ × ℚ}
    (h : starter A lo hi p = some c) : A.StartOK lo hi (toC c) p.ρ := by
  cases hg : Guess.start (Guess.prepare A lo hi p) with
  | none => exact Search.start_sound (by simpa [starter, hg] using h)
  | some v =>
    have hv : v = c := by simpa [starter, hg] using h
    subst c
    exact Guess.start_sound hg

theorem orElse_isSome {α : Type*} (a b : Option α) (hb : b.isSome) : (a.orElse fun _ => b).isSome := by
  cases a <;> simp_all

theorem march_succeeds {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {step : ℚ → ℚ → ℚ × ℚ → Option Step}
    (hvalid : ∀ (a b : ℚ) (w : ℚ × ℚ) (s : Step),
      (a : ℝ) ∈ Ioo (0 : ℝ) 1 → (b : ℝ) ∈ Ioo (0 : ℝ) 1 →
      step a b w = some s → s.Sound A lo hi p a b w)
    {x : Fin n → ℝ} {y : ℝ → ℂ} (hx : InBox lo hi x) (hy : A.IsBranch x y)
    (d : ℚ) (H : ℕ) (a : ℚ) (w : ℚ × ℚ)
    (hpoints : ∀ j ≤ H, ((a + (j : ℚ) * d : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1)
    (htotal : ∀ j < H, ∀ w : ℚ × ℚ, ‖toC w - y ((a + (j : ℚ) * d : ℚ) : ℝ)‖ ≤ p.ρ →
      (step (a + (j : ℚ) * d) (a + ((j + 1 : ℕ) : ℚ) * d) w).isSome)
    (hw : ‖toC w - y a‖ ≤ p.ρ) : (march step d H a w).isSome := by
  induction H generalizing a w with
  | zero => simp [march]
  | succ H ih =>
    have ht : (step a (a + d) w).isSome := by
      simpa using htotal 0 (by omega) w (by simpa using hw)
    cases hs : step a (a + d) w with
    | none => simp [hs] at ht
    | some s =>
      have ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1 := by simpa using hpoints 0 (by omega)
      have hb : ((a + d : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by simpa using hpoints 1 (by omega)
      have hp := hvalid a (a + d) w s ha hb hs
      have hw' := step_end_close hp ha hb hx hy hw
      have hshift (j : ℕ) : a + d + (j : ℚ) * d = a + ((j + 1 : ℕ) : ℚ) * d := by push_cast; ring
      have hpoints' : ∀ j ≤ H, (((a + d) + (j : ℚ) * d : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
        intro j hj
        rw [hshift]
        exact hpoints (j + 1) (by omega)
      have htotal' : ∀ j < H, ∀ w : ℚ × ℚ, ‖toC w - y (((a + d) + (j : ℚ) * d : ℚ) : ℝ)‖ ≤ p.ρ →
          (step ((a + d) + (j : ℚ) * d) ((a + d) + ((j + 1 : ℕ) : ℚ) * d) w).isSome := by
        intro j hj w hw
        simp only [hshift] at hw ⊢
        exact htotal (j + 1) (by omega) w hw
      have hr := ih (a + d) s.v hpoints' htotal' hw'
      cases he : march step d H (a + d) s.v <;> simp_all [march]

end CatalanCore.Uniform.Decay.Machine.ProgramAux
