module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Core
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open MeasureTheory

abbrev Interval := ℚ × ℚ

def width (I : Interval) : ℚ := I.2 - I.1

def chooseBest : Option Interval → Option Interval → Option Interval
  | none, b => b
  | a, none => a
  | some I, some J => if width I ≤ width J then some I else some J

theorem chooseBest_mem {a b : Option Interval} {I : Interval} (h : chooseBest a b = some I) :
    a = some I ∨ b = some I := by
  cases a with
  | none => exact Or.inr h
  | some J =>
    cases b with
    | none => exact Or.inl h
    | some K =>
      simp only [chooseBest] at h
      split_ifs at h <;> simp_all

theorem chooseBest_left (I : Interval) (b : Option Interval) :
    ∃ J, chooseBest (some I) b = some J ∧ width J ≤ width I := by
  cases b with
  | none => exact ⟨I, rfl, le_rfl⟩
  | some K =>
    by_cases h : width I ≤ width K
    · exact ⟨I, by simp [chooseBest, h], le_rfl⟩
    · exact ⟨K, by simp [chooseBest, h], (lt_of_not_ge h).le⟩

theorem chooseBest_right (a : Option Interval) (I : Interval) :
    ∃ J, chooseBest a (some I) = some J ∧ width J ≤ width I := by
  cases a with
  | none => exact ⟨I, rfl, le_rfl⟩
  | some K =>
    by_cases h : width K ≤ width I
    · exact ⟨K, by simp [chooseBest, h], h⟩
    · exact ⟨I, by simp [chooseBest, h], le_rfl⟩

def scan (f : ℕ → Option Interval) : ℕ → Option Interval
  | 0 => none
  | k + 1 => chooseBest (scan f k) (f k)

theorem scan_mem {f : ℕ → Option Interval} {k : ℕ} {I : Interval} (h : scan f k = some I) :
    ∃ j < k, f j = some I := by
  induction k with
  | zero => simp [scan] at h
  | succ k ih =>
    rcases chooseBest_mem h with h | h
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨j, Nat.lt.step hj, he⟩
    · exact ⟨k, Nat.lt_succ_self _, h⟩

theorem scan_complete {f : ℕ → Option Interval} {j k : ℕ} {I : Interval}
    (hj : j < k) (hi : f j = some I) :
    ∃ J, scan f k = some J ∧ width J ≤ width I := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k
    · subst j
      simpa only [scan, hi] using chooseBest_right (scan f k) I
    · obtain ⟨J, hJ, hJI⟩ := ih (by omega)
      obtain ⟨K, hK, hKJ⟩ := chooseBest_left J (f k)
      exact ⟨K, by simpa only [scan, hJ] using hK, hKJ.trans hJI⟩

abbrev SettingsCode := ℕ × ℕ × ℚ × ℚ × ℕ × ℕ × ℕ

def paramsOfCode : SettingsCode → Params
  | ⟨L, H, ρ, ε, M, m, B⟩ => ⟨L, H, ρ, ε, M, m, B⟩

def settings (j : ℕ) : Params :=
  paramsOfCode ((Encodable.decode (α := SettingsCode) j).getD (0, 0, 0, 0, 0, 0, 0))

theorem settings_surjective (p : Params) : ∃ j, settings j = p := by
  refine ⟨Encodable.encode ((p.L, p.H, p.ρ, p.ε, p.M, p.m, p.B) : SettingsCode), ?_⟩
  cases p
  simp [settings, paramsOfCode]

def run {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (k : ℕ) : Option Interval :=
  scan (fun j => evaluate A lo hi (settings j)) k

def EvaluationCorrect : Prop := ∀ {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) (I : Interval),
  evaluate A lo hi p = some I → ∀ x : Fin n → ℝ, InBox lo hi x → ∀ y, A.IsBranch x y → A.Bounded x y →
    (I.1 : ℝ) ≤ (∫ t in Set.Ioo (0 : ℝ) 1, A.integrand x y t).re ∧
    (∫ t in Set.Ioo (0 : ℝ) 1, A.integrand x y t).re ≤ I.2

def EvaluationAccurate : Prop := ∀ {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ), A.BoundedNear x → ∀ ε > (0 : ℝ),
  ∃ p : Params, ∃ δ > (0 : ℝ), ∀ lo hi : Fin n → ℚ,
    (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δ) →
      ∃ I, evaluate A lo hi p = some I ∧ (I.2 : ℝ) - I.1 < ε

def makeEvaluator (hcorrect : EvaluationCorrect) (haccurate : EvaluationAccurate) : Evaluator where
  run := run
  correct := by
    intro n A lo hi k I h
    obtain ⟨j, hj, he⟩ := scan_mem h
    exact hcorrect A lo hi (settings j) I he
  accurate := by
    intro n A x hx ε hε
    obtain ⟨p, δ, hδ, hp⟩ := haccurate A x hx ε hε
    obtain ⟨j, hj⟩ := settings_surjective p
    refine ⟨j + 1, δ, hδ, fun k hk lo hi hbox => ?_⟩
    obtain ⟨I, hI, hwidth⟩ := hp lo hi hbox
    have hcode : evaluate A lo hi (settings j) = some I := by rw [hj]; exact hI
    obtain ⟨J, hJ, hJI⟩ := scan_complete (f := fun t => evaluate A lo hi (settings t)) (by omega : j < k) hcode
    refine ⟨J, hJ, ?_⟩
    have hw : (J.2 : ℝ) - J.1 ≤ (I.2 : ℝ) - I.1 := by
      dsimp [width] at hJI
      exact_mod_cast hJI
    exact hw.trans_lt hwidth

end CatalanCore.Uniform.Decay.Machine.ProgramAux
