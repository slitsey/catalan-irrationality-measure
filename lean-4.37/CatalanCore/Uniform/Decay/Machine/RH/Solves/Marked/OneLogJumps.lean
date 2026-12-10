module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneLogs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneJumps

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem one_log_germ {P : Parameters} (C : Curve P) (I : Fin 9) (hI : I = 5 ∨ I = 6)
    {x : ℝ} (hx : x ∈ C.interval I) :
    ∃ l : ℂ → ℂ, AnalyticAt ℂ l (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → (Complex.log (z - 1) = if I = 5 then l z + Real.pi * Complex.I else l z) ∧
        (Complex.log (1 - z) = if I = 5 then l z else l z - Real.pi * Complex.I)) ∧
      (z.im < 0 → (Complex.log (z - 1) = if I = 5 then l z - Real.pi * Complex.I else l z) ∧
        (Complex.log (1 - z) = if I = 5 then l z else l z + Real.pi * Complex.I)) := by
  let l : ℂ → ℂ := if I = 5 then (fun z => Complex.log (1 - z)) else (fun z => Complex.log (z - 1))
  have hl : AnalyticAt ℂ l (x : ℂ) := by
    rcases hI with rfl | rfl
    · apply (analyticAt_const.sub analyticAt_id).clog
      exact Or.inl (by simp; have hx1 : x < 1 := hx.2; linarith)
    · apply (analyticAt_id.sub analyticAt_const).clog
      exact Or.inl (by simp; have hx1 : 1 < x := hx.1; linarith)
  refine ⟨l, hl, ?_⟩
  intro z
  constructor
  · intro him
    have hh := one_log_minus_upper him
    rcases hI with rfl | rfl <;> simp only [l, ite_true, show (6 : Fin 9) ≠ 5 by decide, ite_false]
    · constructor
      · linear_combination -hh
      · trivial
    · exact ⟨True.intro, hh⟩
  · intro him
    have hh := one_log_minus_lower him
    rcases hI with rfl | rfl <;> simp only [l, ite_true, show (6 : Fin 9) ≠ 5 by decide, ite_false]
    · constructor
      · linear_combination -hh
      · trivial
    · exact ⟨True.intro, hh⟩

/-- The explicit logarithmic primitives restore the complete physical matrix jump near one. -/
theorem oneLogRaw_germ {P : Parameters} (C : Curve P) (I : Fin 9) (hI : I = 5 ∨ I = 6)
    {x : ℝ} (hx : x ∈ C.interval I) (hm : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1)
    (p : Beta.Tuple) (t k : ℂ) (A B D E f : ℂ → ℂ)
    (hA : AnalyticAt ℂ A (x : ℂ)) (hB : AnalyticAt ℂ B (x : ℂ))
    (hD : AnalyticAt ℂ D (x : ℂ)) (hE : AnalyticAt ℂ E (x : ℂ)) (hf : AnalyticAt ℂ f (x : ℂ))
    (hcol : ∀ z, f z = z ^ p.b * (1 - z) ^ p.q)
    (hrow : ∀ z : ℂ, z.im ≠ 0 → oneRowDensityA p t k z = A z + Beta.sq z * B z ∧
      oneRowDensityB p t k z = D z + Beta.sq z * E z) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G (x : ℂ) ∧ IsUnit (G x) ∧ ∀ z : ℂ,
      (0 < z.im → oneLogRaw A B D E f z = G z) ∧
      (z.im < 0 → oneLogRaw A B D E f z * Beta.jump p t k x z = G z) := by
  obtain ⟨q, hq, hq0, hqu, hqd⟩ := one_root_germ C I hI hx hm h1
  obtain ⟨l, hl, hlogs⟩ := one_log_germ C I hI hx
  let Lu : ℂ → ℂ := fun z => if I = 5 then l z + Real.pi * Complex.I else l z
  let Ru : ℂ → ℂ := fun z => if I = 5 then l z else l z - Real.pi * Complex.I
  have hLu : AnalyticAt ℂ Lu (x : ℂ) := by
    by_cases hi : I = 5
    · simpa only [Lu, if_pos hi] using hl.fun_add (analyticAt_const (v := (Real.pi : ℂ) * Complex.I))
    · simpa only [Lu, if_neg hi] using hl
  have hRu : AnalyticAt ℂ Ru (x : ℂ) := by
    by_cases hi : I = 5
    · simpa only [Ru, if_pos hi] using hl
    · simpa only [Ru, if_neg hi] using hl.fun_sub (analyticAt_const (v := (Real.pi : ℂ) * Complex.I))
  refine ⟨fun z => oneLogFrame (A z) (B z) (D z) (E z) (f z) (Lu z) (Ru z) (q z) (q z) * oneBase (q z),
    (oneLogFrame_analytic hA hB hD hE hf hLu hRu hq hq).mul (oneBase_analytic hq),
    (oneLogFrame_unit _ _ _ _ _ _ _ _ _).mul (oneBase_unit hq0), ?_⟩
  intro z
  constructor
  · intro him
    have hsq := hqu z him
    have hcut : Beta.cutSq z = q z := (Beta.sq_upper z him).symm.trans hsq
    have hlog := (hlogs z).1 him
    simp only [oneLogRaw, hsq, hcut, hlog.1, hlog.2, Lu, Ru]
  · intro him
    have hlog := (hlogs z).2 him
    rcases hI with rfl | rfl
    · have hsq : Beta.sq z = -q z := by simpa using hqd z him
      have hcut : Beta.cutSq z = q z := by linear_combination (Beta.sq_lower z him) - hsq
      have hxx : 0 < x ∧ x < 1 := by
        have ho := C.order
        change C.s₂ < x ∧ x < 1 at hx
        exact ⟨by linarith [ho.2.2.2.1, ho.2.2.2.2.1, hx.1], hx.2⟩
      simp only [oneLogRaw, hsq, hcut, hlog.1, hlog.2, Lu, Ru, ite_true] 
      rw [Matrix.mul_assoc, one_raw_left_jump p t k hxx z (q z), ← hcol z,
        ← Matrix.mul_assoc, oneLogFrame_left]
    · have hsq : Beta.sq z = q z := by simpa using hqd z him
      have hcut : Beta.cutSq z = -q z := by linear_combination (Beta.sq_lower z him) - hsq
      have hrows := hrow z (ne_of_lt him)
      rw [hsq] at hrows
      have hraw := one_raw_right_jump p t k hx.1 z
      rw [hsq] at hraw
      simp only [oneLogRaw, hsq, hcut, hlog.1, hlog.2, Lu, Ru, show (6 : Fin 9) ≠ 5 by decide, ite_false]
      rw [Matrix.mul_assoc, hraw, hrows.1, hrows.2,
        ← Matrix.mul_assoc, oneLogFrame_right]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
