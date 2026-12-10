module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneModel

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem one_root_germ {P : Parameters} (C : Curve P) (I : Fin 9)
    (hI : I = 5 ∨ I = 6) {x : ℝ} (hx : x ∈ C.interval I)
    (hm : x ≠ -1) (h1 : x ≠ 1) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q (x : ℂ) ∧ q x ≠ 0 ∧
      (∀ z : ℂ, 0 < z.im → Beta.sq z = q z) ∧
      ∀ z : ℂ, z.im < 0 → Beta.sq z = if I = 5 then -q z else q z := by
  let q : ℂ → ℂ := if I = 5 then Beta.cutSq else Beta.sq
  have hq : AnalyticAt ℂ q (x : ℂ) := by
    rcases hI with rfl | rfl
    · apply Beta.analyticAt_cutSq
      change C.s₂ < x ∧ x < 1 at hx
      have ho := C.order
      exact ⟨by linarith [ho.2.2.2.1, ho.2.2.2.2.1, hx.1], hx.2⟩
    · exact Beta.analyticAt_sq_positive hx.1
  have hq0 : q x ≠ 0 := by
    have hs : q x ^ 2 = (x : ℂ) ^ 2 - 1 := by
      rcases hI with rfl | rfl
      · exact Beta.cutSq_squared _
      · exact Beta.sq_squared _
    intro hh
    rw [hh, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hs
    have hxC : (x : ℂ) ^ 2 - 1 ≠ 0 := by
      rw [show (x : ℂ) ^ 2 - 1 = ((x : ℂ) - 1) * ((x : ℂ) + 1) by ring]
      apply mul_ne_zero
      · exact sub_ne_zero.mpr (by exact_mod_cast h1)
      · intro he
        apply hm
        have hxN : (x : ℂ) = -1 := by linear_combination he
        exact_mod_cast hxN
    exact hxC hs.symm
  refine ⟨q, hq, hq0, ?_, ?_⟩
  · intro z hz
    rcases hI with rfl | rfl
    · exact Beta.sq_upper z hz
    · rfl
  · intro z hz
    rcases hI with rfl | rfl
    · simpa [q] using Beta.sq_lower z hz
    · simp [q]

theorem oneBase_germ {P : Parameters} (C : Curve P) (I : Fin 9)
    (hI : I = 5 ∨ I = 6) {x : ℝ} (hx : x ∈ C.interval I)
    (hm : x ≠ -1) (h1 : x ≠ 1) :
    ∃ A : ℂ → Mat, AnalyticAt ℂ A (x : ℂ) ∧ IsUnit (A x) ∧ ∀ z : ℂ,
      (0 < z.im → oneBase (Beta.sq z) = A z) ∧
      (z.im < 0 → oneBase (Beta.sq z) * (if I = 5 then zeroLower 1 else 1) = A z) := by
  obtain ⟨q, hq, hq0, hqu, hqd⟩ := one_root_germ C I hI hx hm h1
  refine ⟨fun z => oneBase (q z), oneBase_analytic hq, oneBase_unit hq0, ?_⟩
  intro z
  constructor
  · intro hz
    rw [hqu z hz]
  · intro hz
    rw [hqd z hz]
    split_ifs
    · exact oneBase_monodromy _
    · simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
