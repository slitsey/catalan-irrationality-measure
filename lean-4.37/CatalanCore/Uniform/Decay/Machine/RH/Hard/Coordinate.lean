module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

/-- Restrict a polynomial in three variables to one coordinate line. -/
theorem exists_coordinate_polynomial (p : MvPolynomial (Fin 3) ℂ)
    (xs : Fin 3 → ℂ) (i : Fin 3) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ p.degreeOf i ∧
      ∀ z, q.eval z = MvPolynomial.eval (Function.update xs i z) p := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  let f := MvPolynomial.rename e p
  let s : Fin 2 → ℂ := fun a => xs (e a.succ)
  let q := (MvPolynomial.finSuccEquiv ℂ 2 f).map (MvPolynomial.eval s)
  refine ⟨q, ?_, ?_⟩
  · calc
      q.natDegree ≤ (MvPolynomial.finSuccEquiv ℂ 2 f).natDegree := Polynomial.natDegree_map_le
      _ = f.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv f
      _ = p.degreeOf i := by
        have he : e i = 0 := by simp [e]
        change (MvPolynomial.rename e p).degreeOf 0 = _
        rw [← he, MvPolynomial.degreeOf_rename_of_injective e.injective]
  · intro z
    change ((MvPolynomial.finSuccEquiv ℂ 2 f).map (MvPolynomial.eval s)).eval z = _
    rw [← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename]
    apply congrArg (fun v => MvPolynomial.eval v p)
    funext a
    change (Fin.cons z s : Fin 3 → ℂ) (e a) = Function.update xs i z a
    by_cases ha : a = i
    · subst a
      simp [e]
    · have he0 : e a ≠ 0 := by
        intro hh
        have hei : e i = 0 := by simp [e]
        exact ha (e.injective (hh.trans hei.symm))
      obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr he0
      rw [← hb, Fin.cons_succ]
      change xs (e b.succ) = Function.update xs i z a
      rw [Function.update_of_ne ha]
      congr 1
      rw [hb]
      simp [e]
end CatalanCore.Uniform.Decay.Machine.RH.Hard





