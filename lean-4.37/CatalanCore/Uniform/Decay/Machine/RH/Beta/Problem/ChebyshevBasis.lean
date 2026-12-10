module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots
public import Mathlib.Algebra.Polynomial.Sequence

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Polynomial Set

noncomputable def chebyshevSequence : Polynomial.Sequence ℂ where
  elems' i := Polynomial.Chebyshev.T ℂ (i : ℤ)
  degree_eq' i := by simpa using Polynomial.Chebyshev.degree_T ℂ (i : ℤ)

theorem chebyshevSequence_unit (i : ℕ) : IsUnit (chebyshevSequence i).leadingCoeff :=
  isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (chebyshevSequence.ne_zero i))

theorem exists_chebyshev_expansion {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree < n) :
    ∃ a : Fin n → ℂ, P = ∑ i : Fin n, Polynomial.C (a i) * Polynomial.Chebyshev.T ℂ (i : ℤ) := by
  have heq : Set.range (fun i : Fin n => Polynomial.Chebyshev.T ℂ (i : ℤ)) =
      chebyshevSequence '' Iio n := by
    ext Q
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hmem : P ∈ Submodule.span ℂ (Set.range (fun i : Fin n => Polynomial.Chebyshev.T ℂ (i : ℤ))) := by
    rw [heq, chebyshevSequence.span_degreeLT (fun i _ => chebyshevSequence_unit i)]
    apply Polynomial.mem_degreeLT.mpr
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast hP)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨a, ?_⟩
  simpa only [Polynomial.smul_eq_C_mul] using ha.symm

#print axioms exists_chebyshev_expansion

end CatalanCore.Uniform.Decay.Machine.RH.Beta
