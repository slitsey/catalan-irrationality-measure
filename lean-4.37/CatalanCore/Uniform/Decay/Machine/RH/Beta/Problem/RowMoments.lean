module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.EntryIntegrability
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Algebra

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Matrix

/-- The pairing of one Laurent monomial with one column monomial. -/
noncomputable def moment (p : Tuple) (t k : ℂ) (e : ℤ) (c : ℕ) : ℂ :=
  entry {p with g := -e} t k 0 c

theorem entry_eq_moment (p : Tuple) (t k : ℂ) (r c : ℕ) :
    entry p t k r c = moment p t k ((r : ℤ) - p.g) c := by
  simp only [moment, entry, integrand, Nat.cast_zero, zero_sub, neg_neg]

theorem integrable_moment_integrand {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (e : ℤ) (c : ℕ) (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Integrable (fun z : ℝ => weight t k z * (integrand {p with g := -e} 0 c z : ℂ)) := by
  rcases hp with ⟨hn, hg, h2g, hb, hq, hh, hC⟩
  have hf : Integrable (integrand {p with g := -e} 0 c) :=
    integrable_integrand_of_exponents (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega) 0 c (by dsimp; omega) (by dsimp; omega)
  exact integrable_weight_mul hf.ofReal t k

noncomputable def solveMoments (p : Tuple) (t k : ℂ) (v : Fin p.n → ℂ) : Fin p.n → ℂ :=
  v ᵥ* (A p t k)⁻¹

theorem solveMoments_pairing {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0)
    (v : Fin p.n → ℂ) : solveMoments p t k v ᵥ* A p t k = v := by
  rw [solveMoments, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD), Matrix.vecMul_one]

/-- The lower Laurent coefficients cancel the moments of the prescribed leading term. -/
noncomputable def correction (p : Tuple) (t k : ℂ) (e : ℤ) (a : ℂ) : Fin p.n → ℂ :=
  solveMoments p t k (fun c => -a * moment p t k e c)

theorem correction_moments {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0)
    (e : ℤ) (a : ℂ) (c : Fin p.n) :
    a * moment p t k e c + ∑ r : Fin p.n, correction p t k e a r * entry p t k r c = 0 := by
  have hh := congrFun (solveMoments_pairing hD (fun c => -a * moment p t k e c)) c
  change (∑ r : Fin p.n, correction p t k e a r * entry p t k r c) =
    -a * moment p t k e c at hh
  rw [hh]
  ring

#print axioms integrable_moment_integrand
#print axioms correction_moments

end CatalanCore.Uniform.Decay.Machine.RH.Beta
