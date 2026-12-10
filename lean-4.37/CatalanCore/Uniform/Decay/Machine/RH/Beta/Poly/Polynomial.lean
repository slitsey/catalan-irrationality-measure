module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Determinant
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Entry
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Integrability

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open CatalanMeasure.Parametric

/-- The determinant polynomial, including the empty matrix at size zero. -/
theorem E_poly_proof {P : Parameters} (hP : Admissible P) (j : ℕ) :
    ∃ p : MvPolynomial (Fin 3) ℂ, (∀ i, p.degreeOf i ≤ P.n0 * j) ∧
      ∀ t k d, MvPolynomial.eval ![t, k, d] p = E P j t k d := by
  classical
  by_cases hj : j = 0
  · subst j
    refine ⟨1, by simp, ?_⟩
    intro t k d
    have hn0 : (nominal P 0).n = 0 := by simp [nominal, Parameters.n]
    haveI : IsEmpty (Fin (nominal P 0).n) := by rw [hn0]; infer_instance
    simp [E, Matrix.det_isEmpty]
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj
  let p₀ := nominal P j
  obtain ⟨p, hp, he⟩ := affine_pencil_polynomial
    (A p₀ 0 0) (A p₀ 1 0 - A p₀ 0 0) (A p₀ 1 1 - A p₀ 1 0) (L P j)
  refine ⟨p, ?_, ?_⟩
  · intro i
    simpa [p₀, nominal, Parameters.n] using hp i
  · intro t k d
    rw [he, E]
    congr 1
    ext r c
    change entry p₀ 0 0 r c + t * (entry p₀ 1 0 r c - entry p₀ 0 0 r c) +
      (t * k) * (entry p₀ 1 1 r c - entry p₀ 1 0 r c) + d * L P j r c =
      entry p₀ t k r c + d * L P j r c
    rw [entry_affine_of_integrable p₀ r c (integrable_nominal_integrand hP hjpos r c r.isLt) t k]

end CatalanCore.Uniform.Decay.Machine.RH.Beta

