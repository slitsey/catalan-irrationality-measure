module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialPairing

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

theorem unique_row {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {v : ℂ → Fin 4 → ℂ} (hv : IsRow p t k 0 v) :
    ∀ z : ℂ, z.im ≠ 0 → v z = 0 := by
  obtain ⟨x, hx⟩ := hv.first_columns_polynomial hp.1
  have hthird := hv.third_eq_polynomialCauchy hp x hx
  have hlast := hv.fourth_eq_polynomialLast hp x hthird
  have hx0 : x = 0 := row_eq_zero_of_pairing_eq_zero hD (hv.polynomial_pairing_zero hp x hlast)
  intro z hz
  have hfirst := hx z hz
  have h2 := hthird z hz
  have h3 := hlast z hz
  rw [hx0] at hfirst h2 h3
  funext i
  fin_cases i
  · simpa [branchPolynomial] using hfirst.1
  · simpa [branchPolynomial] using hfirst.2
  · simpa [polynomialCauchy] using h2
  · simpa [polynomialLast] using h3

#print axioms unique_row

end CatalanCore.Uniform.Decay.Machine.RH.Beta
