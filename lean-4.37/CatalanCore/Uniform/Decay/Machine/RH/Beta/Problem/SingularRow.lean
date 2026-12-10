module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowNormalization

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Matrix

theorem polynomialRow_negative_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) : ∃ C : ℝ, ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 →
      ‖polynomialRow t k x z 0‖ ≤ C ∧ ‖polynomialRow t k x z 1‖ ≤ C ∧
      ‖polynomialRow t k x z 2‖ ≤ C * ‖z + 1‖ ^ (-1 / 2 : ℝ) ∧ ‖polynomialRow t k x z 3‖ ≤ C := by
  obtain ⟨A, hA0, hA⟩ := polynomial_branches_bound (branchPolynomial x)
  obtain ⟨B, hB⟩ := polynomialCauchy_negative_endpoint_bound hp t k x
  obtain ⟨C, hC0, hC⟩ := polynomialLast_endpoint_bound hp t k x (by norm_num : ‖(-1 : ℂ)‖ < 3)
  refine ⟨A + max B 0 + C, ?_⟩
  have hb : ∀ᶠ z : ℂ in 𝓝 (-1 : ℂ), ‖z‖ < 3 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem (by norm_num : ‖(-1 : ℂ)‖ < 3))
  filter_upwards [hb, hB, hC] with z hz hBz hCz
  intro hi
  refine ⟨(hA z hz.le).2.trans (by linarith [le_max_right B 0]),
    (hA z hz.le).1.trans (by linarith [le_max_right B 0]), ?_,
    (hCz hi).trans (by linarith [le_max_right B 0])⟩
  exact (hBz hi).trans (mul_le_mul_of_nonneg_right
    (by linarith [le_max_left B 0] : B ≤ A + max B 0 + C) (Real.rpow_nonneg (norm_nonneg _) _))

theorem isRow_polynomialRow {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ)
    (hx : x ᵥ* A p t k = 0) : IsRow p t k 0 (polynomialRow t k x) where
  holo := polynomialRow_holo hp t k x
  jump := polynomialRow_jump hp t k x
  zero := polynomialRow_regular_endpoint_bound hp t k x (Or.inl rfl)
  one := polynomialRow_regular_endpoint_bound hp t k x (Or.inr rfl)
  neg_one := polynomialRow_negative_endpoint_bound hp t k x
  infty := polynomialRow_infty hp t k x hx

theorem coeff_branchPolynomial {n : ℕ} (x : Fin n → ℂ) (r : Fin n) :
    (branchPolynomial x).coeff r = x r := by
  classical
  rw [branchPolynomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single r]
  · exact Polynomial.coeff_monomial_same _ _
  · intro b _ hbr
    exact Polynomial.coeff_monomial_of_ne _ (by exact fun h => hbr (Fin.ext h.symm))
  · simp

theorem polynomialRow_nonzero {p : Tuple} (t k : ℂ) {x : Fin p.n → ℂ} (hx : x ≠ 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧ polynomialRow t k x z ≠ 0 := by
  by_contra h
  have hzall : ∀ z : ℂ, z.im ≠ 0 → polynomialRow t k x z = 0 := by
    intro z hz
    by_contra hh
    exact h ⟨z, hz, hh⟩
  have hP : branchPolynomial x = 0 := polynomial_eq_zero_of_branch_zero _ (fun z hz => by
    exact congrFun (hzall z hz) 0)
  apply hx
  funext r
  have hr := congrArg (fun P : Polynomial ℂ => P.coeff r) hP
  simpa only [coeff_branchPolynomial, Polynomial.coeff_zero, Pi.zero_apply] using hr

theorem exists_singular_row {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k = 0) :
    ∃ v, IsRow p t k 0 v ∧ ∃ z : ℂ, z.im ≠ 0 ∧ v z ≠ 0 := by
  obtain ⟨x, hx, hpair⟩ := exists_nonzero_row_of_det_eq_zero hD
  exact ⟨polynomialRow t k x, isRow_polynomialRow hp t k x hpair, polynomialRow_nonzero t k hx⟩

#print axioms exists_singular_row

end CatalanCore.Uniform.Decay.Machine.RH.Beta
