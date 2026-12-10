module

public import CatalanCore.GNV.GSeeds
public import CatalanMeasure.Parametric.Degree

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric

/-- Proportional row pairs `(t - j, j)`, `j < g`, with `L (t - j) = c • L j` make the pencil
`X L + B` of degree at most `n - g`. -/
theorem pairing_natDegree_le {n : ℕ} (L B : Matrix (Fin n) (Fin n) ℚ) (g t : ℕ) (c : ℚ)
    (hgt : 2 * g ≤ t + 1) (htn : t < n)
    (hrel : ∀ (i j k : Fin n), j.val < g → i.val = t - j.val → L i k = c * L j k) :
    (det ((X : ℚ[X]) • L.map C + B.map C)).natDegree ≤ n - g := by
  let R : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => if j.val < g ∧ i.val = t - j.val then c else 0
  set E : Matrix (Fin n) (Fin n) ℚ := 1 - R with hE
  have hdetE : E.det = 1 := by
    have hlt : E.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hij' : i < j := hij
      simp only [hE, Matrix.sub_apply, R, Matrix.of_apply]
      rw [Matrix.one_apply_ne (ne_of_lt hij')]
      have : ¬ (j.val < g ∧ i.val = t - j.val) := by
        have := Fin.lt_def.mp hij'
        omega
      simp [this]
    rw [Matrix.det_of_lowerTriangular _ hlt]
    apply Finset.prod_eq_one
    intro i _
    simp only [hE, Matrix.sub_apply, Matrix.one_apply_eq, R, Matrix.of_apply]
    have : ¬ (i.val < g ∧ i.val = t - i.val) := by omega
    simp [this]
  have hdetEC : (E.map C).det = (1 : ℚ[X]) := by
    have h := RingHom.map_det (C : ℚ →+* ℚ[X]) E
    rw [RingHom.mapMatrix_apply] at h
    rw [← h, hdetE, map_one]
  have hM : E.map C * ((X : ℚ[X]) • L.map C + B.map C) =
      (X : ℚ[X]) • (E * L).map C + (E * B).map C := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.map_mul, Matrix.map_mul]
  have hdet : det ((X : ℚ[X]) • L.map C + B.map C) =
      det ((X : ℚ[X]) • (E * L).map C + (E * B).map C) := by
    rw [← hM, det_mul, hdetEC, one_mul]
  rw [hdet]
  have hgn : g ≤ t := by omega
  have hdrop : (Finset.univ.filter fun i : Fin n => t - g < i.val ∧ i.val ≤ t).card = g := by
    have h := Finset.card_bij (s := Finset.univ.filter fun i : Fin n => t - g < i.val ∧ i.val ≤ t)
      (t := Finset.Ioc (t - g) t) (fun i _ => i.val)
      (by intro a ha; simpa using ha)
      (by intro a _ b _ hab; exact Fin.ext hab)
      (by
        intro x hx
        simp only [Finset.mem_Ioc] at hx
        exact ⟨⟨x, by omega⟩, by simpa using hx, rfl⟩)
    rw [h, Nat.card_Ioc]
    omega
  have hS : (Finset.univ.filter fun i : Fin n => ¬ (t - g < i.val ∧ i.val ≤ t)).card = n - g := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n => t - g < i.val ∧ i.val ≤ t)
    rw [hdrop, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [← hS]
  refine OAI.InternalCatalan.natDegree_det_X_smul_add_le_of_rows _ _ _ (fun i hi k => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  have hj0 : t - i.val < n := by omega
  obtain ⟨j0, hj0v⟩ : ∃ j0 : Fin n, j0.val = t - i.val := ⟨⟨_, hj0⟩, rfl⟩
  rw [hE, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_single j0]
  · have hcond : j0.val < g ∧ i.val = t - j0.val := by omega
    simp only [R, Matrix.of_apply, if_pos hcond]
    rw [hrel i j0 k hcond.1 hcond.2]
    ring
  · intro j _ hj
    simp only [R, Matrix.of_apply]
    have : ¬ (j.val < g ∧ i.val = t - j.val) := by
      intro h
      apply hj
      ext
      omega
    rw [if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem seedMatrix_eq (P : Parameters) (σ : ℤ) :
    seedMatrix P σ =
      (X : ℚ[X]) • (Matrix.of fun (r k : Fin P.n0) =>
          baseL P r.val k + (σ : ℚ) * baseL P (r.val + 1) k).map C +
        (Matrix.of fun (r k : Fin P.n0) =>
          baseB P r.val k + (σ : ℚ) * baseB P (r.val + 1) k).map C := by
  ext r k
  simp only [seedMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    smul_eq_mul]
  rw [add_comm]

theorem baseL_reflect (P : Parameters) {r : ℕ} (hr : r ≤ 2 * P.g0) (k : Fin P.n0) :
    baseL P (2 * P.g0 - r) k = baseL P r k := by
  have hg : P.g 1 = P.g0 := by simp [Parameters.g]
  have h := filteredCatalanCoeffRat_reflect P (N := 1) (r := r) (by rw [hg]; exact hr) k.val
  rw [hg] at h
  exact h

/-- Seed degree for `σ = 0`. -/
theorem gSeed_natDegree_le_zero {P : Parameters} (hP : Admissible P) :
    (gSeed P 0).natDegree ≤ P.n0 - P.g0 := by
  have hn := hP.2.2.2.2
  unfold gSeed
  rw [seedMatrix_eq]
  refine pairing_natDegree_le _ _ P.g0 (2 * P.g0) 1 (by omega) hn ?_
  intro i j k hj hi
  simp only [Matrix.of_apply, Int.cast_zero, zero_mul, add_zero, one_mul]
  rw [hi, baseL_reflect P (r := j.val) (by omega) k]

/-- Seed degree for `σ = ±1`. -/
theorem gSeed_natDegree_le_pm {P : Parameters} (hP : Admissible P) {σ : ℤ}
    (hσ : (σ : ℚ) * σ = 1) :
    (gSeed P σ).natDegree ≤ P.n0 - P.g0 := by
  have hn := hP.2.2.2.2
  unfold gSeed
  rw [seedMatrix_eq]
  refine pairing_natDegree_le _ _ P.g0 (2 * P.g0 - 1) (σ : ℚ) (by omega) (by omega) ?_
  intro i j k hj hi
  simp only [Matrix.of_apply]
  have e1 : i.val = 2 * P.g0 - (j.val + 1) := by omega
  have e2 : i.val + 1 = 2 * P.g0 - j.val := by omega
  rw [e2, e1, baseL_reflect P (r := j.val + 1) (by omega) k,
    baseL_reflect P (r := j.val) (by omega) k]
  linear_combination (-(baseL P (j.val + 1) k)) * hσ

theorem gSeed_natDegree_le {P : Parameters} (hP : Admissible P) {σ : ℤ}
    (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) : (gSeed P σ).natDegree ≤ P.n0 - P.g0 := by
  rcases hσ with rfl | rfl | rfl
  · exact gSeed_natDegree_le_zero hP
  · exact gSeed_natDegree_le_pm hP (by norm_num)
  · exact gSeed_natDegree_le_pm hP (by norm_num)

theorem gSeeds_natDegree_le {P : Parameters} (hP : Admissible P) (i : Fin 3) :
    (gSeeds P i).natDegree ≤ P.n0 - P.g0 := by
  fin_cases i
  · exact gSeed_natDegree_le hP (Or.inl rfl)
  · exact gSeed_natDegree_le hP (Or.inr (Or.inl rfl))
  · exact gSeed_natDegree_le hP (Or.inr (Or.inr rfl))

end CatalanCore.GNV
