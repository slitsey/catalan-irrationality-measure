module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLevel
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic

section FieldBasis

variable {k : Type*} [Field k]

/-- Complete the selected level space to a basis of coefficient vectors. -/
theorem lownerBasisRows {h : ℕ} (W : Submodule k (Fin h → k)) :
    ∃ (L : Matrix (Fin h) (Fin h) k) (s : Finset (Fin h)),
      L.det ≠ 0 ∧ s.card = Module.finrank k W ∧ ∀ i ∈ s, L.row i ∈ W := by
  classical
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let bW := Module.finBasis k W
  let bU := Module.finBasis k U
  let b := (bW.prod bU).map (W.prodEquivOfIsCompl U hU)
  have hcard : Fintype.card (Fin (Module.finrank k W) ⊕ Fin (Module.finrank k U)) = h :=
    (Module.finrank_eq_card_basis b).symm.trans (by simp [Module.finrank_fintype_fun_eq_card])
  let e := Fintype.equivFinOfCardEq hcard
  let j : Fin (Module.finrank k W) ↪ Fin h :=
    ⟨fun i => e (Sum.inl i), fun _ _ hi => Sum.inl.inj (e.injective hi)⟩
  let B := b.reindex e
  let L : Matrix (Fin h) (Fin h) k := Matrix.of fun i t => B i t
  refine ⟨L, Finset.univ.map j, ?_, by simp, ?_⟩
  · have hLI : LinearIndependent k L.row := B.linearIndependent
    have hunit := Matrix.linearIndependent_row_iff_isUnit.mp hLI
    exact ((Matrix.isUnit_iff_isUnit_det L).mp hunit).ne_zero
  · intro i hi
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hi
    change B (e (Sum.inl s)) ∈ W
    simpa [B, b, Submodule.coe_prodEquivOfIsCompl'] using (bW s).2

end FieldBasis

section ValuationBasis

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

theorem lownerChange_detVal (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    {h : ℕ} (L : Matrix (Fin h) (Fin h) R) (hL : (L.map (IsLocalRing.residue R)).det ≠ 0) :
    v (L.map (algebraMap R K)).det = 0 := by
  have hem := RingHom.map_det (IsLocalRing.residue R) L
  change IsLocalRing.residue R L.det = (L.map (IsLocalRing.residue R)).det at hem
  have hz : IsLocalRing.residue R L.det ≠ 0 := by rwa [hem]
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit L.det).mp hz
  have hf := (RingHom.map_det (algebraMap R K) L).symm
  change (L.map (algebraMap R K)).det = algebraMap R K L.det at hf
  rw [hf, v_unit v hvR hu]

/-- Kernel vectors require one factor, and their intersection requires
the second-divisibility check. -/
theorem lownerLevelBasis_weight (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r)) {h : ℕ}
    (A L Q : Matrix (Fin h) (Fin h) R) (rows cols : Finset (Fin h))
    (hrows : ∀ i ∈ rows, ∀ j, IsLocalRing.residue R ((L * A * Q) i j) = 0)
    (hcols : ∀ j ∈ cols, ∀ i, IsLocalRing.residue R ((L * A * Q) i j) = 0)
    (hcorner : ∀ i ∈ rows, ∀ j ∈ cols, 2 ≤ v (algebraMap R K ((L * A * Q) i j))) :
    ∀ i j, ((lownerLevelWeight rows i + lownerLevelWeight cols j : ℤ) : WithTop ℤ) ≤
      v ((L.map (algebraMap R K) * A.map (algebraMap R K) * Q.map (algebraMap R K)) i j) := by
  have hone (z : R) (hz : IsLocalRing.residue R z = 0) : 1 ≤ v (algebraMap R K z) := by
    obtain ⟨y, rfl⟩ := (residue_ker hϖ z).mp hz
    rw [map_mul, AddValuation.map_mul, hP]
    exact le_add_of_nonneg_right (hvR y)
  intro i j
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  change ((lownerLevelWeight rows i + lownerLevelWeight cols j : ℤ) : WithTop ℤ) ≤
    v (algebraMap R K ((L * A * Q) i j))
  by_cases hi : i ∈ rows <;> by_cases hj : j ∈ cols
  · simpa [lownerLevelWeight, hi, hj] using hcorner i hi j hj
  · simpa [lownerLevelWeight, hi, hj] using hone _ (hrows i hi j)
  · simpa [lownerLevelWeight, hi, hj] using hone _ (hcols j hj i)
  · simpa [lownerLevelWeight, hi, hj] using hvR ((L * A * Q) i j)

/-- A selected row/column basis with reduced kernel rows and columns
requires only the second-divisibility check on their intersection. -/
theorem lownerLevelBasis_det (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r)) {h : ℕ}
    (A L Q : Matrix (Fin h) (Fin h) R) (rows cols : Finset (Fin h))
    (hL : (L.map (IsLocalRing.residue R)).det ≠ 0)
    (hQ : (Q.map (IsLocalRing.residue R)).det ≠ 0)
    (hrows : ∀ i ∈ rows, ∀ j, IsLocalRing.residue R ((L * A * Q) i j) = 0)
    (hcols : ∀ j ∈ cols, ∀ i, IsLocalRing.residue R ((L * A * Q) i j) = 0)
    (hcorner : ∀ i ∈ rows, ∀ j ∈ cols, 2 ≤ v (algebraMap R K ((L * A * Q) i j))) :
    (((rows.card : ℤ) + (cols.card : ℤ) : ℤ) : WithTop ℤ) ≤ v (A.map (algebraMap R K)).det :=
  lownerLevelRectangle_det v hP (A.map (algebraMap R K))
    (L.map (algebraMap R K)) (Q.map (algebraMap R K))
    (lownerChange_detVal hvR L hL) (lownerChange_detVal hvR Q hQ) rows cols
    (lownerLevelBasis_weight hϖ hP hvR A L Q rows cols hrows hcols hcorner)

/-- The corank of the integral remainder after the certified level
extraction contributes an additional determinant gain. -/
theorem lownerLevelBasis_gain (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z) {h : ℕ}
    (A L Q : Matrix (Fin h) (Fin h) R) (rows cols : Finset (Fin h))
    (hL : (L.map (IsLocalRing.residue R)).det ≠ 0)
    (hQ : (Q.map (IsLocalRing.residue R)).det ≠ 0)
    (hrows : ∀ i ∈ rows, ∀ j, IsLocalRing.residue R ((L * A * Q) i j) = 0)
    (hcols : ∀ j ∈ cols, ∀ i, IsLocalRing.residue R ((L * A * Q) i j) = 0)
    (hcorner : ∀ i ∈ rows, ∀ j ∈ cols, 2 ≤ v (algebraMap R K ((L * A * Q) i j))) :
    let B := L.map (algebraMap R K) * A.map (algebraMap R K) * Q.map (algebraMap R K)
    let C := lownerLevelExtract (algebraMap R K ϖ) B rows cols
    let hC := lownerLevelExtract_integral v hP B rows cols
      (lownerLevelBasis_weight hϖ hP hvR A L Q rows cols hrows hcols hcorner)
    let E := lownerIntegralMatrix hR C hC
    ((rows.card + cols.card + (h - (E.map (IsLocalRing.residue R)).rank) : ℕ) : WithTop ℤ) ≤
      v (A.map (algebraMap R K)).det := by
  dsimp only
  apply lownerLevelRectangle_gain v hP (A.map (algebraMap R K))
    (L.map (algebraMap R K)) (Q.map (algebraMap R K))
    (lownerChange_detVal hvR L hL) (lownerChange_detVal hvR Q hQ) rows cols
  have hC := lownerLevelExtract_integral v hP _ rows cols
    (lownerLevelBasis_weight hϖ hP hvR A L Q rows cols hrows hcols hcorner)
  have he := lownerCorank_det hϖ hP hvR (lownerIntegralMatrix hR _ hC)
  rwa [lownerIntegralMatrix_map] at he

end ValuationBasis
end CatalanCore.Uniform.Content.Generic.UR
