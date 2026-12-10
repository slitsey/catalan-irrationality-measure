module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerReadLevel

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {h : ℕ}
  {v : AddValuation K (WithTop ℤ)}

local notation "k" => IsLocalRing.ResidueField R

/-- The selected rectangle may use proper subspaces of the actual left
and right kernels. No assertion about the complementary kernel vectors
is needed to credit the selected two-layer contribution. -/
theorem lownerLambda_selected_rectangle_basis
    (A : Matrix (Fin h) (Fin h) R) (Y X : Submodule k (Fin h → k))
    (hY : Y ≤ (A.map (IsLocalRing.residue R)).transpose.mulVecLin.ker)
    (hX : X ≤ (A.map (IsLocalRing.residue R)).mulVecLin.ker)
    (hcorner : ∀ (y x : Fin h → R),
      IsLocalRing.residue R ∘ y ∈ Y → IsLocalRing.residue R ∘ x ∈ X →
      (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (A *ᵥ x)))) :
    ∃ (L Q : Matrix (Fin h) (Fin h) R) (rows cols : Finset (Fin h)),
      rows.card = Module.finrank k Y ∧ cols.card = Module.finrank k X ∧
      (L.map (IsLocalRing.residue R)).det ≠ 0 ∧ (Q.map (IsLocalRing.residue R)).det ≠ 0 ∧
      (∀ i ∈ rows, ∀ j, IsLocalRing.residue R ((L * A * Q) i j) = 0) ∧
      (∀ j ∈ cols, ∀ i, IsLocalRing.residue R ((L * A * Q) i j) = 0) ∧
      (∀ i ∈ rows, ∀ j ∈ cols, (2 : WithTop ℤ) ≤ v (algebraMap R K ((L * A * Q) i j))) := by
  let M := A.map (IsLocalRing.residue R)
  let B := lownerChooseRows Y
  let C := lownerChooseRows X
  let L := lownerLiftRows B.mat
  let Q := lownerLiftRows C.mat.transpose
  have hL : L.map (IsLocalRing.residue R) = B.mat := lownerLiftRows_map _
  have hQ : Q.map (IsLocalRing.residue R) = C.mat.transpose := lownerLiftRows_map _
  have hleft (i) (hi : i ∈ B.chosen) (j) : (B.mat * M) i j = 0 := by
    have he := congrFun (LinearMap.mem_ker.mp (hY (B.mem_space i hi))) j
    simpa [M, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Matrix.row, mul_comm] using he
  have hright (j) (hj : j ∈ C.chosen) (i) : (M * C.mat.transpose) i j = 0 := by
    have he := congrFun (LinearMap.mem_ker.mp (hX (C.mem_space j hj))) i
    simpa [M, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.row] using he
  have htrans : (L * A * Q).map (IsLocalRing.residue R) = B.mat * M * C.mat.transpose := by
    rw [Matrix.map_mul, Matrix.map_mul, hL, hQ]
  have hleft' (i) (hi : i ∈ B.chosen) (j) : IsLocalRing.residue R ((L * A * Q) i j) = 0 := by
    change ((L * A * Q).map (IsLocalRing.residue R)) i j = _
    rw [htrans, Matrix.mul_apply]
    simp [hleft i hi]
  have hright' (j) (hj : j ∈ C.chosen) (i) : IsLocalRing.residue R ((L * A * Q) i j) = 0 := by
    change ((L * A * Q).map (IsLocalRing.residue R)) i j = _
    rw [htrans, Matrix.mul_assoc, Matrix.mul_apply]
    simp [hright j hj]
  have h2 (i) (hi : i ∈ B.chosen) (j) (hj : j ∈ C.chosen) :
      (2 : WithTop ℤ) ≤ v (algebraMap R K ((L * A * Q) i j)) := by
    let y := fun z => L i z
    let x := fun z => Q z j
    have hy : IsLocalRing.residue R ∘ y = B.mat.row i := by
      ext z
      exact congrFun (congrFun hL i) z
    have hx : IsLocalRing.residue R ∘ x = C.mat.row j := by
      ext z
      exact congrFun (congrFun hQ z) j
    have hh := hcorner y x (hy.symm ▸ B.mem_space i hi) (hx.symm ▸ C.mem_space j hj)
    rwa [show y ⬝ᵥ (A *ᵥ x) = (L * A * Q) i j by
      rw [Matrix.mul_assoc]
      rfl] at hh
  exact ⟨L, Q, B.chosen, C.chosen, B.card_chosen, C.card_chosen,
    by rw [hL]; exact B.det_ne, by rw [hQ, Matrix.det_transpose]; exact C.det_ne,
    hleft', hright', h2⟩

/-- The weighted rectangle certificate gives its full two-layer gain
on the retained square. -/
theorem lownerLambda_selected_rectangle_det (hϖ : Irreducible ϖ)
    (hP : v (algebraMap R K ϖ) = 1) (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    (A : Matrix (Fin h) (Fin h) R) (Y X : Submodule k (Fin h → k))
    (hY : Y ≤ (A.map (IsLocalRing.residue R)).transpose.mulVecLin.ker)
    (hX : X ≤ (A.map (IsLocalRing.residue R)).mulVecLin.ker)
    (hcorner : ∀ (y x : Fin h → R),
      IsLocalRing.residue R ∘ y ∈ Y → IsLocalRing.residue R ∘ x ∈ X →
      (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (A *ᵥ x)))) :
    (((Module.finrank k Y + Module.finrank k X : ℕ) : ℤ) : WithTop ℤ) ≤
      v (A.map (algebraMap R K)).det := by
  obtain ⟨L, Q, rows, cols, hR, hC, hL, hQ, hrows, hcols, h₂⟩ :=
    lownerLambda_selected_rectangle_basis A Y X hY hX hcorner
  have hg := lownerLevelBasis_det hϖ hP hvR A L Q rows cols hL hQ hrows hcols h₂
  simpa only [hR, hC, Nat.cast_add] using hg
end
end CatalanCore.Uniform.Content.Generic.UR
