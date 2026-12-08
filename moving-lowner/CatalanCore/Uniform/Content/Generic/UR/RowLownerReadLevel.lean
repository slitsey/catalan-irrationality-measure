module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLevelSpace

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- A full row basis and the rows belonging to the selected level space. -/
structure LownerRows {k : Type*} [Field k] {h : ℕ} (W : Submodule k (Fin h → k)) where
  mat : Matrix (Fin h) (Fin h) k
  chosen : Finset (Fin h)
  det_ne : mat.det ≠ 0
  card_chosen : chosen.card = Module.finrank k W
  mem_space : ∀ i ∈ chosen, mat.row i ∈ W

noncomputable def lownerChooseRows {k : Type*} [Field k] {h : ℕ}
    (W : Submodule k (Fin h → k)) : LownerRows W :=
  Classical.choice (by
    obtain ⟨L, s, hL, hs, hm⟩ := lownerBasisRows W
    exact ⟨⟨L, s, hL, hs, hm⟩⟩)

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {h p : ℕ}
  {v : AddValuation K (WithTop ℤ)}

noncomputable def lownerLiftRows
    (A : Matrix (Fin h) (Fin h) (IsLocalRing.ResidueField R)) :
    Matrix (Fin h) (Fin h) R :=
  Matrix.of fun i j => (IsLocalRing.residue_surjective (A i j)).choose

@[simp] theorem lownerLiftRows_map
    (A : Matrix (Fin h) (Fin h) (IsLocalRing.ResidueField R)) :
    (lownerLiftRows A).map (IsLocalRing.residue R) = A := by
  ext i j
  exact (IsLocalRing.residue_surjective (A i j)).choose_spec

/-- The finite second-divisibility test on a lifted level rectangle. -/
def lownerLevelCorner (v : AddValuation K (WithTop ℤ))
    (A : Matrix (Fin h) (Fin h) R) (rows cols : Finset (Fin h)) : Prop :=
  ∀ i ∈ rows, ∀ j ∈ cols, 2 ≤ v (algebraMap R K (A i j))

instance (v : AddValuation K (WithTop ℤ))
    (A : Matrix (Fin h) (Fin h) R) (rows cols : Finset (Fin h)) :
    Decidable (lownerLevelCorner v A rows cols) := by
  unfold lownerLevelCorner
  infer_instance

theorem lownerLevelRowsCols_zero (A : Matrix (Fin h) (Fin h) R)
    (rowLabel colLabel : Fin h → Fin p) (rowV colV : Fin h → IsLocalRing.ResidueField R)
    (c : IsLocalRing.ResidueField R)
    (B : LownerRows (lownerLevelSpace (A.map (IsLocalRing.residue R)).transpose rowLabel rowV c))
    (C : LownerRows (lownerLevelSpace (A.map (IsLocalRing.residue R)) colLabel colV c)) :
    let T := lownerLiftRows B.mat * A * lownerLiftRows C.mat.transpose
    (∀ i ∈ B.chosen, ∀ j, IsLocalRing.residue R (T i j) = 0) ∧
      (∀ j ∈ C.chosen, ∀ i, IsLocalRing.residue R (T i j) = 0) := by
  let M := A.map (IsLocalRing.residue R)
  let L := lownerLiftRows B.mat
  let Q := lownerLiftRows C.mat.transpose
  have hleft (i) (hi : i ∈ B.chosen) (j) : (B.mat * M) i j = 0 := by
    have hk := lownerLevelSpace_kernel M.transpose rowLabel rowV c (B.mem_space i hi)
    have he := congrFun (LinearMap.mem_ker.mp hk) j
    simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.row, mul_comm] using he
  have hright (j) (hj : j ∈ C.chosen) (i) : (M * C.mat.transpose) i j = 0 := by
    have hk := lownerLevelSpace_kernel M colLabel colV c (C.mem_space j hj)
    have he := congrFun (LinearMap.mem_ker.mp hk) i
    simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.row] using he
  have htrans : (L * A * Q).map (IsLocalRing.residue R) = B.mat * M * C.mat.transpose := by
    rw [Matrix.map_mul, Matrix.map_mul, lownerLiftRows_map, lownerLiftRows_map]
  constructor
  · intro i hi j
    have hh := congrArg (fun (D : Matrix (Fin h) (Fin h) (IsLocalRing.ResidueField R)) => D i j) htrans
    exact hh.trans (by rw [Matrix.mul_apply]; simp [hleft i hi])
  · intro j hj i
    have hh := congrArg (fun (D : Matrix (Fin h) (Fin h) (IsLocalRing.ResidueField R)) => D i j) htrans
    exact hh.trans (by rw [Matrix.mul_assoc, Matrix.mul_apply]; simp [hright j hj])

/-- Credit the row and column level dimensions once the corner check passes.
The first-nullity candidate is combined separately by the row maximum. -/
noncomputable def lownerLevelRead (v : AddValuation K (WithTop ℤ)) (A : Matrix (Fin h) (Fin h) R)
    (rowLabel colLabel : Fin h → Fin p) (rowV colV : Fin h → IsLocalRing.ResidueField R)
    (c : IsLocalRing.ResidueField R) : ℕ :=
  let M := A.map (IsLocalRing.residue R)
  let B := lownerChooseRows (lownerLevelSpace M.transpose rowLabel rowV c)
  let C := lownerChooseRows (lownerLevelSpace M colLabel colV c)
  let L := lownerLiftRows B.mat
  let Q := lownerLiftRows C.mat.transpose
  if lownerLevelCorner v (L * A * Q) B.chosen C.chosen then B.chosen.card + C.chosen.card else 0

theorem lownerLevelRead_sound (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    (A : Matrix (Fin h) (Fin h) R)
    (rowLabel colLabel : Fin h → Fin p) (rowV colV : Fin h → IsLocalRing.ResidueField R)
    (c : IsLocalRing.ResidueField R) :
    (lownerLevelRead v A rowLabel colLabel rowV colV c : WithTop ℤ) ≤
      v (A.map (algebraMap R K)).det := by
  let M := A.map (IsLocalRing.residue R)
  let B := lownerChooseRows (lownerLevelSpace M.transpose rowLabel rowV c)
  let C := lownerChooseRows (lownerLevelSpace M colLabel colV c)
  let L := lownerLiftRows B.mat
  let Q := lownerLiftRows C.mat.transpose
  have hL : L.map (IsLocalRing.residue R) = B.mat := lownerLiftRows_map _
  have hQ : Q.map (IsLocalRing.residue R) = C.mat.transpose := lownerLiftRows_map _
  obtain ⟨hleft', hright'⟩ := lownerLevelRowsCols_zero A rowLabel colLabel rowV colV c B C
  change ((if lownerLevelCorner v (L * A * Q) B.chosen C.chosen then
      B.chosen.card + C.chosen.card else 0 : ℕ) : WithTop ℤ) ≤ v (A.map (algebraMap R K)).det
  split_ifs with hc
  · have h := lownerLevelBasis_det hϖ hP hvR A L Q B.chosen C.chosen
      (by rw [hL]; exact B.det_ne) (by rw [hQ, Matrix.det_transpose]; exact C.det_ne) hleft' hright' hc
    exact_mod_cast h
  · exact v_det_nonneg (v := v) (A.map (algebraMap R K)) (fun i j => hvR (A i j))

end
end CatalanCore.Uniform.Content.Generic.UR
