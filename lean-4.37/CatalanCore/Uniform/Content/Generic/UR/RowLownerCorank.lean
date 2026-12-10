module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge
public import CatalanCore.Uniform.Content.Generic.TheoremU

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- An integral matrix gains its exact first-digit corank. -/
theorem lownerCorank_det (hϖ : Irreducible ϖ)
    (hvϖ : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    {h : ℕ} (M : Matrix (Fin h) (Fin h) R) :
    ((h - (M.map (IsLocalRing.residue R)).rank : ℕ) : WithTop ℤ) ≤
      v (M.map (algebraMap R K)).det := by
  let r := (M.map (IsLocalRing.residue R)).rank
  have hr : r ≤ h := (M.map (IsLocalRing.residue R)).rank_le_width
  obtain ⟨z, hz⟩ := CatalanCore.Linalg.dvd_det_of_rank (IsLocalRing.residue R)
    hϖ.prime (residue_ker hϖ) h (h - r) M (by change r + (h - r) ≤ h; omega)
  have hm := (RingHom.map_det (algebraMap R K) M).symm
  change (M.map (algebraMap R K)).det = algebraMap R K M.det at hm
  rw [hm, hz, map_mul, map_pow, AddValuation.map_mul, AddValuation.map_pow, hvϖ]
  have hsum := add_le_add (le_refl ((h - r) • (1 : WithTop ℤ))) (hvR z)
  simpa [r] using hsum

/-- Lift a matrix of integral entries to its valuation ring. -/
noncomputable def lownerIntegralMatrix
    (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)
    {h : ℕ} (M : Matrix (Fin h) (Fin h) K) (hM : ∀ i j, 0 ≤ v (M i j)) :
    Matrix (Fin h) (Fin h) R :=
  Matrix.of fun i j => (hR (M i j) (hM i j)).choose

theorem lownerIntegralMatrix_map
    (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)
    {h : ℕ} (M : Matrix (Fin h) (Fin h) K) (hM : ∀ i j, 0 ≤ v (M i j)) :
    (lownerIntegralMatrix hR M hM).map (algebraMap R K) = M := by
  ext i j
  exact (hR (M i j) (hM i j)).choose_spec

/-- Normalize a compiled frame by the entry scale before taking its first digit. -/
noncomputable def lownerFirstDigit
    (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)
    (F : CauchyFrame K) (κ : ℕ)
    (hA : ∀ i j, 0 ≤ v (F.normA (algebraMap R K ϖ) κ i j)) :
    Matrix (Fin F.n) (Fin F.n) (IsLocalRing.ResidueField R) :=
  (lownerIntegralMatrix hR (F.normA (algebraMap R K ϖ) κ) hA).map (IsLocalRing.residue R)

/-- Remove the normalization cost from a certified determinant contribution. -/
theorem lownerUnscaleBound (hvϖ : v (algebraMap R K ϖ) = 1) (F : CauchyFrame K) (κ gain : ℕ)
    (hb : (gain : WithTop ℤ) ≤ v (F.normA (algebraMap R K ϖ) κ).det) :
    (((gain : ℤ) - ((κ + 1) * F.n : ℕ) : ℤ) : WithTop ℤ) ≤ v F.lowner.det := by
  rw [CauchyFrame.v_det_normA hvϖ κ] at hb
  let d : ℤ := ((κ + 1) * F.n : ℕ)
  have h := add_le_add (le_refl ((-d : ℤ) : WithTop ℤ)) hb
  rw [← add_assoc] at h
  have h0 : ((-d : ℤ) : WithTop ℤ) + ((d : ℤ) : WithTop ℤ) = 0 := by
    rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  rw [show (((κ + 1) * F.n : ℕ) : WithTop ℤ) = ((d : ℤ) : WithTop ℤ) from rfl,
    h0, zero_add] at h
  rw [show (gain : WithTop ℤ) = ((gain : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add] at h
  simpa [sub_eq_add_neg, add_comm, d] using h

/-- The ordinary first-nullity fallback for the normalized compiled frame. -/
theorem lownerFirstDigit_det (hϖ : Irreducible ϖ) (hvϖ : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)
    (F : CauchyFrame K) (κ : ℕ)
    (hA : ∀ i j, 0 ≤ v (F.normA (algebraMap R K ϖ) κ i j)) :
    (((F.n - (lownerFirstDigit hR F κ hA).rank : ℕ) : ℤ) - ((κ + 1) * F.n : ℕ) : ℤ) ≤
      v F.lowner.det := by
  apply lownerUnscaleBound hvϖ F κ
  have hb := lownerCorank_det hϖ hvϖ hvR
    (lownerIntegralMatrix hR (F.normA (algebraMap R K ϖ) κ) hA)
  rwa [lownerIntegralMatrix_map] at hb

end
end CatalanCore.Uniform.Content.Generic.UR
