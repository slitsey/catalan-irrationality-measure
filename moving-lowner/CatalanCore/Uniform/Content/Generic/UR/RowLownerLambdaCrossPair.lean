module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaMomentLine
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFirstForm

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix CatalanCore.Uniform.Content.Generic

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {v : AddValuation K (WithTop ℤ)}
  {r c : Type*} [Fintype r] [Fintype c]

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ
local notation "re" => IsLocalRing.residue R

/-- A cross-class rectangle on one common moment line pairs to zero at
digit two, for arbitrary integral lifts of the two selected vectors. -/
theorem lownerLambda_cross_pair_val
    (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ a : R, algebraMap R K a = x)
    (A : Matrix r c K) (y : r → R) (x : c → R)
    (L : LownerLambdaMomentLine k) (V : r → k) (W : c → k) (δ : k)
    (hentry : ∀ i j, 0 ≤ v (P⁻¹ * A i j))
    (hread : ∀ i j, lownerResidue hR (P⁻¹ * A i j) (hentry i j) = δ⁻¹ * (W j - V i))
    (hy : L.Holds (∑ i, re (y i)) (∑ i, V i * re (y i)))
    (hx : L.Holds (∑ j, re (x j)) (∑ j, W j * re (x j))) :
    (2 : WithTop ℤ) ≤ v (∑ i, ∑ j, algebraMap R K (y i) * A i j * algebraMap R K (x j)) := by
  let a := fun i j => P⁻¹ * A i j
  let y' := fun i => algebraMap R K (y i)
  let x' := fun j => algebraMap R K (x j)
  let f := fun i j => y' i * a i j * x' j
  let z := ∑ i, ∑ j, f i j
  have hya (i : r) (j : c) : 0 ≤ v (y' i * a i j) := by
    rw [AddValuation.map_mul]
    exact add_nonneg (hvR _) (hentry i j)
  have hf (i : r) (j : c) : 0 ≤ v (f i j) := by
    dsimp only [f]
    rw [AddValuation.map_mul]
    exact add_nonneg (hya i j) (hvR _)
  have hr (i : r) : 0 ≤ v (∑ j, f i j) := AddValuation.map_le_sum v fun j _ => hf i j
  have hz : 0 ≤ v z := AddValuation.map_le_sum v fun i _ => hr i
  have hred : lownerResidue hR z hz = 0 := by
    rw [lownerResidue_fintype_sum hR (fun i => ∑ j, f i j) hr hz]
    simp_rw [lownerResidue_fintype_sum hR (fun j => f _ j) (hf _)]
    have he (i : r) (j : c) : lownerResidue hR (f i j) (hf i j) =
        δ⁻¹ * (W j - V i) * re (y i) * re (x j) := by
      change lownerResidue hR (y' i * a i j * x' j) (hf i j) = _
      rw [lownerResidue_mul hR (hya i j) (hvR (x j)),
        lownerResidue_mul hR (hvR (y i)) (hentry i j), hread i j,
        lownerResidue_algebraMap, lownerResidue_algebraMap]
      ring
    simp_rw [he]
    exact lownerLambda_cross_moment_zero L V W (fun i => re (y i)) (fun j => re (x j)) δ hy hx
  have hval := lownerResidue_zero_val hR hϖ hP hvR hz hred
  have hPn := algebraMap_ne_zero hϖ (K := K)
  have he : (∑ i, ∑ j, y' i * A i j * x' j) = P * z := by
    dsimp only [z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f, a]
    field_simp
  rw [he, AddValuation.map_mul, hP]
  exact (show (1 : WithTop ℤ) + 1 = 2 by norm_num) ▸ add_le_add (le_refl 1) hval

/-- An identically zero residue side pairs to zero at digit two with
every lift from the opposite first kernel. -/
theorem lownerLambda_zero_left_pair_val
    (hϖ : Irreducible ϖ) (hP : v P = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ x : K, 0 ≤ v x → ∃ a : R, algebraMap R K a = x)
    (A : Matrix r c R) (y : r → R) (x : c → R)
    (hy : ∀ i, re (y i) = 0) (hx : ∀ i, re ((A *ᵥ x) i) = 0) :
    (2 : WithTop ℤ) ≤ v (algebraMap R K (y ⬝ᵥ (A *ᵥ x))) := by
  have hz (t : R) (ht : re t = 0) : 1 ≤ v (algebraMap R K t) :=
    lownerResidue_zero_val hR hϖ hP hvR (hvR t)
      ((lownerResidue_algebraMap hR t (hvR t)).trans ht)
  unfold dotProduct
  rw [map_sum]
  apply AddValuation.map_le_sum
  intro i _
  rw [map_mul, AddValuation.map_mul]
  exact (show (1 : WithTop ℤ) + 1 = 2 by norm_num) ▸ add_le_add (hz _ (hy i)) (hz _ (hx i))

end

end CatalanCore.Uniform.Content.Generic.UR
