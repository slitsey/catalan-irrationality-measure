module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerReduction
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerCorank
public import CatalanCore.Linalg.RankCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p : ℕ}
  (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
  (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
  (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)

local notation "k" => IsLocalRing.ResidueField R

include hpv hϖ hP hvR hR

/-- A rational matrix whose denominators are units has an integral lift
with the entrywise rational first digits. -/
theorem lownerLambda_specialize_matrix {r c : Type*} (A : Matrix r c ℚ)
    (hA : ∀ i j, ¬ p ∣ (A i j).den) :
    ∃ A' : Matrix r c R,
      A'.map (algebraMap R K) = A.map (Rat.castHom K) ∧
        A'.map (IsLocalRing.residue R) = A.map (lownerQDigit k) := by
  let h (i : r) (j : c) := lownerRatIntegral hpv (A i j) (hA i j)
  let A' : Matrix r c R := fun i j => (hR _ (h i j)).choose
  refine ⟨A', ?_, ?_⟩
  · ext i j
    exact (hR _ (h i j)).choose_spec
  · ext i j
    exact lownerRatDigit hR hpv hϖ hP hvR (A i j) (hA i j)

/-- Rational block products specialize whenever all three fixed matrices
have denominators prime to p. -/
theorem lownerLambda_specialize_mul {r c s : Type*} [Fintype c]
    (A : Matrix r c ℚ) (B : Matrix c s ℚ) (C : Matrix r s ℚ)
    (hA : ∀ i j, ¬ p ∣ (A i j).den) (hB : ∀ i j, ¬ p ∣ (B i j).den)
    (hC : ∀ i j, ¬ p ∣ (C i j).den) (he : A * B = C) :
    A.map (lownerQDigit k) * B.map (lownerQDigit k) = C.map (lownerQDigit k) := by
  obtain ⟨A', hAK, hAk⟩ := lownerLambda_specialize_matrix hpv hϖ hP hvR hR A hA
  obtain ⟨B', hBK, hBk⟩ := lownerLambda_specialize_matrix hpv hϖ hP hvR hR B hB
  obtain ⟨C', hCK, hCk⟩ := lownerLambda_specialize_matrix hpv hϖ hP hvR hR C hC
  have hmap : (A' * B').map (algebraMap R K) = C'.map (algebraMap R K) := by
    rw [Matrix.map_mul, hAK, hBK, hCK, ← Matrix.map_mul, he]
  have h : A' * B' = C' := by
    ext i j
    apply IsFractionRing.injective R K
    exact congrFun (congrFun hmap i) j
  rw [← hAk, ← hBk, ← hCk, ← Matrix.map_mul, h]

/-- A rational determinant reduces to the determinant of its rational
digits when the entries and the determinant have unit denominators. -/
theorem lownerLambda_specialize_det {r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix r r ℚ) (hA : ∀ i j, ¬ p ∣ (A i j).den) (hdet : ¬ p ∣ A.det.den) :
    (A.map (lownerQDigit k)).det = lownerQDigit k A.det := by
  obtain ⟨A', hAK, hAk⟩ := lownerLambda_specialize_matrix hpv hϖ hP hvR hR A hA
  have hcast : algebraMap R K A'.det = (A.det : K) := by
    calc
      algebraMap R K A'.det = (A'.map (algebraMap R K)).det := RingHom.map_det _ _
      _ = (A.map (Rat.castHom K)).det := congrArg Matrix.det hAK
      _ = (A.det : K) := (RingHom.map_det (Rat.castHom K) A).symm
  let hi := lownerRatIntegral hpv A.det hdet
  have hr := lownerResidue_algebraMap hR A'.det (hvR A'.det)
  have he := lownerResidue_congr hR (hvR A'.det) hi hcast
  rw [lownerRatDigit hR hpv hϖ hP hvR A.det hdet] at he
  calc
    (A.map (lownerQDigit k)).det = IsLocalRing.residue R A'.det := by
      rw [← hAk]
      exact (RingHom.map_det (IsLocalRing.residue R) A').symm
    _ = lownerQDigit k A.det := hr.symm.trans he

end

end CatalanCore.Uniform.Content.Generic.UR
