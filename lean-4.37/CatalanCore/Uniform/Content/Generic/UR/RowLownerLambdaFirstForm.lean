module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaCompiledDigits
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaRationalOps

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p d : ℕ}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ

/-- The first form on one good fibre is the reduction of the actual
rational divided-difference block. -/
theorem lownerLambda_first_form_fibre_at
    (hp : p.Prime) (hpv : PAdicVal v p) (hϖ : Irreducible ϖ)
    (hP : v P = 1) (hcast : (algebraMap R K ϖ : K) = (p : K))
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) (hκ : F.PolarDepth v P d)
    (hA : ∀ i j, 0 ≤ v (F.normA P d i j)) (i j : Fin F.n)
    (hσ : F.xs i % (p : ℤ) = F.ys j % (p : ℤ))
    (V E : ℤ → ℚ)
    (hVr : lownerResidue hR (P ^ d * F.f (F.xs i)) (hκ.1 _ (F.xs_mem_nodes i)) =
      lownerQDigit k (V (F.xs i)))
    (hVc : lownerResidue hR (P ^ d * F.f (F.ys j)) (hκ.1 _ (F.ys_mem_nodes j)) =
      lownerQDigit k (V (F.ys j)))
    (hE : ∀ ht : F.xs i ∈ F.R ∩ F.C,
      lownerResidue hR (P ^ (d + 1) * F.d (F.xs i)) (hκ.2 _ ht) = lownerQDigit k (E (F.xs i)))
    (hVi : ¬ p ∣ (V (F.xs i)).den) (hVj : ¬ p ∣ (V (F.ys j)).den)
    (hsub : ¬ p ∣ (V (F.ys j) - V (F.xs i)).den)
    (hquot : F.xs i ≠ F.ys j → ¬ (p : ℤ) ∣
      (F.ys j / (p : ℤ) - F.xs i / (p : ℤ)))
    (hdiv : ¬ p ∣ ((V (F.ys j) - V (F.xs i)) /
      ((F.ys j / (p : ℤ) - F.xs i / (p : ℤ) : ℤ) : ℚ)).den) :
    lownerFirstDigit hR F d hA i j =
      lownerQDigit k (if F.xs i = F.ys j then E (F.xs i) else
        (V (F.ys j) - V (F.xs i)) / ((F.ys j / (p : ℤ) - F.xs i / (p : ℤ) : ℤ) : ℚ)) := by
  rw [lownerFirstDigit_read hp hpv hϖ hP hcast hvR hR F hB d hκ hA]
  dsimp only
  split_ifs with h
  · have he : F.xs i ∈ F.R ∩ F.C := by
      simp only [CauchyFrame.R, CauchyFrame.C, Finset.mem_inter, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨⟨i, rfl⟩, ⟨j, h.symm⟩⟩
    exact hE he
  · rw [hVc, hVr,
      lownerLambda_specialize_period_div (R := R) hpv hϖ hP hvR hR _ _
        hsub (hquot h) hdiv,
      lownerLambda_specialize_sub (R := R) hpv hϖ hP hvR hR _ _ hVj hVi hsub]

/-- Across distinct fibres the second form uses only the rational
prefix moments. The labels enter as a unit separation. -/
theorem lownerLambda_second_form_across
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ)
    (hP : v P = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hκ : F.PolarDepth v P d) (i j : Fin F.n)
    (hσ : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ))
    (V : ℤ → ℚ)
    (hV : ∀ t (ht : t ∈ F.nodes),
      lownerResidue hR (P ^ d * F.f t) (hκ.1 t ht) = lownerQDigit k (V t)) :
    (((F.ys j - F.xs i) : ℤ) : k) *
      lownerResidue hR (P⁻¹ * F.normA P d i j) (lownerAcross_integral hpv hP F d hκ i j hσ) =
        lownerQDigit k (V (F.ys j)) - lownerQDigit k (V (F.xs i)) := by
  have h := lownerAcross_nextDigit hpv hϖ hP hR F d hκ i j hσ
  dsimp only at h
  rw [hV (F.ys j) (F.ys_mem_nodes j), hV (F.xs i) (F.xs_mem_nodes i)] at h
  exact h

end

end CatalanCore.Uniform.Content.Generic.UR
