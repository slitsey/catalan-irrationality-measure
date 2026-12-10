module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerDatum

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {ϖ : R}
    {v : AddValuation K (WithTop ℤ)}

/-- The first-nullity contribution for a bulk frame at its actual polar depth. -/
noncomputable def lownerBulkBound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) : ℤ :=
  let κ := lownerPolarDepth v F
  let hA := CauchyFrame.normA_integral (F := F) hP hp hpv hB (lownerPolarDepth_spec v hP F)
  ((F.n - (lownerFirstDigit hR F κ hA).rank : ℕ) : ℤ) - ((κ + 1) * F.n : ℕ)

theorem lownerBulkBound_sound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) :
    (lownerBulkBound hp hpv hP hR F hB : WithTop ℤ) ≤ v F.lowner.det :=
  lownerFirstDigit_det hϖ hP hvR hR F (lownerPolarDepth v F) _

/-- Use the entrywise fallback at every prime and include the first-nullity
bound at a bulk prime. Both bounds use the actual frame. -/
noncomputable def lownerBaseBound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) : ℤ := by
  classical
  let loss := -((F.n * lownerEntryLoss v F : ℕ) : ℤ)
  exact if hB : F.BulkRange p then max loss (lownerBulkBound hp hpv hP hR F hB) else loss

theorem lownerBaseBound_sound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) :
    (lownerBaseBound hp hpv hP hR F : WithTop ℤ) ≤ v F.lowner.det := by
  have hloss := lownerEntryLoss_minor v hp hpv F (id : Fin F.n → Fin F.n) id
  rw [Matrix.submatrix_id_id] at hloss
  classical
  unfold lownerBaseBound
  split_ifs with hB
  · rw [WithTop.coe_max]
    exact max_le hloss (lownerBulkBound_sound hp hpv hϖ hP hvR hR F hB)
  · exact hloss

/-- The base C15 bounds on the decoded Cauchy frame. -/
theorem lownerCompiledBase {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (hS : (HolDescription.cauchy S).Covers) (x : K) (n : ℕ) :
    ∃ F : CauchyFrame K, S.compile.cauchyFrameAt K x n = some F ∧
      (lownerBaseBound hp hpv hP hR F : WithTop ℤ) ≤ v F.lowner.det := by
  have hd : S.Defined := hS.1.2
  obtain ⟨g, hg⟩ := hd.geometry
  exact ⟨_, S.frameAt_of_decode hg x n, lownerBaseBound_sound hp hpv hϖ hP hvR hR _⟩

end
end CatalanCore.Uniform.Content.Generic.UR
