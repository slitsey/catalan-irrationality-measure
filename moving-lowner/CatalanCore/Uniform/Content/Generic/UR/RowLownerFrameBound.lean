module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerBase
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerBulkLevel
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerEarly
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerPrime

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- Condition (S) on the active normalized terms of the compiled frame. -/
def lownerL2PaperGuard {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (S : CauchyScheme) (F : CauchyFrame K) (p : ℕ) : Prop :=
  let active := lownerActiveTerms S
  5 ≤ p ∧ lownerPolarDepth v F = 1 ∧
    (∑ t ∈ active, S.netCoeff t.1 t.2) = 0 ∧
    ∀ t ∈ active, t.2 = 1 ∧ ¬ p ∣ t.1.den ∧ ¬ p ∣ (S.netCoeff t.1 t.2).den ∧
      ∀ k ∈ Finset.range F.maxNode, ¬ (p : ℤ) ^ 2 ∣ (t.1.den : ℤ) * (k : ℤ) + t.1.num

instance {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (S : CauchyScheme) (F : CauchyFrame K) (p : ℕ) :
    Decidable (lownerL2PaperGuard v S F p) := by
  unfold lownerL2PaperGuard
  infer_instance

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- The finite entry, first-digit and verified level candidates on one frame. -/
noncomputable def lownerFrameBound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) : ℤ := by
  classical
  let base := lownerBaseBound hp hpv hP hR F
  exact if hB : F.BulkRange p then max base (lownerBulkLevelBound hp hpv hP hR F hB) else base

theorem lownerFrameBound_sound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) :
    (lownerFrameBound hp hpv hP hR F : WithTop ℤ) ≤ v F.lowner.det := by
  classical
  have hbase := lownerBaseBound_sound hp hpv hϖ hP hvR hR F
  unfold lownerFrameBound
  split_ifs with hB
  · rw [WithTop.coe_max]
    exact max_le hbase (lownerBulkLevelBound_sound hp hpv hϖ hP hvR hR F hB)
  · exact hbase

end
end CatalanCore.Uniform.Content.Generic.UR
