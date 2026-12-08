module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerFrameBound

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- Retain the chosen rows and columns, with their original prefixes
and shared diagonal entries. -/
def lownerSubframe {K : Type*} (F : CauchyFrame K) {h : ℕ}
    (i j : Fin h ↪ Fin F.n) : CauchyFrame K where
  n := h
  xs := F.xs ∘ i
  ys := F.ys ∘ j
  hxs := F.hxs.comp i.injective
  hys := F.hys.comp j.injective
  f := F.f
  d := F.d

@[simp] theorem lownerSubframe_matrix {K : Type*} [Field K] (F : CauchyFrame K) {h : ℕ}
    (i j : Fin h ↪ Fin F.n) :
    (lownerSubframe F i j).lowner = F.lowner.submatrix i j := by
  rfl

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- Every minor has the frame bounds read on its own row and column
sets. Repeated indices give a zero determinant. -/
theorem lownerFrameMinorBound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) {h : ℕ} (i j : Fin h ↪ Fin F.n) :
    (lownerFrameBound hp hpv hP hR (lownerSubframe F i j) : WithTop ℤ) ≤
      v (F.lowner.submatrix i j).det := by
  rw [← lownerSubframe_matrix F i j]
  exact lownerFrameBound_sound hp hpv hϖ hP hvR hR _

/-- The decoded frame and the all-minor bound with the paper's prime
as uniformizer. -/
theorem lownerCompiledFrameMinors {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (hS : (HolDescription.cauchy S).Covers) (x : K) (n : ℕ) :
    ∃ F : CauchyFrame K, S.compile.cauchyFrameAt K x n = some F ∧
      ∀ {h : ℕ} (i j : Fin h ↪ Fin F.n),
        (lownerFrameBound hp hpv (lownerPrime_val hp hpv) hR (lownerSubframe F i j) : WithTop ℤ) ≤
          v (F.lowner.submatrix i j).det := by
  have hd : S.Defined := hS.1.2
  obtain ⟨g, hg⟩ := hd.geometry
  exact ⟨_, S.frameAt_of_decode hg x n, fun i j => lownerFrameMinorBound hp hpv
    (lownerPrime_irreducible hp hpv hϖ hP hvR) (lownerPrime_val hp hpv) hvR hR _ i j⟩

end
end CatalanCore.Uniform.Content.Generic.UR
