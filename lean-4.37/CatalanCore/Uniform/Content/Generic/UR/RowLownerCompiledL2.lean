module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerMinors
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerL2

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

theorem lownerCellRows_nonneg {K : Type*} [Field K] (D : RatData K) (x : K) (r m : ℕ) (I : List ℕ)
    (i : Fin (frameOfCell D x r m I).n) : 0 ≤ (frameOfCell D x r m I).xs i := by
  have h : (frameOfCell D x r m I).xs i ∈ (frameOfCell D x r m I).R :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [frameOfCell_R, rowSet] at h
  rcases Finset.mem_union.mp h with h | h
  · unfold coreSet at h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    rw [← hj]
    omega
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    rw [← hj]
    omega

theorem lownerCellCols_nonneg {K : Type*} [Field K] (D : RatData K) (x : K) (r m : ℕ) (I : List ℕ)
    (j : Fin (frameOfCell D x r m I).n) : 0 ≤ (frameOfCell D x r m I).ys j := by
  have h : (frameOfCell D x r m I).ys j ∈ (frameOfCell D x r m I).C :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rw [frameOfCell_C, colSet] at h
  rcases Finset.mem_union.mp h with h | h
  · unfold coreSet at h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    rw [← hi]
    omega
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    rw [← hi]
    omega

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- The maximum of the guarded finite level and L2 candidates. -/
noncomputable def lownerBoundThroughL2 {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (F : CauchyFrame K) : ℤ := by
  classical
  let base := lownerFrameBound hp hpv hP hR F
  letI : Fact p.Prime := ⟨hp⟩
  exact if hc : F.BulkRange p ∧ lownerL2PaperGuard v S F p then
    let hκ : F.PolarDepth v (algebraMap R K ϖ) 1 := hc.2.2.1 ▸ lownerPolarDepth_spec v hP F
    max base ((lownerFrameL2Counts hp hpv hP hR S F hc.1 hκ).bound F.n)
  else base

theorem lownerBoundThroughL2_sound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (F : CauchyFrame K)
    (hF : ∀ t : ℕ, F.f (t : ℤ) = (RatData.ofTerms S.terms).f t)
    (hnR : ∀ i, 0 ≤ F.xs i) (hnC : ∀ j, 0 ≤ F.ys j) :
    (lownerBoundThroughL2 hp hpv hP hR S F : WithTop ℤ) ≤ v F.lowner.det := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hbase := lownerFrameBound_sound hp hpv hϖ hP hvR hR F
  unfold lownerBoundThroughL2
  split_ifs with hc
  · rw [WithTop.coe_max]
    exact max_le hbase (lownerFrameL2Counts_sound hp hpv hP hR S F hc.1 _ hϖ hvR hF hnR hnC
      (fun a ha => ⟨(hc.2.2.2.2 a ha).1, (hc.2.2.2.2 a ha).2.1, (hc.2.2.2.2 a ha).2.2.1⟩)
      hc.2.2.2.1)
  · exact hbase

/-- Decode the frame and apply the guarded L2 read to each choice of
distinct rows and columns, at every minor size. -/
theorem lownerCompiledMinorsThroughL2 {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (hS : (HolDescription.cauchy S).Covers) (x : K) (n : ℕ) :
    ∃ F : CauchyFrame K, S.compile.cauchyFrameAt K x n = some F ∧
      ∀ {h : ℕ} (i j : Fin h ↪ Fin F.n),
        (lownerBoundThroughL2 hp hpv (lownerPrime_val hp hpv) hR S (lownerSubframe F i j) : WithTop ℤ) ≤
          v (F.lowner.submatrix i j).det := by
  have hd : S.Defined := hS.1.2
  obtain ⟨g, hg⟩ := hd.geometry
  let F := frameOfCell (RatData.ofTerms S.terms) x (g.cell n).1 (g.cell n).2 g.I
  refine ⟨F, S.frameAt_of_decode hg x n, fun i j => ?_⟩
  rw [← lownerSubframe_matrix F i j]
  refine lownerBoundThroughL2_sound hp hpv (lownerPrime_irreducible hp hpv hϖ hP hvR)
    (lownerPrime_val hp hpv) hvR hR S _ ?_ ?_ ?_
  · intro t
    exact frameOfCell_f (RatData.ofTerms S.terms) x (g.cell n).1 (g.cell n).2 g.I t
  · exact fun k => lownerCellRows_nonneg (RatData.ofTerms S.terms) x
      (g.cell n).1 (g.cell n).2 g.I (i k)
  · exact fun k => lownerCellCols_nonneg (RatData.ofTerms S.terms) x
      (g.cell n).1 (g.cell n).2 g.I (j k)

end
end CatalanCore.Uniform.Content.Generic.UR
