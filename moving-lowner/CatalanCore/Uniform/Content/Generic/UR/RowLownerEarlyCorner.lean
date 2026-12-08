module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerEarlyBlocks
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerRegularSites

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- The off-class entries in the extracted early corner have the
short rational divided difference from L2.1. -/
theorem lownerEarlyCorner_displacement {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (F : CauchyFrame K) (hB : F.BulkRange p)
    (hκ : F.PolarDepth v (algebraMap R K ϖ) 1)
    (hF : ∀ t : ℕ, F.f (t : ℤ) = (RatData.ofTerms S.terms).f t)
    (hs : ∀ a ∈ lownerActiveTerms S, a.2 = 1 ∧ ¬ p ∣ a.1.den ∧
      ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hb : ∑ a ∈ lownerActiveTerms S, S.netCoeff a.1 a.2 = 0)
    (i j : Fin F.n) (hi : i ∈ lownerEarlyRows v S F p) (hj : j ∈ lownerEarlyCols v S F p)
    (h0i : 0 ≤ F.xs i) (h0j : 0 ≤ F.ys j) (hij : F.xs i ≠ F.ys j) :
    let k := IsLocalRing.ResidueField R
    (((F.ys j - F.xs i : ℤ) : k)) * lownerEarlyDigit hp hpv hP hR S F hB hκ i j =
      lownerRegularEval S p (F.ys j : k) - lownerRegularEval S p (F.xs i : k) := by
  dsimp only
  let k := IsLocalRing.ResidueField R
  have hpre (t : ℤ) (ht : 0 ≤ t) (hn : lownerPolesBelow S p t = ∅) (hf : 0 ≤ v (F.f t)) :
      lownerResidue hR (F.f t) hf =
        lownerRegularEval S p (t : k) - lownerRegularEval S p (0 : k) := by
    have hn' : lownerPolesBelow S p (t.toNat : ℤ) = ∅ := by
      simpa only [Int.toNat_of_nonneg ht] using hn
    obtain ⟨hu, he⟩ := lownerPrePolePrefix_read hpv hϖ hP hvR hR S t.toNat hs hb hn'
    have hval : F.f t = (RatData.ofTerms S.terms).f t.toNat := by
      simpa only [Int.toNat_of_nonneg ht] using hF t.toNat
    have hdigit := lownerResidue_congr hR hf hu hval
    rw [hdigit, he]
    have htcast : (t.toNat : k) = (t : k) := by
      rw [← Int.cast_natCast]
      rw [Int.toNat_of_nonneg ht]
    rw [htcast]
  obtain ⟨hint, hread⟩ := lownerEarlyDigit_early hp hpv hP hR S F hB hκ hϖ i j hi hj
  obtain ⟨hpi, hfi, _, _⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hpj, hfj, _, _⟩ := (Finset.mem_filter.mp hj).2
  let d := F.ys j - F.xs i
  have hmul : 0 ≤ v ((d : K) * F.lowner i j) := by
    rw [AddValuation.map_mul]
    exact add_nonneg (hpv.int_nonneg d) hint
  have hsub : 0 ≤ v (F.f (F.ys j) - F.f (F.xs i)) := AddValuation.map_le_sub (v := v) hfj hfi
  have he := lownerResidue_congr hR hmul hsub (F.displacement i j hij)
  rw [lownerResidue_mul hR (hpv.int_nonneg d) hint hmul, lownerResidue_intCast hR hpv,
    lownerResidue_sub hR hfj hfi hsub, hpre _ h0j hpj hfj, hpre _ h0i hpi hfi] at he
  rw [hread, he]
  ring

end
end CatalanCore.Uniform.Content.Generic.UR
