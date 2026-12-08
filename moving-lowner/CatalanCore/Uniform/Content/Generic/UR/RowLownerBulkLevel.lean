module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerInfinity
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerFibre

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- The integer class label used by the row and column reads. -/
def lownerLabel {p : ℕ} (hp : 0 < p) (t : ℤ) : Fin p :=
  ⟨(t % (p : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
    have := Int.emod_lt_of_pos t hpos
    omega⟩

theorem lownerLabel_int {p : ℕ} (hp : 0 < p) (t : ℤ) :
    ((lownerLabel hp t).val : ℤ) = t % (p : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))

theorem lownerLabel_residue {p : ℕ} (hp : 0 < p) (k : Type*) [Field k] [CharP k p] (t : ℤ) :
    ((lownerLabel hp t).val : k) = (t : k) := by
  rw [← Int.cast_natCast, lownerLabel_int]
  exact (CharP.intCast_eq_intCast_mod k p).symm

/-- The B10′ level test on the actual normalized matrix of the bulk frame. -/
noncomputable def lownerFrameLevelGain {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) (c : Fin p) : ℕ :=
  let κ := lownerPolarDepth v F
  let hκ := lownerPolarDepth_spec v hP F
  let A := lownerIntegralMatrix hR (F.normA (algebraMap R K ϖ) κ)
    (CauchyFrame.normA_integral hP hp hpv hB hκ)
  let V := fun t (ht : t ∈ F.nodes) =>
    lownerResidue hR ((algebraMap R K ϖ) ^ κ * F.f t) (hκ.1 t ht)
  lownerLevelRead v A (lownerLabel hp.pos ∘ F.xs) (lownerLabel hp.pos ∘ F.ys)
    (fun i => V (F.xs i) (F.xs_mem_nodes i)) (fun j => V (F.ys j) (F.ys_mem_nodes j)) (c : ℕ)

theorem lownerFrameLevelGain_sound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) (c : Fin p) :
    (lownerFrameLevelGain hp hpv hP hR F hB c : WithTop ℤ) ≤
      v (F.normA (algebraMap R K ϖ) (lownerPolarDepth v F)).det := by
  unfold lownerFrameLevelGain
  dsimp only
  have h := lownerLevelRead_sound hϖ hP hvR
    (lownerIntegralMatrix hR _ (CauchyFrame.normA_integral hP hp hpv hB
      (lownerPolarDepth_spec v hP F)))
    (lownerLabel hp.pos ∘ F.xs) (lownerLabel hp.pos ∘ F.ys)
    (fun i => lownerResidue hR _ ((lownerPolarDepth_spec v hP F).1 _ (F.xs_mem_nodes i)))
    (fun j => lownerResidue hR _ ((lownerPolarDepth_spec v hP F).1 _ (F.ys_mem_nodes j))) (c : ℕ)
  rwa [lownerIntegralMatrix_map] at h

/-- The infinity candidate uses the same actual first-digit kernels. -/
noncomputable def lownerFrameInfinityGain {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) : ℕ :=
  let κ := lownerPolarDepth v F
  let A := lownerIntegralMatrix hR (F.normA (algebraMap R K ϖ) κ)
    (CauchyFrame.normA_integral hP hp hpv hB (lownerPolarDepth_spec v hP F))
  lownerInfinityRead v A (lownerLabel hp.pos ∘ F.xs) (lownerLabel hp.pos ∘ F.ys)

theorem lownerFrameInfinityGain_sound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) :
    (lownerFrameInfinityGain hp hpv hP hR F hB : WithTop ℤ) ≤
      v (F.normA (algebraMap R K ϖ) (lownerPolarDepth v F)).det := by
  unfold lownerFrameInfinityGain
  dsimp only
  have h := lownerInfinityRead_sound hϖ hP hvR
    (lownerIntegralMatrix hR _ (CauchyFrame.normA_integral hP hp hpv hB
      (lownerPolarDepth_spec v hP F)))
    (lownerLabel hp.pos ∘ F.xs) (lownerLabel hp.pos ∘ F.ys)
  rwa [lownerIntegralMatrix_map] at h

/-- The best verified B10′ level, with normalization removed once. -/
noncomputable def lownerBulkLevelBound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) : ℤ :=
  ((max (Finset.univ.sup (lownerFrameLevelGain hp hpv hP hR F hB))
    (lownerFrameInfinityGain hp hpv hP hR F hB) : ℕ) : ℤ) -
    ((lownerPolarDepth v F + 1) * F.n : ℕ)

theorem lownerBulkLevelBound_sound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ r : R, 0 ≤ v (algebraMap R K r))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) :
    (lownerBulkLevelBound hp hpv hP hR F hB : WithTop ℤ) ≤ v F.lowner.det := by
  let g := lownerFrameLevelGain hp hpv hP hR F hB
  let A := F.normA (algebraMap R K ϖ) (lownerPolarDepth v F)
  have h0 : 0 ≤ v A.det := v_det_nonneg (v := v) A
    (CauchyFrame.normA_integral hP hp hpv hB (lownerPolarDepth_spec v hP F))
  have hs (s : Finset (Fin p)) : ((s.sup g : ℕ) : WithTop ℤ) ≤ v A.det := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert c s hc ih =>
      rw [Finset.sup_insert]
      change ((max (g c) (s.sup g) : ℕ) : WithTop ℤ) ≤ _
      rcases le_total (g c) (s.sup g) with h | h
      · rw [max_eq_right h]
        exact ih
      · rw [max_eq_left h]
        exact lownerFrameLevelGain_sound hp hpv hϖ hP hvR hR F hB c
  apply lownerUnscaleBound hP F (lownerPolarDepth v F)
  rcases le_total (Finset.univ.sup g) (lownerFrameInfinityGain hp hpv hP hR F hB) with h | h
  · rw [max_eq_right h]
    exact lownerFrameInfinityGain_sound hp hpv hϖ hP hvR hR F hB
  · rw [max_eq_left h]
    exact hs Finset.univ

end
end CatalanCore.Uniform.Content.Generic.UR
