module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPattern

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix
open scoped Classical

section

variable {r c : Type*} [Fintype r] [Fintype c]

/-- The first-digit moment of a kernel vector at a candidate level. -/
def lownerLambdaLevelLoad (B : Matrix r c ℚ) (V : c → ℚ) (z : ℚ) :
    B.mulVecLin.ker →ₗ[ℚ] ℚ :=
  (∑ j, (V j - z) • (LinearMap.proj j : (c → ℚ) →ₗ[ℚ] ℚ)).comp (B.mulVecLin.ker).subtype

omit [Fintype r] in
theorem lownerLambdaLevelLoad_apply (B : Matrix r c ℚ) (V : c → ℚ) (z : ℚ)
    (b : B.mulVecLin.ker) :
    lownerLambdaLevelLoad B V z b = ∑ j, (V j - z) * b.val j := by
  simp [lownerLambdaLevelLoad]

/-- Exact dimension of the portion of the first kernel held at this level. -/
noncomputable def lownerLambdaHeld (B : Matrix r c ℚ) (V : c → ℚ) (z : ℚ) : ℕ :=
  Module.finrank ℚ (lownerLambdaLevelLoad B V z).ker

/-- The actual first-digit kernel can lose at most one dimension at a level. -/
theorem lownerLambdaHeld_add_drop (B : Matrix r c ℚ) (V : c → ℚ) (z : ℚ) :
    lownerLambdaHeld B V z + (if lownerLambdaLevelLoad B V z = 0 then 0 else 1) =
      Module.finrank ℚ B.mulVecLin.ker := by
  classical
  let L := lownerLambdaLevelLoad B V z
  have hf := L.finrank_range_add_finrank_ker
  change Module.finrank ℚ L.ker + (if L = 0 then 0 else 1) = _
  by_cases h : L = 0
  · have h0 : Module.finrank ℚ L.range = 0 := by
      rw [h, LinearMap.range_zero, finrank_bot]
    simpa [h0, h] using hf
  · have hnonzero : ∃ b, L b ≠ 0 := by
      by_contra! hall
      exact h (LinearMap.ext hall)
    obtain ⟨b, hb⟩ := hnonzero
    have honto (q : ℚ) : ∃ b', L b' = q := by
      refine ⟨(q / L b) • b, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hb]
    have h1 : Module.finrank ℚ L.range = 1 := by
      rw [LinearMap.range_eq_top.mpr honto, finrank_top, Module.finrank_self]
    simpa [h1, h, Nat.add_comm] using hf

/-- The only levels at which a nonconstant basis load can vanish. -/
noncomputable def lownerLambdaLevelRatios (B : Matrix r c ℚ) (V : c → ℚ) : Finset ℚ :=
  let b := Module.finBasis ℚ B.mulVecLin.ker
  Finset.univ.image fun i =>
    (∑ j, V j * (b i).val j) / ∑ j, (b i).val j

/-- All levels outside the finite ratios give the same held dimension. -/
theorem lownerLambdaHeld_eq_of_not_mem (B : Matrix r c ℚ) (V : c → ℚ) {s t : ℚ}
    (hs : s ∉ lownerLambdaLevelRatios B V) (ht : t ∉ lownerLambdaLevelRatios B V) :
    lownerLambdaHeld B V s = lownerLambdaHeld B V t := by
  classical
  let b := Module.finBasis ℚ B.mulVecLin.ker
  let f (z : ℚ) := lownerLambdaLevelLoad B V z
  let m (i : Fin (Module.finrank ℚ B.mulVecLin.ker)) := ∑ j, (b i).val j
  let v (i : Fin (Module.finrank ℚ B.mulVecLin.ker)) := ∑ j, V j * (b i).val j
  have hval (z : ℚ) (i : Fin (Module.finrank ℚ B.mulVecLin.ker)) :
      f z (b i) = v i - z * m i := by
    unfold f
    rw [lownerLambdaLevelLoad_apply]
    simp only [v, m, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hroot {z : ℚ} (hz : z ∉ lownerLambdaLevelRatios B V)
      (i : Fin (Module.finrank ℚ B.mulVecLin.ker)) (hm : m i ≠ 0) : f z (b i) ≠ 0 := by
    intro he
    have hre := (div_eq_iff hm).mpr (sub_eq_zero.mp ((hval z i).symm.trans he))
    exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hre⟩)
  have hzero (z : ℚ) : f z = 0 ↔ ∀ i, f z (b i) = 0 := by
    constructor
    · intro h i
      rw [h, LinearMap.zero_apply]
    · intro h
      apply b.ext
      exact h
  have he : f s = 0 ↔ f t = 0 := by
    rw [hzero s, hzero t]
    apply forall_congr'
    intro i
    by_cases hm : m i = 0
    · simp [hval, hm]
    · simp [hroot hs i hm, hroot ht i hm]
  have h₁ := lownerLambdaHeld_add_drop B V s
  have h₂ := lownerLambdaHeld_add_drop B V t
  change lownerLambdaHeld B V s + (if f s = 0 then 0 else 1) = _ at h₁
  change lownerLambdaHeld B V t + (if f t = 0 then 0 else 1) = _ at h₂
  rw [← he] at h₂
  omega

end
end CatalanCore.Uniform.Content.Generic.UR
