module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Exact

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem diagonal_sum (d : Fin 4 → ℂ) :
    diagonal d = ∑ a : Fin 4, d a • (single a a 1 : Mat) := by
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [Fin.sum_univ_succ, Matrix.single_apply, Matrix.diagonal_apply]

theorem diagonal_tendsto {ι : Type*} {l : Filter ι} {f : ι → Fin 4 → ℂ} {d : Fin 4 → ℂ}
    (hf : ∀ a, Tendsto (fun z => f z a) l (𝓝 (d a))) :
    Tendsto (fun z => diagonal (f z)) l (𝓝 (diagonal d : Mat)) := by
  simp_rw [diagonal_sum]
  exact tendsto_finsetSum _ (fun a _ => (hf a).smul tendsto_const_nhds)

theorem rawFrame_tendsto {ι : Type*} {l : Filter ι} {f : ι → Fin 4 → ℂ} {d : Fin 4 → ℂ}
    {s t : ι → ℂ} (hf : ∀ a, Tendsto (fun z => f z a) l (𝓝 (d a)))
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun z => rawFrame (f z) (s z) (t z)) l (𝓝 (diagonal d)) := by
  have he (i a : Fin 4) (s : ℂ) : (single i a s : Mat) = s • single i a 1 := by
    ext r c
    simp [Matrix.single_apply]
  have h := ((diagonal_tendsto hf).add (hs.smul (tendsto_const_nhds (x := (single 0 2 1 : Mat))))).add
    (ht.smul (tendsto_const_nhds (x := (single 1 2 1 : Mat))))
  simp only [zero_smul, add_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun z => by
    dsimp only [rawFrame]
    rw [he 0 2 (s z), he 1 2 (t z)])

theorem tuple_n_eq (P : Parameters) (j : ℕ) (o : Offset P) :
    (Beta.tuple P j o).n = P.n0 * j + (offset P o).n := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.n, offset]

theorem physicalFrame_normalized {P : Parameters} {C : Curve P} (A : DensityData C)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : z ≠ 0) :
    physicalFrame A j t k o z * diagonal
      (![z ^ (-((Beta.tuple P j o).n : ℤ)), z⁻¹, 1, z ^ (Beta.tuple P j o).n] : Fin 4 → ℂ) =
      rawFrame (fun a => normalizedExponential C j a z * (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a)
        (physicalTail A j t k o 0 z) (physicalTail A j t k o 1 z) := by
  have hp0 : z ^ ((offset P o).n : ℤ) * z ^ (-((Beta.tuple P j o).n : ℤ)) =
      z ^ (-((P.n0 * j : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hz, tuple_n_eq]
    push_cast
    congr 1
    ring
  have hp3 : z ^ (-((offset P o).n : ℤ)) * z ^ (Beta.tuple P j o).n = z ^ (P.n0 * j) := by
    rw [← zpow_natCast z (Beta.tuple P j o).n, ← zpow_natCast z (P.n0 * j), ← zpow_add₀ hz, tuple_n_eq]
    push_cast
    congr 1
    ring
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [physicalFrame, physicalDiagonal, rawFrame, normalizedExponential, nominalPower, sheetPower,
      exponential, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.diagonal_apply,
      hz]
  · simpa [exponential, mul_assoc, _root_.zpow_neg, zpow_natCast, Nat.cast_mul] using
      congrArg (fun w : ℂ => exponential C j 0 z * w) hp0
  · have hpnat : z ^ ((P.n0 : ℤ) * (j : ℤ)) = z ^ (P.n0 * j) := by
      rw [← Nat.cast_mul, zpow_natCast]
    rw [hpnat]
    simpa [exponential, mul_assoc, _root_.zpow_neg, zpow_natCast, Nat.cast_mul] using
      congrArg (fun w : ℂ => exponential C j 3 z * w) hp3

theorem physicalFrame_limit {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (t k : ℂ) (o : Offset P) :
    Tendsto (fun z : ℂ => physicalFrame A j t k o z * diagonal
      (![z ^ (-((Beta.tuple P j o).n : ℤ)), z⁻¹, 1, z ^ (Beta.tuple P j o).n] : Fin 4 → ℂ))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (outerConstant C j)) := by
  have ht := rawFrame_tendsto (fun a => (normalizedExponential_limit C j a).mul_const
    ((![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a))
    (physicalTail_limit A hj t k o 0) (physicalTail_limit A hj t k o 1)
  change Tendsto _ _ (𝓝 (outerConstant C j)) at ht
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  exact (physicalFrame_normalized A j t k o (by intro he; simp [he] at hz)).symm

#print axioms physicalFrame_limit

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
