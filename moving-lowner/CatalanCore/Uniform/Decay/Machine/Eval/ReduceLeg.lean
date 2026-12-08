module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!# ev-reduce: from a pointwise identity along a leg to an integral identity

The reduction of a leg integral is a pointwise identity along the lifted leg, `g = Σ c_j φ_j + E'`, plus the
fundamental theorem of calculus. Two forms: the whole leg `(a, b) = (0, 1)` with the limits of `E` at the
ends (the ends of a leg may be poles), and the truncated leg `[0, 1 - ε]` that the Hadamard finite part
takes as input (`Realisation.integral`, the last leg). Nothing here mentions a curve: the identity is
supplied by the checked certificates of `ReduceCert`, `ReduceElem`, `ReduceEll`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open MeasureTheory Set Filter Topology

/-- The decomposition theorem (whole leg, limits at the ends). `E'` is the remainder `g - Σ c_j φ_j`:
`E` is differentiable on the open leg with exactly that derivative. -/
theorem leg_decomp {a b : ℝ} (hab : a < b) {m : ℕ} (c : Fin m → ℂ) (φ : Fin m → ℝ → ℂ)
    (g E : ℝ → ℂ) {ya yb : ℂ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (g t - ∑ j, c j * φ j t) t)
    (hg : IntervalIntegrable g volume a b) (hφ : ∀ j, IntervalIntegrable (φ j) volume a b)
    (ha : Tendsto E (𝓝[>] a) (𝓝 ya)) (hb : Tendsto E (𝓝[<] b) (𝓝 yb)) :
    ∫ t in a..b, g t = (∑ j, c j * ∫ t in a..b, φ j t) + (yb - ya) := by
  have hs : IntervalIntegrable (fun t => ∑ j, c j * φ j t) volume a b := by
    have := IntervalIntegrable.sum (Finset.univ : Finset (Fin m)) fun j _ => (hφ j).const_mul (c j)
    convert this using 1
    ext t
    simp [Finset.sum_apply]
  have hint : IntervalIntegrable (fun t => g t - ∑ j, c j * φ j t) volume a b := hg.sub hs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hd hint ha hb
  rw [intervalIntegral.integral_sub hg hs, intervalIntegral.integral_finsetSum
    (fun j _ => (hφ j).const_mul (c j))] at h
  simp only [intervalIntegral.integral_const_mul] at h
  rw [sub_eq_iff_eq_add'] at h
  exact h

/-- The truncated form: `E` continuous on the closed truncated leg `[a, b]`. For every `ε` the finite part
of the leg integral is taken from this identity. -/
theorem leg_decomp_closed {a b : ℝ} (hab : a ≤ b) {m : ℕ} (c : Fin m → ℂ) (φ : Fin m → ℝ → ℂ)
    (g E : ℝ → ℂ)
    (hE : ContinuousOn E (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (g t - ∑ j, c j * φ j t) t)
    (hg : IntervalIntegrable g volume a b) (hφ : ∀ j, IntervalIntegrable (φ j) volume a b) :
    ∫ t in a..b, g t = (∑ j, c j * ∫ t in a..b, φ j t) + (E b - E a) := by
  have hs : IntervalIntegrable (fun t => ∑ j, c j * φ j t) volume a b := by
    have := IntervalIntegrable.sum (Finset.univ : Finset (Fin m)) fun j _ => (hφ j).const_mul (c j)
    convert this using 1
    ext t
    simp [Finset.sum_apply]
  have hint : IntervalIntegrable (fun t => g t - ∑ j, c j * φ j t) volume a b := hg.sub hs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hE hd hint
  rw [intervalIntegral.integral_sub hg hs, intervalIntegral.integral_finsetSum
    (fun j _ => (hφ j).const_mul (c j))] at h
  simp only [intervalIntegral.integral_const_mul] at h
  rw [sub_eq_iff_eq_add'] at h
  exact h

/-- The set integral over a closed leg is the interval integral. -/
theorem integral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℂ) :
    ∫ t in Icc a b, g t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-! ## Moments: `∫ z^k dF` reduces to `∫ z^{k+1} F'' dz` (integration by parts) -/

/-- `∫ z^k V v dt = [z^{k+1} V/(k+1)] - (1/(k+1)) ∫ z^{k+1} W dt` on a leg where `z' = v` and `V' = W`.
(`z` the point of the leg, `V = F'`, `W = F'' v`.) -/
theorem moment_by_parts {a b : ℝ} (hab : a < b) (k : ℕ) (z V W : ℝ → ℂ) (v : ℂ) {ya yb : ℂ}
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z v t) (hV : ∀ t ∈ Ioo a b, HasDerivAt V (W t) t)
    (hg : IntervalIntegrable (fun t => z t ^ k * V t * v) volume a b)
    (hφ : IntervalIntegrable (fun t => z t ^ (k + 1) * W t) volume a b)
    (ha : Tendsto (fun t => z t ^ (k + 1) / ((k + 1 : ℕ) : ℂ) * V t) (𝓝[>] a) (𝓝 ya))
    (hb : Tendsto (fun t => z t ^ (k + 1) / ((k + 1 : ℕ) : ℂ) * V t) (𝓝[<] b) (𝓝 yb)) :
    ∫ t in a..b, z t ^ k * V t * v =
      (-(1 : ℂ) / ((k + 1 : ℕ) : ℂ)) * (∫ t in a..b, z t ^ (k + 1) * W t) + (yb - ya) := by
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have := leg_decomp hab (m := 1) (fun _ => (-(1 : ℂ) / ((k + 1 : ℕ) : ℂ)))
    (fun _ t => z t ^ (k + 1) * W t) (fun t => z t ^ k * V t * v)
    (fun t => z t ^ (k + 1) / ((k + 1 : ℕ) : ℂ) * V t) (ya := ya) (yb := yb) ?_ hg
    (fun _ => hφ) ha hb
  · simpa using this
  · intro t ht
    have h1 : HasDerivAt (fun t => z t ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
        (((k + 1 : ℕ) : ℂ) * z t ^ k * v / ((k + 1 : ℕ) : ℂ)) t := by
      have := ((hz t ht).pow (k + 1)).div_const ((k + 1 : ℕ) : ℂ)
      simpa using this
    have h2 := h1.mul (hV t ht)
    convert h2 using 1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    field_simp
    ring

#print axioms leg_decomp
#print axioms leg_decomp_closed
#print axioms moment_by_parts

end CatalanCore.Uniform.Decay.Machine.Eval
