module

public import CatalanCore.Decay.TheoremA
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The probe shift in the B1 contour conclusion

Only the probe atom field receives the displacement exponent. The resulting
finite atom sum splits into the ordinary deficit and the shifted probe deficit.
Their normalized limits against the actual capacity measures imply `WeakHyp.H4`.
-/

open MeasureTheory Set Filter Topology
open CatalanCore.Decay.WeakGas

open scoped BigOperators Topology

namespace CatalanCore.Uniform.Decay.Class.CurveSign

/-- B1's scalar positive-part deficit on the actual probe capacity measure. -/
noncomputable def probeDeficit {Y : Type*} [MeasurableSpace Y]
    (capacity : Measure Y) (ℓ q : ℝ) (A : Y → ℝ) : ℝ :=
  ∫ x, max (ℓ - q - A x) 0 ∂capacity
section Atoms

variable {κ P J : Type} [Fintype κ] [Fintype P] [Fintype J]
  {X : κ → Type*} [∀ k, MeasurableSpace (X k)]
  {φ : P → ∀ k, X k → ℂ} {c : P → κ → ℝ} {w : P → J → ℝ} {ρ : P → J → Measure ℂ}

/-- Add the B1 displacement exponent on the actual probe sites. -/
noncomputable def shiftProbeField (probe : ∀ k, Set (X k)) (q : ℝ)
    (a : ∀ k, X k → ℝ) (k : κ) (s : X k) : ℝ :=
  a k s + (probe k).indicator (fun _ => q) s

theorem fieldPhi_shift_on (probe : ∀ k, Set (X k)) (q : ℝ) (a : ∀ k, X k → ℝ)
    (k : κ) (s : X k) :
    fieldPhi (shiftProbeField probe q a) c w ρ φ k s =
      fieldPhi a c w ρ φ k s + (probe k).indicator (fun _ => q) s := by
  unfold fieldPhi shiftProbeField
  ring

open scoped Classical in
/-- The exact finite atom sum before any limit in the lattice normalization.
The old term is evaluated on the actual old sites of the same finite carrier. -/
theorem shifted_atom_sum (probe : ∀ k, Set (X k)) (q : ℝ) (a : ∀ k, X k → ℝ)
    (ℓ : κ → ℝ) (k : κ) (Λ : Finset (X k)) :
    ∑ s ∈ Λ, max (ℓ k - fieldPhi (shiftProbeField probe q a) c w ρ φ k s) 0 =
      (∑ s ∈ Λ.filter (fun s => s ∉ probe k), max (ℓ k - fieldPhi a c w ρ φ k s) 0) +
      (∑ s ∈ Λ.filter (fun s => s ∈ probe k), max (ℓ k - q - fieldPhi a c w ρ φ k s) 0) := by
  rw [← Finset.sum_filter_add_sum_filter_not Λ (fun s => s ∈ probe k), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hout := (Finset.mem_filter.mp hs).2
    rw [fieldPhi_shift_on, Set.indicator_of_notMem hout, add_zero]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hin := (Finset.mem_filter.mp hs).2
    rw [fieldPhi_shift_on, Set.indicator_of_mem hin]
    congr 1
    ring

open scoped Classical in
/-- Exactly the B1 use of `WeakHyp.H4`. The two convergence inputs refer to
the ordinary and the probe lattice separately, with their actual capacity
measures, and preserve the shift and normalization in the limiting deficit. -/
theorem weakH4_of_shifted_capacity (probe : ∀ k, Set (X k)) (q : ℝ)
    (a : ∀ k, X k → ℝ) (ℓ : κ → ℝ) (Λ : ℕ → ∀ k, Finset (X k))
    (oldCapacity probeCapacity : ∀ k, Measure (X k))
    (hOld : ∀ k, Tendsto
      (fun n : ℕ => (∑ s ∈ (Λ n k).filter (fun s => s ∉ probe k),
          max (ℓ k - fieldPhi a c w ρ φ k s) 0) / n)
      atTop (𝓝 (∫ s, max (ℓ k - fieldPhi a c w ρ φ k s) 0 ∂oldCapacity k)))
    (hProbe : ∀ k, Tendsto
      (fun n : ℕ => (∑ s ∈ (Λ n k).filter (fun s => s ∈ probe k),
          max (ℓ k - q - fieldPhi a c w ρ φ k s) 0) / n)
      atTop (𝓝 (probeDeficit (probeCapacity k) (ℓ k) q (fieldPhi a c w ρ φ k))))
    (d : κ → ℝ) (hDeficit : ∀ k, d k =
      (∫ s, max (ℓ k - fieldPhi a c w ρ φ k s) 0 ∂oldCapacity k) +
        probeDeficit (probeCapacity k) (ℓ k) q (fieldPhi a c w ρ φ k)) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k,
      ∑ s ∈ Λ n k, max (ℓ k - fieldPhi (shiftProbeField probe q a) c w ρ φ k s) 0 ≤
        n * (d k + δ) := by
  intro δ hδ
  have hlim (k : κ) : Tendsto
      (fun n : ℕ => (∑ s ∈ Λ n k,
        max (ℓ k - fieldPhi (shiftProbeField probe q a) c w ρ φ k s) 0) / n)
      atTop (𝓝 (d k)) := by
    rw [hDeficit k]
    simpa only [shifted_atom_sum, add_div] using (hOld k).add (hProbe k)
  have hev k := (tendsto_order.mp (hlim k)).2 (d k + δ) (lt_add_of_pos_right _ hδ)
  filter_upwards [Filter.eventually_all.mpr hev, eventually_gt_atTop (0 : ℕ)] with n hn hn0 k
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn0
  have hbound := (div_lt_iff₀ hnreal).mp (hn k)
  simpa only [mul_comm] using hbound.le

end Atoms

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.fieldPhi_shift_on
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.shifted_atom_sum
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.weakH4_of_shifted_capacity
