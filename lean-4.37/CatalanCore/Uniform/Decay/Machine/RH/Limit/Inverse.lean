module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.InverseSequence
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Finite

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- Inverse norms are locally uniformly bounded on each smaller chart. -/
theorem local_inverse_bound {ι : Type} [Finite ι] {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i))
    (S : Transition c m) (B : ℝ)
    (hB : ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖S.Q i j z‖ ≤ B)
    (h0 : ∀ g, S.IsRow 0 g → ∀ i, ∀ z ∈ c.U i, g i z = 0) (i : ι) :
    ∃ η > 0, ∃ C : ℝ, ∀ T : Transition c m,
      (∀ j k, ∀ z ∈ c.U j ∩ c.U k, ‖T.Q j k z - S.Q j k z‖ ≤ η) →
      ∀ H : ι → ℂ → Matrix (Fin m) (Fin m) ℂ,
        (∀ r, T.IsRow (Pi.single r 1) (fun j z => H j z r)) →
        ∀ z ∈ V i, ‖(H i z)⁻¹‖ ≤ C := by
  classical
  obtain ⟨η₀, hη₀, C₀, hC₀, hrow⟩ := local_row_bound V hV hVU hVc hVb S B hB h0
  by_contra hn
  push Not at hn
  let e : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hepos : ∀ n, 0 < e n := fun n => by dsimp [e]; positivity
  have hele : ∀ n, e n ≤ 1 := fun n => by
    dsimp [e]
    exact inv_le_one_of_one_le₀ (by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  have hezero : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hex : ∀ n, ∃ T : Transition c m,
      (∀ j k, ∀ z ∈ c.U j ∩ c.U k, ‖T.Q j k z - S.Q j k z‖ ≤ min η₀ (e n)) ∧
      ∃ H : ι → ℂ → Matrix (Fin m) (Fin m) ℂ,
        (∀ r, T.IsRow (Pi.single r 1) (fun j z => H j z r)) ∧
        ∃ z ∈ V i, (n : ℝ) < ‖(H i z)⁻¹‖ := by
    intro n
    exact hn (min η₀ (e n)) (lt_min hη₀ (hepos n)) (n : ℝ)
  choose T hT H hH z hz hlarge using hex
  have hbound : ∀ n r j, ∀ w ∈ V j, ‖H n j w r‖ ≤ C₀ := by
    intro n r j w hw
    have ht : ∀ j k, ∀ z ∈ c.U j ∩ c.U k, ‖(T n).Q j k z - S.Q j k z‖ ≤ η₀ :=
      fun j k z hz => (hT n j k z hz).trans (min_le_left _ _)
    simpa [Pi.norm_single] using hrow (T n) ht (Pi.single r 1) (fun j z => H n j z r) (hH n r) j w hw
  have hQ : ∀ n j k, ∀ w ∈ c.U j ∩ c.U k, ‖(T n).Q j k w‖ ≤ max 0 (B + 1) := by
    intro n j k w hw
    have hd := (hT n j k w hw).trans (min_le_right _ _)
    have hb := hB j k w hw
    have htri := norm_le_norm_sub_add ((T n).Q j k w) (S.Q j k w)
    linarith [hele n, le_max_right 0 (B + 1)]
  have hconv : ∀ j k, ∀ w ∈ c.U j ∩ c.U k,
      Tendsto (fun n => (T n).Q j k w) atTop (𝓝 (S.Q j k w)) := by
    intro j k w hw
    exact matrix_tendsto_of_norm_sub_le hezero
      (fun n => (hT n j k w hw).trans (min_le_right _ _))
  exact inverse_sequence_impossible V hV hVU hVc hVb hH hC₀.le (le_max_left _ _) hbound hQ
    hconv h0 i z hz hlarge

#print axioms local_inverse_bound

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof

