module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Stability
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Moving

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- Bounded normalized matrix solutions near a uniquely solvable limit cannot have
linearly growing inverse norms along any smaller chart. -/
theorem inverse_sequence_impossible {ι : Type} [Finite ι] {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i))
    {T : ℕ → Transition c m} {S : Transition c m}
    {H : ℕ → ι → ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hH : ∀ n r, (T n).IsRow (Pi.single r 1) (fun i z => H n i z r))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbound : ∀ n r i, ∀ z ∈ V i, ‖H n i z r‖ ≤ C)
    (hQ : ∀ n i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T n).Q i j z‖ ≤ D)
    (hT : ∀ i j, ∀ z ∈ c.U i ∩ c.U j,
      Tendsto (fun n => (T n).Q i j z) atTop (𝓝 (S.Q i j z)))
    (h0 : ∀ g, S.IsRow 0 g → ∀ i, ∀ z ∈ c.U i, g i z = 0)
    (i : ι) (z : ℕ → ℂ) (hz : ∀ n, z n ∈ V i)
    (hlarge : ∀ n : ℕ, (n : ℝ) < ‖(H n i (z n))⁻¹‖) : False := by
  let A : ℝ := (m : ℝ) * C * D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfull : ∀ n r j, ∀ w ∈ c.U j, ‖H n j w r‖ ≤ A := by
    intro n r
    exact row_bound_on_charts V hVU hVc (T n) (hH n r) hC hD (hbound n r) (hQ n)
  let F : ℕ → ι × Fin m → ℂ → Fin m → ℂ := fun n p w => H n p.1 w p.2
  have hb : ∀ p : ι × Fin m, LocallyBounded (fun n => F n p) (c.U p.1) := by
    intro p K hK _
    exact ⟨A, fun n w hw => hfull n p.2 p.1 w (hK hw)⟩
  obtain ⟨φ, g, hφ, hgd, hgc⟩ := montel_finite (fun p : ι × Fin m => c.U p.1)
    (fun p => c.isOpen p.1) F (fun n p => (hH n p.2).holo p.1) hb
  let G : ι → ℂ → Matrix (Fin m) (Fin m) ℂ := fun j w r => g (j, r) w
  have hGrow : ∀ r, S.IsRow (Pi.single r 1) (fun j w => G j w r) := by
    intro r
    refine ⟨fun j => hgd (j, r), ?_, ?_⟩
    · exact row_rel_of_tendsto (fun n => hH (φ n) r)
        (fun j k w hw => (hT j k w hw).comp hφ.tendsto_atTop) (fun j => hgc (j, r))
    · exact tendsto_infty_of_locallyUniform c.top_mem hA
        (fun n => (hH (φ n) r).holo c.top) (fun n => (hH (φ n) r).infty)
        (fun n w hw => hfull (φ n) r c.top w hw) (hgc (c.top, r)) tendsto_const_nhds
  rcases subseq_or_cobounded (z ∘ φ) with ⟨w, ψ, hψ, hw⟩ | hinfty
  · have hwV : w ∈ V i := (hV i).mem_of_tendsto hw (Eventually.of_forall fun n => hz (φ (ψ n)))
    have hwU := hVU i hwV
    have hwUlim : Tendsto (fun n => z (φ (ψ n))) atTop (𝓝[c.U i] w) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw, Eventually.of_forall fun n => hVU i (hz (φ (ψ n)))⟩
    have hmat : Tendsto (fun n => H (φ (ψ n)) i (z (φ (ψ n)))) atTop (𝓝 (G i w)) := by
      apply tendsto_pi_nhds.mpr
      intro r
      have hc := locallyUniform_subseq (hgc (i, r)) hψ
      exact hc.tendsto_comp ((hgd (i, r)).continuousOn w hwU) hwU hwUlim
    exact inverse_growth_contradiction hlarge (hφ.comp hψ) hmat (matrix_isUnit h0 hGrow i w hwU)
  · have hitop : i = c.top := by
      by_contra hi
      have hout : ∀ᶠ n in atTop, z (φ n) ∉ V i := hinfty.eventually (hVb i hi)
      obtain ⟨n, hn⟩ := hout.exists
      exact hn (hz (φ n))
    subst i
    have hmat : Tendsto (fun n => H (φ n) c.top (z (φ n))) atTop (𝓝 1) := by
      apply tendsto_pi_nhds.mpr
      intro r
      have hr := tendsto_along_infty c.top_mem hA
        (fun n => (hH (φ n) r).holo c.top) (fun n => (hH (φ n) r).infty)
        (fun n w hw => hfull (φ n) r c.top w hw) hinfty
      apply tendsto_pi_nhds.mpr
      intro s
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hr.apply_nhds s
    exact inverse_growth_contradiction hlarge hφ hmat isUnit_one

#print axioms inverse_sequence_impossible

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof


