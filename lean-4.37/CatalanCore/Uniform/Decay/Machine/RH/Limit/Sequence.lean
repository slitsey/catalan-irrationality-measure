module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Compactness
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Normalization
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Tail

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- Compactness excludes normalized nonzero rows whose infinity values tend to zero. -/
theorem normalized_sequence_impossible {ι : Type} [Finite ι] {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i))
    {T : ℕ → Transition c m} {S : Transition c m}
    {a : ℕ → Fin m → ℂ} {h : ℕ → ι → ℂ → Fin m → ℂ}
    (hh : ∀ n, (T n).IsRow (a n) (h n))
    {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ n i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T n).Q i j z‖ ≤ D)
    (hT : ∀ i j, ∀ z ∈ c.U i ∩ c.U j,
      Tendsto (fun n => (T n).Q i j z) atTop (𝓝 (S.Q i j z)))
    (h0 : ∀ g, S.IsRow 0 g → ∀ i, ∀ z ∈ c.U i, g i z = 0)
    (ha : Tendsto a atTop (𝓝 0))
    (hbound : ∀ n i, ∀ z ∈ V i, ‖h n i z‖ ≤ 1)
    (hnear : ∀ n, ∃ i z, z ∈ V i ∧ (1 / 2 : ℝ) < ‖h n i z‖) : False := by
  have hb := rows_locallyBounded V hVU hVc T hh zero_le_one hD hbound hQ
  obtain ⟨φ, g, hφ, hgd, hgc⟩ := montel_finite c.U c.isOpen h
    (fun n i => (hh n).holo i) hb
  have hfull : ∀ n i, ∀ z ∈ c.U i, ‖h n i z‖ ≤ (m : ℝ) * 1 * D :=
    fun n => row_bound_on_charts V hVU hVc (T n) (hh n) zero_le_one hD (hbound n) (hQ n)
  have hginfty : Tendsto (g c.top) (cobounded ℂ) (𝓝 0) :=
    tendsto_infty_of_locallyUniform c.top_mem (by positivity)
      (fun n => (hh (φ n)).holo c.top) (fun n => (hh (φ n)).infty)
      (fun n z hz => hfull (φ n) c.top z hz) (hgc c.top) (ha.comp hφ.tendsto_atTop)
  have hgrow : S.IsRow 0 g := ⟨hgd,
    row_rel_of_tendsto (fun n => hh (φ n))
      (fun i j z hz => (hT i j z hz).comp hφ.tendsto_atTop) hgc, hginfty⟩
  have hzero := h0 g hgrow
  have hczero : ∀ i, TendstoLocallyUniformlyOn (fun n => h (φ n) i) 0 atTop (c.U i) :=
    fun i => (hgc i).congr_right (hzero i)
  have hunif : ∀ i, TendstoUniformlyOn (fun n => h (φ n) i) 0 atTop (V i) := by
    intro i
    by_cases hi : i = c.top
    · subst i
      exact uniform_zero_on_closed (c.isOpen _) c.top_mem (hV _) (hVU _) (by positivity)
        (fun n => (hh (φ n)).holo _) (fun n => (hh (φ n)).infty)
        (fun n z hz => hfull (φ n) _ z hz) (ha.comp hφ.tendsto_atTop) (hczero _)
    · exact (tendstoLocallyUniformlyOn_iff_forall_isCompact (c.isOpen i)).mp (hczero i)
        (V i) (hVU i) (Metric.isCompact_of_isClosed_isBounded (hV i) (hVb i hi))
  have he : ∀ᶠ n in atTop, ∀ i, ∀ z ∈ V i, ‖h (φ n) i z‖ < (1 / 2 : ℝ) := by
    rw [Filter.eventually_all]
    intro i
    simpa using (Metric.tendstoUniformlyOn_iff.mp (hunif i)) (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := he.exists
  obtain ⟨i, z, hz, hzn⟩ := hnear (φ n)
  exact (hn i z hz).not_gt hzn

#print axioms normalized_sequence_impossible

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof
