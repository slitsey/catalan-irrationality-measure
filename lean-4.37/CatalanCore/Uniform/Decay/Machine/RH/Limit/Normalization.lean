module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Bounds

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- Scalar multiplication preserves the transition equations and infinity value. -/
theorem row_smul {ι : Type} {c : Cover ι} {m : ℕ} {T : Transition c m}
    {a : Fin m → ℂ} {h : ι → ℂ → Fin m → ℂ} (hh : T.IsRow a h) (b : ℂ) :
    T.IsRow (b • a) (fun i z => b • h i z) where
  holo i := (hh.holo i).const_smul b
  rel i j z hz := by rw [Matrix.smul_vecMul, hh.rel i j z hz]
  infty := tendsto_const_nhds.smul hh.infty

/-- The norm values of a row on the smaller cover. -/
def rowNormValues {ι : Type} {m : ℕ} (V : ι → Set ℂ)
    (h : ι → ℂ → Fin m → ℂ) : Set ℝ :=
  {r | ∃ i z, z ∈ V i ∧ r = ‖h i z‖}

/-- Every row has bounded norm on the smaller cover. -/
theorem rowNormValues_bddAbove {ι : Type} [Finite ι] {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i)) {T : Transition c m}
    {a : Fin m → ℂ} {h : ι → ℂ → Fin m → ℂ} (hh : T.IsRow a h) :
    BddAbove (rowNormValues V h) := by
  classical
  letI := Fintype.ofFinite ι
  have hbounds : ∀ i, ∃ R : ℝ, ∀ z ∈ V i, ‖h i z‖ ≤ R := by
    intro i
    by_cases hi : i = c.top
    · subst i
      exact bound_on_closed_of_tendsto (hV _) ((hh.holo _).continuousOn.mono (hVU _)) hh.infty
    · exact (Metric.isCompact_of_isClosed_isBounded (hV i) (hVb i hi)).exists_bound_of_continuousOn
        ((hh.holo i).continuousOn.mono (hVU i))
  choose R hR using hbounds
  refine ⟨∑ i, max (R i) 0, ?_⟩
  rintro r ⟨i, z, hz, rfl⟩
  exact (hR i z hz).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_right (R j) 0) (Finset.mem_univ i)))

/-- A nonzero row is nonzero somewhere on the smaller cover. -/
theorem row_nonzero_on_cover {ι : Type} {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i)) {T : Transition c m}
    {a : Fin m → ℂ} {h : ι → ℂ → Fin m → ℂ} (hh : T.IsRow a h)
    (hne : ∃ i z, z ∈ c.U i ∧ h i z ≠ 0) :
    ∃ i z, z ∈ V i ∧ h i z ≠ 0 := by
  obtain ⟨i, z, hz, hnz⟩ := hne
  obtain ⟨j, hj⟩ := hVc z
  refine ⟨j, z, interior_subset hj, fun hzero => hnz ?_⟩
  rw [← hh.rel j i z ⟨hVU j (interior_subset hj), hz⟩, hzero]
  simp

/-- Normalize a nonzero row to norm at most one, with a value exceeding one half. -/
theorem normalize_row {ι : Type} [Finite ι] {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i)) {T : Transition c m}
    {a : Fin m → ℂ} {h : ι → ℂ → Fin m → ℂ} (hh : T.IsRow a h)
    (hne : ∃ i z, z ∈ c.U i ∧ h i z ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ T.IsRow ((R : ℂ)⁻¹ • a) (fun i z => (R : ℂ)⁻¹ • h i z) ∧
      (∀ i, ∀ z ∈ V i, ‖(R : ℂ)⁻¹ • h i z‖ ≤ 1) ∧
      ∃ i z, z ∈ V i ∧ (1 / 2 : ℝ) < ‖(R : ℂ)⁻¹ • h i z‖ := by
  let S := rowNormValues V h
  have hS : BddAbove S := rowNormValues_bddAbove V hV hVU hVb hh
  obtain ⟨i₀, z₀, hz₀, hnz₀⟩ := row_nonzero_on_cover V hVU hVc hh hne
  have hmem : ‖h i₀ z₀‖ ∈ S := ⟨i₀, z₀, hz₀, rfl⟩
  have hR : 0 < sSup S := lt_csSup_of_lt hS hmem (norm_pos_iff.mpr hnz₀)
  refine ⟨sSup S, hR, row_smul hh _, ?_, ?_⟩
  · intro i z hz
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact inv_mul_le_one₀ hR |>.mpr (le_csSup hS ⟨i, z, hz, rfl⟩)
  · obtain ⟨v, ⟨i, z, hz, rfl⟩, hv⟩ :=
      exists_lt_of_lt_csSup ⟨_, hmem⟩ (half_lt_self hR)
    refine ⟨i, z, hz, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    apply (lt_inv_mul_iff₀ hR).mpr
    linarith

#print axioms normalize_row

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof

