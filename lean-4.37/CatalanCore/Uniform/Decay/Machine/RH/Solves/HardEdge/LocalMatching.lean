module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Family
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Cover.Restrict
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.InverseConvergenceValid
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem CurveData.local_of_matching {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) (δ : ℝ) {U : Set ℂ}
    (hU : IsOpen U) (hUX : U ⊆ X.domain)
    (hmatch : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o z, z ∈ K → z.im ≠ 0 →
        ‖normalizedFrame P C D X.actualFrame j t k o z -
          X.limitingModel (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z‖ ≤ ε) :
    Nonempty (Local P C δ D U) := by
  have hUU : U ⊆ X.U := hUX.trans X.domain_subset
  have hbounded : IsBounded U := X.domain_bounded.subset hUX
  have hnot : U ∉ cobounded ℂ := by
    intro h
    have he : (∅ : Set ℂ) ∈ cobounded ℂ := by
      simpa only [inter_compl_self] using inter_mem h (isBounded_def.mp hbounded)
    exact Filter.empty_notMem (cobounded ℂ) he
  have hinv : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o z, z ∈ K → z.im ≠ 0 →
        ‖(normalizedFrame P C D X.actualFrame j t k o z)⁻¹ -
          (X.limitingModel (gapPhase C j) t o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ z)⁻¹‖ ≤ ε := by
    intro K hK hKU
    have hKX : K ⊆ X.U \ marked C := fun z hz => ⟨hUU (hKU hz).1, (hKU hz).2⟩
    obtain ⟨B, hB, hb⟩ := X.model_uniform_bound K hK hKX
    let valid : ℕ → (ℂ × ℂ × Offset P × ℂ) → Prop := fun j a =>
      ‖a.1‖ = 1 ∧ ‖a.2.1‖ ≤ Real.exp (-δ * j) ∧ a.2.2.2 ∈ K ∧ a.2.2.2.im ≠ 0
    let F : ℕ → (ℂ × ℂ × Offset P × ℂ) → Mat := fun j a =>
      normalizedFrame P C D X.actualFrame j a.1 a.2.1 a.2.2.1 a.2.2.2
    let M : ℕ → (ℂ × ℂ × Offset P × ℂ) → Mat := fun j a =>
      X.limitingModel (gapPhase C j) a.1 a.2.2.1 ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ a.2.2.2
    have hFu : ∀ᶠ j : ℕ in atTop, ∀ a, valid j a → IsUnit (F j a) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj a ha
      exact ((X.actual_frame_unit hP hj a.1 a.2.1 a.2.2.1 (hUU (hKU ha.2.2.1).1) ha.2.2.2).mul
        (lensMatrix_unit P D j a.1 a.2.1 a.2.2.1 a.2.2.2)).mul
        ((Matrix.isUnit_nonsing_inv_iff).mpr (outer_unit C j a.2.2.2))
    have hMu : ∀ j a, valid j a → IsUnit (M j a) := by
      intro j a ha
      exact X.model_unit (offset P a.2.2.1) (by dsimp [sign]; exact zpow_ne_zero _ (by norm_num))
        (by intro he; have hh := gapPhase_norm C j; simp [he] at hh)
        (hUU (hKU ha.2.2.1).1) ha.2.2.2
    have hMi : ∀ j a, valid j a → ‖(M j a)⁻¹‖ ≤ B := by
      intro j a ha
      exact (hb (gapPhase C j) (gapPhase_norm C j) a.2.2.1 _ a.2.2.2 ha.2.2.1 ha.2.2.2).2
    have hlim : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ a, valid j a → ‖F j a - M j a‖ ≤ ε := by
      intro ε hε
      filter_upwards [hmatch K hK hKU ε hε] with j hj a ha
      exact hj a.1 ha.1 a.2.1 ha.2.1 a.2.2.1 a.2.2.2 ha.2.2.1 ha.2.2.2
    have hi := uniform_inverse_limit_valid valid F M hB.le hFu hMu hMi hlim
    intro ε hε
    filter_upwards [hi ε hε] with j hj t ht k hk o z hz him
    exact hj ⟨t, k, o, z⟩ ⟨ht, hk, hz, him⟩
  refine ⟨{
    open_set := hU
    F := X.actualFrame
    M := X.limitingModel
    start := 1
    unit := fun j hj t _ k _ o z hz him => X.actual_frame_unit hP hj t k o (hUU hz) him
    holomorphic := fun j hj t _ k _ o =>
      (X.actual_frame_holomorphic hP hj t k o).mono (fun z hz => ⟨hUU hz.1, hz.2⟩)
    exact := ?_
    converse := ?_
    marked_bound := ?_
    model_unit := ?_
    model_holo := ?_
    model_type := ?_
    model_bounded := ?_
    model_continuous := ?_
    normalization := fun h => False.elim (hnot h)
    model_normalization := fun h => False.elim (hnot h)
    limit := hmatch
    inverse_limit := hinv
  }⟩
  · intro j hj t ht k hk V hV hVU o v hv
    exact (X.frame_module (Beta.tuple P j o) t k (size_ne_zero hP hj)
      (leftConstant_unit C j) V hV (hVU.trans hUU)).1 v hv
  · intro j hj t ht k hk V hV hVU o h hh
    exact (X.frame_module (Beta.tuple P j o) t k (size_ne_zero hP hj)
      (leftConstant_unit C j) V hV (hVU.trans hUU)).2 h hh
  · constructor
    · intro p hp
      have hh := X.negative_re (p.val : ℂ) (hUU hp)
      fin_cases p <;> norm_num at hh
    · exact fun h => False.elim (hnot h)
  · intro κ t hκ ht o parity z hz him
    exact X.model_unit (offset P o) (by dsimp [sign]; exact zpow_ne_zero _ (by norm_num))
      (by intro he; simp [he] at hκ) (hUU hz) him
  · intro κ t hκ ht o parity
    exact (X.model_holomorphic (offset P o) (sign P o parity) κ).mono (fun z hz => ⟨hUU hz.1, hz.2⟩)
  · intro κ t hκ ht o parity r
    exact (X.model_type hκ t o parity r).mono hUX
  · intro K hK hKU
    obtain ⟨B, hB, hb⟩ := X.model_uniform_bound K hK (fun z hz => ⟨hUU (hKU hz).1, (hKU hz).2⟩)
    exact ⟨B, hB, fun κ t hκ ht => hb κ hκ⟩
  · intro K hK hKU κ t hκ ht ε hε
    have hk : κ ≠ 0 := by intro he; simp [he] at hκ
    have hh := X.model_uniform_continuity K hK (fun z hz => ⟨hUU (hKU hz).1, (hKU hz).2⟩) hk hε
    have hf : Tendsto (fun p : ℂ × ℂ => p.1)
        (𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}] (κ, t)) (𝓝 κ) :=
      continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hf.eventually hh

#print axioms CurveData.local_of_matching

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
