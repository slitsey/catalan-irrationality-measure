module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Collar
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.FoldPhase

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Metric Bornology

theorem star_mem_closure_iff {U : Set ℂ} (hs : ∀ z : ℂ, z ∈ U ↔ star z ∈ U) (z : ℂ) :
    star z ∈ closure U ↔ z ∈ closure U := by
  have hmap : closure U ⊆ (star : ℂ → ℂ) ⁻¹' closure U :=
    closure_minimal (fun w hw => subset_closure ((hs w).mp hw))
      (isClosed_closure.preimage Complex.continuous_conj)
  exact ⟨fun h => by simpa using hmap h, fun h => hmap h⟩

/-- Cover the positive exterior and a prescribed compact band by a bounded
symmetric right region, keeping its frontier below a positive threshold. -/
theorem exists_right_phase_region {F : ℂ → ℝ} (hF : Continuous F)
    (hFs : ∀ z : ℂ, F (star z) = F z) {c : ℝ} (hc : 0 < c)
    (hfar : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → F z < c / 2)
    {B S J : Set ℂ} (hB : IsClosed B) (hBs : ∀ z : ℂ, z ∈ B ↔ star z ∈ B)
    (hBfr : ∀ z ∈ frontier B, F z ≤ 0)
    (hS : IsClosed S) (hSs : ∀ z : ℂ, z ∈ S ↔ star z ∈ S)
    (hSF : ∀ z ∈ S, F z ≤ 0)
    (hJ : IsCompact J) (hJs : ∀ z : ℂ, z ∈ J ↔ star z ∈ J)
    (hJB : Disjoint J B) (hJS : Disjoint J S) :
    ∃ R : Set ℂ, IsOpen R ∧ IsBounded R ∧ (∀ z : ℂ, z ∈ R ↔ star z ∈ R) ∧
      Disjoint (closure R) B ∧ Disjoint (closure R) S ∧ J ⊆ R ∧
      (∀ z ∈ frontier R, F z < c) ∧ ∀ z : ℂ, z ∉ B → c ≤ F z → z ∈ R := by
  let R0 : Set ℂ := {z | c / 2 < F z} ∩ Bᶜ
  have hR0o : IsOpen R0 := (isOpen_lt continuous_const hF).inter hB.isOpen_compl
  have hR0s (z : ℂ) : z ∈ R0 ↔ star z ∈ R0 := by
    change (c / 2 < F z ∧ z ∉ B) ↔ (c / 2 < F (star z) ∧ star z ∉ B)
    rw [hFs z, ← hBs z]
  have hclF : closure R0 ⊆ {z | c / 2 ≤ F z} :=
    closure_minimal (fun z hz => (show c / 2 < F z from hz.1).le)
      (isClosed_le continuous_const hF)
  have hclni : closure R0 ⊆ (interior B)ᶜ :=
    closure_minimal (fun z hz hi => hz.2 (interior_subset hi)) isOpen_interior.isClosed_compl
  have hclB : Disjoint (closure R0) B := by
    apply disjoint_left.mpr
    intro z hz hzB
    have hzfr : z ∈ frontier B := ⟨subset_closure hzB, hclni hz⟩
    have hnon := hBfr z hzfr
    have hpos : c / 2 ≤ F z := hclF hz
    linarith
  have hclS : Disjoint (closure R0) S := by
    apply disjoint_left.mpr
    intro z hz hzS
    have hnon := hSF z hzS
    have hpos : c / 2 ≤ F z := hclF hz
    linarith
  obtain ⟨r, hr⟩ := hfar
  have hR0b : IsBounded R0 := by
    refine (show IsBounded (closedBall (0 : ℂ) (max r 0)) from isBounded_closedBall).subset ?_
    intro z hz
    have hn : ‖z‖ ≤ r := le_of_not_gt (fun hn => not_lt_of_ge (hr z hn).le hz.1)
    simpa only [mem_closedBall, dist_zero_right] using hn.trans (le_max_left r 0)
  let A : Set ℂ := J ∩ {z | F z ≤ c / 2}
  have hA : IsCompact A := hJ.inter_right (isClosed_le hF continuous_const)
  let O : Set ℂ := {z | F z < c} ∩ Bᶜ ∩ Sᶜ
  have hOo : IsOpen O := ((isOpen_lt hF continuous_const).inter hB.isOpen_compl).inter hS.isOpen_compl
  have hAO : A ⊆ O := by
    intro z hz
    have hzsmall : F z ≤ c / 2 := hz.2
    exact ⟨⟨lt_of_le_of_lt hzsmall (by linarith), disjoint_left.mp hJB hz.1⟩,
      disjoint_left.mp hJS hz.1⟩
  obtain ⟨W, hWo, hAW, hWO⟩ := hA.exists_isOpen_closure_subset (hOo.mem_nhdsSet.mpr hAO)
  obtain ⟨Q, hQo, hAQ, hQc⟩ := exists_isOpen_superset_and_isCompact_closure hA
  let V : Set ℂ := W ∩ Q ∩ (star : ℂ → ℂ) ⁻¹' W ∩ (star : ℂ → ℂ) ⁻¹' Q
  have hVo : IsOpen V := ((hWo.inter hQo).inter (hWo.preimage Complex.continuous_conj)).inter
    (hQo.preimage Complex.continuous_conj)
  have hVs (z : ℂ) : z ∈ V ↔ star z ∈ V := by
    change ((z ∈ W ∧ z ∈ Q) ∧ star z ∈ W) ∧ star z ∈ Q ↔
      ((star z ∈ W ∧ star z ∈ Q) ∧ star (star z) ∈ W) ∧ star (star z) ∈ Q
    simp only [star_star]
    tauto
  have hAs (z : ℂ) : z ∈ A ↔ star z ∈ A := by
    change (z ∈ J ∧ F z ≤ c / 2) ↔ (star z ∈ J ∧ F (star z) ≤ c / 2)
    rw [hFs z, ← hJs z]
  have hAV : A ⊆ V := by
    intro z hz
    exact ⟨⟨⟨hAW hz, hAQ hz⟩, hAW ((hAs z).mp hz)⟩, hAQ ((hAs z).mp hz)⟩
  have hVW : V ⊆ W := fun z hz => hz.1.1.1
  have hVQ : V ⊆ Q := fun z hz => hz.1.1.2
  have hclVO : closure V ⊆ O := (closure_mono hVW).trans hWO
  have hVb : IsBounded V := hQc.isBounded.subset (hVQ.trans subset_closure)
  let R : Set ℂ := R0 ∪ V
  have hRo : IsOpen R := hR0o.union hVo
  have hclR : closure R = closure R0 ∪ closure V := closure_union
  refine ⟨R, hRo, hR0b.union hVb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact or_congr (hR0s z) (hVs z)
  · rw [hclR, disjoint_union_left]
    exact ⟨hclB, disjoint_left.mpr (fun z hz => (hclVO hz).1.2)⟩
  · rw [hclR, disjoint_union_left]
    exact ⟨hclS, disjoint_left.mpr (fun z hz => (hclVO hz).2)⟩
  · intro z hz
    by_cases hsmall : F z ≤ c / 2
    · exact Or.inr (hAV ⟨hz, hsmall⟩)
    · exact Or.inl ⟨lt_of_not_ge hsmall, disjoint_left.mp hJB hz⟩
  · intro z hz
    have hzcl : z ∈ closure R0 ∪ closure V := hclR ▸ hz.1
    rcases hzcl with hz0 | hzV
    · by_contra hn
      have hzB : z ∉ B := disjoint_left.mp hclB hz0
      have hzR : z ∈ R := Or.inl ⟨by show c / 2 < F z; linarith [le_of_not_gt hn], hzB⟩
      exact hz.2 (by rw [hRo.interior_eq]; exact hzR)
    · exact (hclVO hzV).1.1
  · intro z hzB hzF
    exact Or.inl ⟨by show c / 2 < F z; linarith, hzB⟩

end CatalanCore.Uniform.Decay.Machine.RH

