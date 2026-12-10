module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Choice
public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Start

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.PathAux

open Set Filter Topology
open EscapeAux
open CatalanCore.Uniform.Decay.Class
open scoped NNReal

theorem whole_path (D : ClassDRationalDesign) {G : ℂ → ℝ} (hG : UpperEscapeHypotheses G)
    {J : ℝ} (hJ : J < 0) {K : Set ℂ} (hK : FreeArcHypotheses G J K)
    {δ : ℝ} (hδ : 0 < δ) {V : Set ℝ} (hV : V ∈ 𝓝 J) :
    ∃ (x : ℝ) (L : ℝ≥0) (γ : ℝ → ℂ) (b : ℂ), x ∈ V ∧ x < 0 ∧ FarCrossing D x ∧
      LipschitzWith L γ ∧ γ 0 = (x : ℂ) ∧ (∀ t > (0 : ℝ), 0 < (γ t).im) ∧
      (∀ t ≥ 0, -δ < G (γ t)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * |(γ t).im|) ∧
      0 < b.im ∧ (∀ t ≥ 2, γ t = b + ((t - 2 : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨x, a, r, hxV, hxneg, hxgood, ha, hr, hball, hqnear, hstart⟩ :=
    choose_start D hG.continuous hJ hδ (hK.level _ hK.base) hV
  let q : ℂ := (x : ℂ) + (a : ℂ)*Complex.I
  have hqi : 0 < q.im := by simpa [q] using ha
  have hcl := FreeArcHypotheses.closure_punctured hK
  have hSU : K \ {(J : ℂ)} ⊆ upperLevel G δ := by
    intro z hz
    refine ⟨hK.punctured_upper z hz, ?_⟩
    linarith [hK.level z hz.1]
  have hmeet : ∃ k ∈ closure (K \ {(J : ℂ)}), k ∈ closure (PositiveUpper G) := by
    simpa only [hcl] using hK.touch
  have hclosedG : ∀ k ∈ closure (K \ {(J : ℂ)}), 0 ≤ k.im ∧ 0 ≤ G k := by
    intro k hk
    rw [hcl] at hk
    exact ⟨hK.upper k hk, hK.level k hk⟩
  obtain ⟨p, hp, hqp⟩ := bridge_to_positive hG.continuous hδ hK.punctured_connected hSU
    hK.base_closure (hK.level _ hK.base) (by simp) hr hball ⟨hqnear, hqi⟩ hmeet hclosedG
  obtain ⟨R, hR, A, hA, c, hexp⟩ := hG.expansion
  obtain ⟨H, hH, hhigh⟩ := expansion_high hR hA hexp
  obtain ⟨S, hmono⟩ := hG.vertical
  have hpb := all_join_high hG.continuous hG.harmonic hG.boundary hH hhigh
    (fun y hy => (hmono y hy).monotoneOn) hp
  have hPU : positiveUpper G ⊆ upperLevel G δ := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2]⟩
  have hqb := hqp.trans (hpb.mono hPU)
  have heq : positiveUpper (fun z => G z + δ) = upperLevel G δ := by
    ext z
    change (0 < z.im ∧ 0 < G z + δ) ↔ (0 < z.im ∧ -δ < G z)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hqb' : LipJoined (positiveUpper (fun z => G z + δ)) q ⟨0, H⟩ := by rwa [heq]
  have hhigh' : {z : ℂ | H ≤ z.im} ⊆ positiveUpper (fun z => G z + δ) := by
    rw [heq]
    exact hhigh.trans hPU
  obtain ⟨L, η, hη, h0, hηpos, hηtail⟩ := append_vertical hhigh' hqb'
  have hηpos' : ∀ t ≥ 0, η t ∈ upperLevel G δ := by simpa only [heq] using hηpos
  obtain ⟨L', γ, hγ, hγ0, hγpos, hγlevel, hcone, hγtail⟩ :=
    prepend_vertical ha hstart hη h0 hηpos' (b := ⟨0, H⟩) hH hηtail
  exact ⟨x, L', γ, ⟨0, H⟩, hxV, hxneg, hxgood, hγ, hγ0, hγpos, hγlevel, hcone, hH, hγtail⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.PathAux
