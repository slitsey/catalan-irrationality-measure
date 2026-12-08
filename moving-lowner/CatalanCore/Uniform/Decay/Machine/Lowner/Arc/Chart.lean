module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Glue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- A real-parameter inverse chart on the positive imaginary level locus. -/
structure LevelChart (W : ℂ → ℂ) (z : Locus W) where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  center_mem : (W z.val).im ∈ Ioo lower upper
  map : ℝ → Locus W
  continuous : ContinuousOn map (Ioo lower upper)
  level : ∀ t ∈ Ioo lower upper, W (map t).val = (t : ℂ) * Complex.I
  neighborhood : Set ℂ
  open_neighborhood : IsOpen neighborhood
  mem_neighborhood : z.val ∈ neighborhood
  inverse : ∀ q : Locus W, q.val ∈ neighborhood →
    (W q.val).im ∈ Ioo lower upper → map (W q.val).im = q

/-- The inverse function theorem supplies level charts at every regular point. -/
theorem exists_levelChart {W : ℂ → ℂ} (z : Locus W)
    (hW : AnalyticAt ℂ W z.val) (hreg : deriv W z.val ≠ 0) :
    Nonempty (LevelChart W z) := by
  classical
  let hf := hW.hasStrictDerivAt.hasStrictFDerivAt_equiv hreg
  let e := hf.toOpenPartialHomeomorph W
  have hz : z.val ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have he : (e : ℂ → ℂ) = W := rfl
  let t₀ := (W z.val).im
  have hWz : (t₀ : ℂ) * Complex.I = W z.val := by
    apply Complex.ext <;> simp [t₀, z.property.2.1]
  have hc : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) := by fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝 t₀, (t : ℂ) * Complex.I ∈ e.target :=
    hc.continuousAt.eventually (by simpa [hWz, he] using e.open_target.mem_nhds (e.map_source hz))
  have hci : ContinuousAt (fun t : ℝ => e.symm ((t : ℂ) * Complex.I)) t₀ :=
    (e.continuousAt_symm (by simpa [hWz, he] using e.map_source hz)).comp hc.continuousAt
  have hi : 0 < (e.symm ((t₀ : ℂ) * Complex.I)).im := by
    simpa [hWz, ← he, e.left_inv hz] using z.property.1
  have hpos : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < (e.symm ((t : ℂ) * Complex.I)).im :=
    (Complex.continuous_im.continuousAt.comp hci).eventually (isOpen_Ioi.mem_nhds hi)
  have htpos : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < t :=
    isOpen_Ioi.mem_nhds z.property.2.2
  obtain ⟨a, b, hab, hsub⟩ := (ht.and (hpos.and htpos)).exists_Ioo_subset
  let a' := max a (t₀ / 2)
  have ht₀pos : 0 < t₀ := z.property.2.2
  have ha' : 0 < a' := lt_of_lt_of_le (by dsimp [t₀]; positivity) (le_max_right _ _)
  have ha't : a' < t₀ := max_lt hab.1 (by linarith)
  have hsub' : Ioo a' b ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) le_rfl
  have good : ∀ t ∈ Ioo a' b, e.symm ((t : ℂ) * Complex.I) ∈ PositiveLocus W := by
    intro t ht
    obtain ⟨htarget, him, ht0⟩ := hsub (hsub' ht)
    have hw : W (e.symm ((t : ℂ) * Complex.I)) = (t : ℂ) * Complex.I := by
      simpa [he] using e.right_inv htarget
    exact ⟨him, by rw [hw]; simp, by rw [hw]; simpa using ht0⟩
  let g : ℝ → Locus W := fun t => if ht : t ∈ Ioo a' b then
    ⟨e.symm ((t : ℂ) * Complex.I), good t ht⟩ else z
  have hg : ∀ t ∈ Ioo a' b, (g t).val = e.symm ((t : ℂ) * Complex.I) := by
    intro t ht
    simp only [g, dif_pos ht]
  refine ⟨⟨a', b, ha', ⟨ha't, hab.2⟩, g, ?_, ?_, e.source,
    e.open_source, hz, ?_⟩⟩
  · intro t ht
    apply ContinuousAt.continuousWithinAt
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have hh : (fun u => (g u).val) =ᶠ[𝓝 t] (fun u => e.symm ((u : ℂ) * Complex.I)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu => hg u hu
    apply (continuousAt_congr hh).mpr
    exact (e.continuousAt_symm ((hsub (hsub' ht)).1)).comp (f := fun u : ℝ => (u : ℂ) * Complex.I) (hc.continuousAt (x := t))
  · intro t ht
    rw [hg t ht]
    simpa [he] using e.right_inv (hsub (hsub' ht)).1
  · intro q hq hqt
    apply Subtype.ext
    rw [hg _ hqt]
    have hqW : (((W q.val).im : ℝ) : ℂ) * Complex.I = W q.val := by
      apply Complex.ext <;> simp [q.property.2.1]
    rw [hqW]
    simpa only [he] using e.left_inv hq

#print axioms exists_levelChart

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


