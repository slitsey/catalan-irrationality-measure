module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseGeometry

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Complex Set Filter Topology Polynomial CoverAux Band

theorem cutCell_pattern_unique {cuts p q : Finset ℝ} {x : ℝ}
    (hp : p⊆cuts) (hq : q⊆cuts) (hxp : x∈cutCell cuts p) (hxq : x∈cutCell cuts q) : p=q := by
  classical
  apply Finset.ext
  intro a
  by_cases ha : a∈cuts
  · exact (hxp a ha).trans (hxq a ha).symm
  · exact iff_of_false (fun h => ha (hp h)) (fun h => ha (hq h))

theorem gapCell_of_cutCell (d : Data) (c : BandCertificate d) (h : d.Admissible) (J : ℝ)
    {p : Finset ℝ} {q x : ℝ} (hq : q∈gapCell d c J p)
    (hx : x∈cutCell (densityCuts d J) p) (hn : x∉densityCuts d J) : x∈gapCell d c J p := by
  classical
  refine ⟨hx,⟨?_,?_,?_⟩,?_⟩
  · intro hz
    have hp : d.P.eval x=0 := by rw [eval_real] at hz; exact_mod_cast hz
    have hr := (Polynomial.mem_roots (P_polynomial_ne_zero d h)).mpr hp
    exact hn (by simp [densityCuts,hr])
  · intro hx1
    exact hn (by simp [densityCuts,hx1])
  · intro hxe
    exact hn (by simp [densityCuts,hxe])
  · intro iv hi hxi
    have hL : iv.1∈densityCuts d J := by simp [densityCuts,(c.endpoint_roots hi).1]
    have hR : iv.2∈densityCuts d J := by simp [densityCuts,(c.endpoint_roots hi).2]
    by_cases hqL : q < iv.1
    · have he : iv.1≤q := (hq.1 iv.1 hL).mp ((hx iv.1 hL).mpr hxi.1)
      exact (not_le_of_gt hqL) he
    · have hqR : iv.2 < q := by
        by_contra hh
        exact hq.2.2 iv hi ⟨le_of_not_gt hqL,le_of_not_gt hh⟩
      have he : iv.2≤x := (hx iv.2 hR).mp ((hq.1 iv.2 hR).mpr hqR.le)
      have hxe : x=iv.2 := le_antisymm hxi.2 he
      exact hn (hxe.symm ▸ hR)

theorem gap_left_subset (d : Data) (c : BandCertificate d) (h : d.Admissible) (J : ℝ)
    {p : Finset ℝ} {q a : ℝ} (hq : q∈gapCell d c J p) (hqa : q<a)
    (hc : ∀ v∈densityCuts d J,v≤q ∨ a≤v) : Ioo q a ⊆ gapCell d c J p := by
  intro x hx
  apply gapCell_of_cutCell d c h J hq
  · intro v hv
    constructor
    · intro hp
      exact ((hq.1 v hv).mp hp).trans hx.1.le
    · intro hvx
      apply (hq.1 v hv).mpr
      rcases hc v hv with hvq | hav
      · exact hvq
      · linarith [hx.2]
  · intro hxc
    rcases hc x hxc with hh | hh <;> linarith [hx.1,hx.2]

theorem gap_right_subset (d : Data) (c : BandCertificate d) (h : d.Admissible) (J : ℝ)
    {p : Finset ℝ} {a q : ℝ} (hq : q∈gapCell d c J p) (hqn : q∉densityCuts d J) (haq : a<q)
    (hc : ∀ v∈densityCuts d J,v≤a ∨ q≤v) : Ioo a q ⊆ gapCell d c J p := by
  intro x hx
  apply gapCell_of_cutCell d c h J hq
  · intro v hv
    constructor
    · intro hp
      have hvq := (hq.1 v hv).mp hp
      rcases hc v hv with hva | hqv
      · exact hva.trans hx.1.le
      · have he : v=q := le_antisymm hvq hqv
        exact (hqn (he ▸ hv)).elim
    · intro hvx
      exact (hq.1 v hv).mpr (hvx.trans hx.2.le)
  · intro hxc
    rcases hc x hxc with hh | hh <;> linarith [hx.1,hx.2]

theorem gap_left_geometry (d : Data) (c : BandCertificate d) (h : d.Admissible) (J : ℝ)
    {p : Finset ℝ} {q a : ℝ} (hq : q∈gapCell d c J p) (hqa : q<a)
    (hc : ∀ v∈densityCuts d J,v≤q ∨ a≤v) :
    (∀ᶠ x in 𝓝[<] a,x∈gapCell d c J p) ∧ a∈closure (gapCell d c J p) := by
  have hi := gap_left_subset d c h J hq hqa hc
  constructor
  · have hnear : ∀ᶠ x : ℝ in 𝓝 a,q<x := Ioi_mem_nhds hqa
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hqx hxa
    exact hi ⟨hqx,hxa⟩
  · apply closure_mono hi
    rw [closure_Ioo (ne_of_lt hqa)]
    exact ⟨hqa.le,le_rfl⟩

theorem gap_right_geometry (d : Data) (c : BandCertificate d) (h : d.Admissible) (J : ℝ)
    {p : Finset ℝ} {a q : ℝ} (hq : q∈gapCell d c J p) (hqn : q∉densityCuts d J) (haq : a<q)
    (hc : ∀ v∈densityCuts d J,v≤a ∨ q≤v) :
    (∀ᶠ x in 𝓝[>] a,x∈gapCell d c J p) ∧ a∈closure (gapCell d c J p) := by
  have hi := gap_right_subset d c h J hq hqn haq hc
  constructor
  · have hnear : ∀ᶠ x : ℝ in 𝓝 a,x<q := Iio_mem_nhds haq
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hxq hax
    exact hi ⟨hax,hxq⟩
  · apply closure_mono hi
    rw [closure_Ioo (ne_of_lt haq)]
    exact ⟨le_rfl,haq.le⟩

theorem gap_left_tail (d : Data) (c : BandCertificate d) (h : d.Admissible) (J : ℝ)
    {p : Finset ℝ} {q : ℝ} (hq : q∈gapCell d c J p)
    (hc : ∀ v∈densityCuts d J,q<v) : ∀ᶠ x in atBot,x∈gapCell d c J p := by
  filter_upwards [eventually_lt_atBot q] with x hx
  apply gapCell_of_cutCell d c h J hq
  · intro v hv
    exact iff_of_false (fun hp => not_le_of_gt (hc v hv) ((hq.1 v hv).mp hp))
      (not_le_of_gt (hx.trans (hc v hv)))
  · intro hxc
    exact (not_lt_of_gt hx) (hc x hxc)

#print axioms gap_left_geometry
#print axioms gap_right_geometry
#print axioms gap_left_tail

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
