module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Gaps

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

def cutCell (cuts p : Finset ℝ) : Set ℝ := {x | ∀ q ∈ cuts, q ∈ p ↔ q ≤ x}

theorem cutCell_convex (cuts p : Finset ℝ) : Convex ℝ (cutCell cuts p) := by
  refine convex_iff_ordConnected.mpr ⟨?_⟩
  intro x hx y hy z hz q hq
  exact ⟨fun hp => ((hx q hq).mp hp).trans hz.1,
    fun hqz => (hy q hq).mpr (hqz.trans hz.2)⟩

theorem cutCell_no_cross {cuts p : Finset ℝ} {x y q : ℝ}
    (hx : x ∈ cutCell cuts p) (hy : y ∈ cutCell cuts p) (hq : q ∈ cuts)
    (hb : q ∈ Icc x y) : q = x := by
  have hqx := (hx q hq).mp ((hy q hq).mpr hb.2)
  exact le_antisymm hqx hb.1

noncomputable def densityCuts (d : Data) (J : ℝ) : Finset ℝ := by
  classical
  exact d.P.roots.toFinset ∪ d.roots.toFinset ∪ {0,1,d.e,J}

def gapCell (d : Data) (c : BandCertificate d) (J : ℝ) (p : Finset ℝ) : Set ℝ :=
  {x | x ∈ cutCell (densityCuts d J) p ∧ x ∈ baseUncharged d ∧
    ∀ iv ∈ c.bands, x ∉ Icc iv.1 iv.2}

theorem gapCell_convex (d : Data) (c : BandCertificate d) (h : d.Admissible) (J : ℝ) (p : Finset ℝ) :
    Convex ℝ (gapCell d c J p) := by
  classical
  refine convex_iff_ordConnected.mpr ⟨?_⟩
  intro x hx y hy z hz
  have hcell := (cutCell_convex (densityCuts d J) p).ordConnected.out' hx.1 hy.1 hz
  refine ⟨hcell,⟨?_,?_,?_⟩,?_⟩
  · intro hP
    have hPr : d.P.eval z = 0 := by rw [eval_real] at hP; exact_mod_cast hP
    have hroot := (Polynomial.mem_roots (P_polynomial_ne_zero d h)).mpr hPr
    have hcut : z ∈ densityCuts d J := by simp [densityCuts,hroot]
    have heq := cutCell_no_cross hx.1 hy.1 hcut hz
    rw [heq] at hP
    exact hx.2.1.1 hP
  · intro he
    have hcut : z ∈ densityCuts d J := by simp [densityCuts,he]
    have heq := cutCell_no_cross hx.1 hy.1 hcut hz
    exact hx.2.1.2.1 (heq.symm.trans he)
  · intro he
    have hcut : z ∈ densityCuts d J := by simp [densityCuts,he]
    have heq := cutCell_no_cross hx.1 hy.1 hcut hz
    exact hx.2.1.2.2 (heq.symm.trans he)
  · intro iv hiv hzi
    have hxl : x < iv.1 := by
      by_contra hn
      exact hx.2.2 iv hiv ⟨le_of_not_gt hn,hz.1.trans hzi.2⟩
    have hcut : iv.1 ∈ densityCuts d J := by simp [densityCuts,(c.endpoint_roots hiv).1]
    have heq := cutCell_no_cross hx.1 hy.1 hcut ⟨hxl.le,hzi.1.trans hz.2⟩
    exact (ne_of_lt hxl) heq.symm

noncomputable def gapPatterns (d : Data) (c : BandCertificate d) (J : ℝ) : Finset (Finset ℝ) := by
  classical
  exact (densityCuts d J).powerset.filter (fun p => (gapCell d c J p).Nonempty)

noncomputable def gapRepresentative (d : Data) (c : BandCertificate d) (J : ℝ) (p : Finset ℝ) : ℝ := by
  classical
  exact if hp : (gapCell d c J p).Nonempty then Classical.choose hp else 0

theorem gapRepresentative_mem (d : Data) (c : BandCertificate d) (J : ℝ) {p : Finset ℝ}
    (hp : p ∈ gapPatterns d c J) : gapRepresentative d c J p ∈ gapCell d c J p := by
  classical
  have hh : (gapCell d c J p).Nonempty := (Finset.mem_filter.mp hp).2
  simpa only [gapRepresentative,dif_pos hh] using Classical.choose_spec hh

/-- A finite family of convex complementary cells, constructed from the named
cuts, covers every uncharged point outside the closed bands. -/
theorem exists_gapPattern (d : Data) (c : BandCertificate d) (J : ℝ) {x : ℝ}
    (hu : x ∈ baseUncharged d) (hout : ∀ iv ∈ c.bands, x ∉ Icc iv.1 iv.2) :
    ∃ p ∈ gapPatterns d c J, x ∈ gapCell d c J p := by
  classical
  let p := (densityCuts d J).filter (fun q => q ≤ x)
  have hc : x ∈ cutCell (densityCuts d J) p := by
    intro q hq
    simp only [p,Finset.mem_filter,and_iff_right hq]
  have hg : x ∈ gapCell d c J p := ⟨hc,hu,hout⟩
  refine ⟨p,Finset.mem_filter.mpr ⟨?_,⟨x,hg⟩⟩,hg⟩
  exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
