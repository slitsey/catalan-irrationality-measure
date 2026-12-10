module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ProbeSites
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class

theorem probeSite_probeInd (D : ClassDRationalDesign) {n : ℕ} (hn : 0 < n)
    (j : ↥(D.blocks.common.nodes n)) (k : Fin (ep D).nSp) :
    (ep D).probeInd k (probeSite D n j) = 1 := by
  let b := probeBlock D n j
  have hbounds := ((D.blocks.common.block b).mem_nodes n j.val).mp (probeBlock_mem D n j)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hlo : (D.blocks.common.block b).u ≤ (j.val / n : ℚ) := (le_div_iff₀ hnQ).mpr hbounds.1
  have hhi : (j.val / n : ℚ) ≤ (D.blocks.common.block b).v := ((div_lt_iff₀ hnQ).mpr hbounds.2.1).le
  unfold EP.probeInd
  simp only [ep]
  apply if_pos
  constructor
  · simp [probeSite]
  · refine ⟨((D.blocks.common.block b).u, (D.blocks.common.block b).v), List.mem_ofFn.mpr ⟨b, rfl⟩, ?_⟩
    have hreal : (probeSite D n j).1.re = ((j.val / n : ℚ) : ℝ) := by
      change ((j.val / n : ℚ) : ℂ).re = _
      norm_cast
    change ((D.blocks.common.block b).u : ℝ) ≤ (probeSite D n j).1.re ∧
      (probeSite D n j).1.re ≤ ((D.blocks.common.block b).v : ℝ)
    rw [hreal]
    exact ⟨Rat.cast_le.mpr hlo, Rat.cast_le.mpr hhi⟩

theorem member_common_grid (D : ClassDRationalDesign) (i : D.familyOf.ι) {n : ℕ}
    (hscale : D.toClassDDesign.nativeScale i = n) {j : ℕ} (hj : j ∈ D.toClassDDesign.common i) :
    j ∈ D.blocks.common.nodes n := by
  have hg := D.geometry_eq i.1
  have hn : D.stride * i.1 = n := hscale
  rw [hn] at hg
  change j ∈ (D.blocks.geometry n).C
  rw [← hg]
  exact D.toClassDDesign.common_subset i hj

noncomputable def memberProbeSite (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2)
    (n : ℕ) (hscale : D.toClassDDesign.nativeScale i = n)
    (j : ↥(D.toClassDDesign.probeNodes i T)) : Site :=
  probeSite D n ⟨j.val, member_common_grid D i hscale (by
    have hs : D.toClassDDesign.probeNodes i T ⊆ D.toClassDDesign.common i := by
      rw [D.toClassDDesign.probeNodes_eq_sdiff]
      exact Finset.sdiff_subset
    exact hs j.2)⟩

noncomputable def memberProbeSites (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2)
    (n : ℕ) (hscale : D.toClassDDesign.nativeScale i = n) : Finset Site :=
  Finset.univ.image (memberProbeSite D i T n hscale)

theorem memberProbeSite_injective (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2)
    {n : ℕ} (hn : 0 < n) (hscale : D.toClassDDesign.nativeScale i = n) :
    Function.Injective (memberProbeSite D i T n hscale) := by
  intro j l he
  have hh := probeSite_injective D hn he
  have hv : j.val = l.val := congrArg (fun v : ↥(D.blocks.common.nodes n) => v.val) hh
  exact Subtype.ext hv

theorem memberProbeSites_card (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2)
    {n : ℕ} (hn : 0 < n) (hscale : D.toClassDDesign.nativeScale i = n) :
    (memberProbeSites D i T n hscale).card = (D.toClassDDesign.probeNodes i T).card := by
  rw [memberProbeSites, Finset.card_image_of_injective _ (memberProbeSite_injective D i T hn hscale),
    Finset.card_univ, Fintype.card_coe]

theorem memberProbeSites_subset (D : ClassDRationalDesign) (pt : ℕ → ℝ) (i : D.familyOf.ι) (T : Finset i.2)
    {n : ℕ} (hn : 0 < n) (hscale : D.toClassDDesign.nativeScale i = n) (k : Fin (ep D).nSp) :
    memberProbeSites D i T n hscale ⊆ (ep D).sites pt n k := by
  intro s hs
  simp only [memberProbeSites, Finset.mem_image] at hs
  obtain ⟨j, _, rfl⟩ := hs
  exact probeSite_mem D pt hn _ k

end CatalanCore.Uniform.Decay.Machine.Lowner



