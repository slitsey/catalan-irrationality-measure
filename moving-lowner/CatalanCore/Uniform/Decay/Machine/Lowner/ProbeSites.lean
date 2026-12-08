module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperSites
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class

noncomputable def probeCosetAt (D : ClassDRationalDesign) (b : Fin D.blocks.common.n) : Coset :=
  { offset := ((D.blocks.common.block b).residue : ℚ),
    support := [(.rational (D.blocks.common.block b).u, .rational (D.blocks.common.block b).v)],
    jetOrd := 0, fugacity := 1, atomField := atomField D, step := (D.blocks.common.block b).d }

noncomputable def probeSlot (D : ClassDRationalDesign) (b : Fin D.blocks.common.n) : ℕ :=
  Fintype.card (Helper D) + b.val

noncomputable def probeBlock (D : ClassDRationalDesign) (n : ℕ) (j : ↥(D.blocks.common.nodes n)) :
    Fin D.blocks.common.n := Classical.choose (Finset.mem_biUnion.mp j.2)

theorem probeBlock_mem (D : ClassDRationalDesign) (n : ℕ) (j : ↥(D.blocks.common.nodes n)) :
    j.val ∈ (D.blocks.common.block (probeBlock D n j)).nodes n :=
  (Classical.choose_spec (Finset.mem_biUnion.mp j.2)).2

noncomputable def probeSite (D : ClassDRationalDesign) (n : ℕ) (j : ↥(D.blocks.common.nodes n)) : Site :=
  ((j.val / n : ℚ), probeSlot D (probeBlock D n j), 0)

theorem probeSlot_lt (D : ClassDRationalDesign) (k : Fin (ep D).nSp) (b : Fin D.blocks.common.n) :
    probeSlot D b < ((ep D).species k).cosets.length := by
  simpa [probeSlot, ep, helperCosets, probeCosets] using Nat.add_lt_add_left b.isLt (Fintype.card (Helper D))

theorem probeCoset_get (D : ClassDRationalDesign) (k : Fin (ep D).nSp) (b : Fin D.blocks.common.n) :
    ((ep D).species k).cosets.get ⟨probeSlot D b, probeSlot_lt D k b⟩ = probeCosetAt D b := by
  have hle : (helperCosets D).length ≤ probeSlot D b := by simp [helperCosets, probeSlot]
  simp only [ep, List.get_eq_getElem]
  rw [List.getElem_append_right hle]
  simp [probeCosets, helperCosets, probeSlot, probeCosetAt]

theorem probeSite_mem (D : ClassDRationalDesign) (pt : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (j : ↥(D.blocks.common.nodes n)) (k : Fin (ep D).nSp) :
    probeSite D n j ∈ (ep D).sites pt n k := by
  let b := probeBlock D n j
  have hj := probeBlock_mem D n j
  obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hj
  have hbounds := ((D.blocks.common.block b).mem_nodes n j.val).mp (probeBlock_mem D n j)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hscaled : ((D.blocks.common.block b).u : ℝ) ≤ ((j.val / n : ℚ) : ℝ) ∧
      ((j.val / n : ℚ) : ℝ) ≤ ((D.blocks.common.block b).v : ℝ) := by
    constructor
    · exact_mod_cast ((le_div_iff₀ hnQ).mpr hbounds.1)
    · exact_mod_cast ((div_lt_iff₀ hnQ).mpr hbounds.2.1).le
  have hgrid : ((D.blocks.common.block b).residue : ℚ) +
      ((D.blocks.common.block b).d : ℚ) * (m : ℤ) = j.val := by
    rw [← he]
    push_cast
    ring
  have hy : (j.val / n : ℚ) ∈ (probeCosetAt D b).sites pt n := by
    have hh := coset_mem_sites (probeCosetAt D b) pt hn (D.blocks.common.block b).hd (m : ℤ) ?_
    · simpa only [probeCosetAt, hgrid] using hh
    · refine ⟨(.rational (D.blocks.common.block b).u, .rational (D.blocks.common.block b).v), by simp [probeCosetAt], ?_⟩
      simpa only [probeCosetAt, Endpoint.val, hgrid] using hscaled
  let c : Fin ((ep D).species k).cosets.length := ⟨probeSlot D b, probeSlot_lt D k b⟩
  have hy' : (j.val / n : ℚ) ∈ (((ep D).species k).cosets.get c).sites pt n := by
    rw [show ((ep D).species k).cosets.get c = probeCosetAt D b from probeCoset_get D k b]
    exact hy
  simpa only [probeSite, c, b] using site_mem_of_coset (ep D) pt n k c hy'

theorem probeSite_point (D : ClassDRationalDesign) (n : ℕ) (j : ↥(D.blocks.common.nodes n)) :
    (probeSite D n j).1 = (j.val : ℂ) / (n : ℂ) := by simp [probeSite]

theorem probeSite_injective (D : ClassDRationalDesign) {n : ℕ} (hn : 0 < n) :
    Function.Injective (probeSite D n) := by
  intro j l he
  have hh := congrArg Prod.fst he
  rw [probeSite_point, probeSite_point] at hh
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hj := (div_left_inj₀ hnC).mp hh
  apply Subtype.ext
  exact_mod_cast hj

end CatalanCore.Uniform.Decay.Machine.Lowner
