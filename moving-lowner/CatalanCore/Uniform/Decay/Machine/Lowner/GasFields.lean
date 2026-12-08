module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Field
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

theorem gasV_eq (D : ClassDRationalDesign) (pt : ℕ → ℝ) (k : Fin (ep D).nSp) (x : Site) :
    (ep D).gasV pt k x = 2 * Real.pi * |x.1.im| + 2 * (frozen D).potential pt x.1 := by
  simp [EP.gasV, EP.bankField, Species.stripInc, EP.image, EP.maps, EP.chargeR, ep,
    stripField_potential]
  change ((Finset.univ : Finset (Fin 1)).card : ℝ) * _ = _
  norm_num

theorem coset_field (D : ClassDRationalDesign) (cs : Coset)
    (hcs : cs ∈ helperCosets D ++ probeCosets D) : cs.atomField = atomField D ∧ cs.jetOrd = 0 ∧ cs.fugacity = 1 := by
  rcases List.mem_append.mp hcs with hcs | hcs <;>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcs <;> exact ⟨rfl, rfl, rfl⟩

theorem gasA_eq (D : ClassDRationalDesign) (ρ : ℝ) (pt : ℕ → ℝ)
    (k : Fin (ep D).nSp) (x : Site)
    (hcs : x.2.1 < (helperCosets D ++ probeCosets D).length) (hx : x.1.im = 0) :
    (ep D).gasA ρ k x = 2 * (frozen D).potential pt x.1 + ρ * (ep D).probeInd k x := by
  have hh := coset_field D ((helperCosets D ++ probeCosets D)[x.2.1]) (List.getElem_mem hcs)
  simp only [EP.gasA, ep, List.getElem?_eq_getElem hcs, hh.1]
  have he : x.1 = (x.1.re : ℂ) := Complex.ext rfl (by simpa using hx)
  rw [he, atomField_re _ pt]

theorem confSites_empty (D : ClassDRationalDesign) (pt : ℕ → ℝ) (n : ℕ) (k : Fin (ep D).nSp) :
    (ep D).confSites pt n k = ∅ := by
  classical
  unfold EP.confSites
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  obtain ⟨c, hc, _⟩ := Finset.mem_biUnion.mp hx
  have hjet : (((ep D).species k).cosets.get c).jetOrd = 0 :=
    (coset_field D _ (List.get_mem _ _)).2.1
  have hc' := (Finset.mem_filter.mp hc).2
  rw [hjet] at hc'
  contradiction

end CatalanCore.Uniform.Decay.Machine.Lowner



