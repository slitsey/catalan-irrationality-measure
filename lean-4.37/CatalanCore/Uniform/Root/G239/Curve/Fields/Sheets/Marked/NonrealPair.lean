module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealEnumeration
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Set Complex

theorem nonreal_of_two_real_indices (r : Fin 4 → ℂ)
    (hcount : Set.ncard {i : Fin 4 | (r i).im=0}=2)
    (c d : Fin 4) (hcd : c ≠ d) (hc : (r c).im=0) (hd : (r d).im=0)
    (a : Fin 4) (hac : a ≠ c) (had : a ≠ d) : (r a).im ≠ 0 := by
  have hsub : ({c,d} : Set (Fin 4)) ⊆ {i | (r i).im=0} := by
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact hc
    · exact Set.mem_singleton_iff.mp hi ▸ hd
  have he : ({c,d} : Set (Fin 4))={i | (r i).im=0} :=
    Set.eq_of_subset_of_ncard_le hsub (by simp [hcount,hcd]) (Set.toFinite _)
  intro ha
  have hm : a ∈ ({c,d} : Set (Fin 4)) := he.symm ▸ ha
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,hac,had,false_or] using hm

#print axioms nonreal_of_two_real_indices
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
