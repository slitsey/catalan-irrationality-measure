module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryProfiles

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Set Complex

theorem conjugate_pair_zero_two_of_two_real (B : Fin 4 → ℂ)
    (hc : ∀ i, ∃ j, star (B i)=B j) (h1 : (B 1).im=0) (h3 : (B 3).im=0)
    (hn : Set.ncard {i : Fin 4 | (B i).im=0}=2) :
    ∀ k, star (B k)=B ((Equiv.swap (0 : Fin 4) 2) k) := by
  classical
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hcount : Set.ncard {i : Fin 4 | (B (σ i)).im=0}=2 := by
    have he := Set.ncard_preimage_of_injective_subset_range σ.injective
      (s := {i : Fin 4 | (B i).im=0}) (by simp only [σ.surjective.range_eq,subset_univ])
    exact he.trans hn
  have hconj (i : Fin 4) : ∃ j, star (B (σ i))=B (σ j) := by
    obtain ⟨j,hj⟩ := hc (σ i)
    exact ⟨σ.symm j,by simpa only [σ.apply_symm_apply] using hj⟩
  have hpair := conjugate_pair_of_two_real (fun i => B (σ i)) hconj
    (by simpa [σ,Equiv.swap_apply_def] using h1)
    (by simpa [σ,Equiv.swap_apply_def] using h3) hcount
  intro k
  have he := hpair (σ.symm k)
  fin_cases k <;> simpa [σ,Equiv.swap_apply_def] using he

#print axioms conjugate_pair_zero_two_of_two_real

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
