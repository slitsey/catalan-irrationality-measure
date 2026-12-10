module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryPair

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric

theorem conjugates_separated_by_profiles {l : Filter ℝ} (a : ℝ → ℝ)
    (B : Fin 4 → ℝ → ℂ) (ρ : Fin 4 → ℝ)
    (hT : ∀ k, Tendsto (fun x : ℝ => (a x : ℂ)*B k x) l (𝓝 (ρ k : ℂ)))
    (i j : Fin 4) (hne : ρ i ≠ ρ j) : ∀ᶠ x in l, star (B i x) ≠ B j x := by
  have hs : Tendsto (fun x : ℝ => (a x : ℂ)*star (B i x)) l (𝓝 (ρ i : ℂ)) := by
    have hh := (continuous_star.tendsto (ρ i : ℂ)).comp (hT i)
    have he : (fun x : ℝ => star ((a x : ℂ)*B i x)) = fun x : ℝ => (a x : ℂ)*star (B i x) := by
      funext x
      simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
      ring
    simp only [Function.comp_def] at hh
    rw [he] at hh
    simpa only [Complex.star_def,Complex.conj_ofReal] using hh
  have hn : (ρ i : ℂ)-(ρ j : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  filter_upwards [(hs.sub (hT j)).eventually_ne hn] with x hx
  intro he
  apply hx
  change (a x : ℂ)*star (B i x)-(a x : ℂ)*B j x=0
  rw [he,sub_self]

theorem conjugate_pair_of_two_real (B : Fin 4 → ℂ)
    (hroot : ∀ i, ∃ j, star (B i)=B j) (h2 : (B 2).im=0) (h3 : (B 3).im=0)
    (hcount : Set.ncard {i : Fin 4 | (B i).im=0}=2) :
    ∀ k, star (B k)=B ((Equiv.swap (0 : Fin 4) 1) k) := by
  classical
  let S : Set (Fin 4) := {i | (B i).im=0}
  have hsub : ({2,3} : Set (Fin 4)) ⊆ S := by
    intro i hi
    simp only [mem_insert_iff,mem_singleton_iff] at hi
    rcases hi with rfl|rfl
    · exact h2
    · exact h3
  have hS : S=({2,3} : Set (Fin 4)) := by
    apply Eq.symm
    apply Set.eq_of_subset_of_ncard_le hsub
    change Set.ncard {i : Fin 4 | (B i).im=0} ≤ Set.ncard ({2,3} : Set (Fin 4))
    rw [hcount]
    norm_num
  have hn0 : (B 0).im ≠ 0 := by
    intro he
    have hm : (0 : Fin 4) ∈ S := he
    rw [hS] at hm
    norm_num at hm
  have h01 : star (B 0)=B 1 := by
    obtain ⟨j,hj⟩ := hroot 0
    fin_cases j
    · change star (B 0)=B 0 at hj
      have hi := congrArg Complex.im hj
      simp only [Complex.star_def,Complex.conj_im] at hi
      exfalso; apply hn0; linarith
    · exact hj
    · change star (B 0)=B 2 at hj
      have hi := congrArg Complex.im hj
      simp only [Complex.star_def,Complex.conj_im,h2] at hi
      exfalso; apply hn0; linarith
    · change star (B 0)=B 3 at hj
      have hi := congrArg Complex.im hj
      simp only [Complex.star_def,Complex.conj_im,h3] at hi
      exfalso; apply hn0; linarith
  have h10 : star (B 1)=B 0 := by
    simpa only [star_star] using (congrArg star h01).symm
  have hs2 : star (B 2)=B 2 := by apply Complex.ext <;> simp [h2]
  have hs3 : star (B 3)=B 3 := by apply Complex.ext <;> simp [h3]
  intro k
  fin_cases k <;> simp only [Equiv.swap_apply_def] <;> norm_num <;> assumption

#print axioms conjugates_separated_by_profiles
#print axioms conjugate_pair_of_two_real

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
