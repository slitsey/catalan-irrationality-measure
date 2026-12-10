module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryProfiles

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric

theorem profiles_pair_eventually {l : Filter ℝ} (a : ℝ → ℝ) (B : Fin 4 → ℝ → ℂ)
    (A b c : ℝ) (hAb : A ≠ b) (hAc : A ≠ c) (hbc : b ≠ c)
    (hT : ∀ k, Tendsto (fun x : ℝ => (a x : ℂ)*B k x) l (𝓝 ((![A,A,b,c] : Fin 4 → ℝ) k : ℂ)))
    (hroot : ∀ᶠ x in l, ∀ i, ∃ j, star (B i x)=B j x)
    (hcount : ∀ᶠ x in l, Set.ncard {i : Fin 4 | (B i x).im=0}=2) :
    ∀ᶠ x in l, ∀ k, star (B k x)=B ((Equiv.swap (0 : Fin 4) 1) k) x := by
  have h2 : ∀ᶠ x in l, ∀ j : Fin 4, j ≠ 2 → star (B 2 x) ≠ B j x := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j=2
    · exact Eventually.of_forall (fun _ hn => False.elim (hn hj))
    · have hn : (![A,A,b,c] : Fin 4 → ℝ) 2 ≠ (![A,A,b,c] : Fin 4 → ℝ) j := by
        fin_cases j
        · exact Ne.symm hAb
        · exact Ne.symm hAb
        · exact False.elim (hj rfl)
        · exact hbc
      filter_upwards [conjugates_separated_by_profiles a B _ hT 2 j hn] with x hx
      exact fun _ => hx
  have h3 : ∀ᶠ x in l, ∀ j : Fin 4, j ≠ 3 → star (B 3 x) ≠ B j x := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j=3
    · exact Eventually.of_forall (fun _ hn => False.elim (hn hj))
    · have hn : (![A,A,b,c] : Fin 4 → ℝ) 3 ≠ (![A,A,b,c] : Fin 4 → ℝ) j := by
        fin_cases j
        · exact Ne.symm hAc
        · exact Ne.symm hAc
        · exact Ne.symm hbc
        · exact False.elim (hj rfl)
      filter_upwards [conjugates_separated_by_profiles a B _ hT 3 j hn] with x hx
      exact fun _ => hx
  filter_upwards [h2,h3,hroot,hcount] with x hx2 hx3 hxr hxc
  have hreal (i : Fin 4) (hn : ∀ j : Fin 4, j ≠ i → star (B i x) ≠ B j x) : (B i x).im=0 := by
    obtain ⟨j,hj⟩ := hxr i
    have hji : j=i := by by_contra he; exact hn j he hj
    rw [hji] at hj
    have hi := congrArg Complex.im hj
    simp only [Complex.star_def,Complex.conj_im] at hi
    linarith
  exact conjugate_pair_of_two_real (fun k => B k x) hxr (hreal 2 hx2) (hreal 3 hx3) hxc

#print axioms profiles_pair_eventually

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
