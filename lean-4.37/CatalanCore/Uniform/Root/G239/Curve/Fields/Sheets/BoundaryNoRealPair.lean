module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryProfiles

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Complex

theorem conjugate_second_pair_of_no_real (B : Fin 4 → ℂ) (hi : Function.Injective B)
    (hc : ∀ i, ∃ j, star (B i)=B j) (hn : ∀ i, (B i).im ≠ 0)
    (h01 : star (B 0)=B 1) : star (B 2)=B 3 ∧ star (B 3)=B 2 := by
  have h10 : star (B 1)=B 0 := by rw [← h01,star_star]
  have h23 : star (B 2)=B 3 := by
    obtain ⟨j,hj⟩ := hc 2
    fin_cases j
    · change star (B 2)=B 0 at hj
      have he : B 2=B 1 := by simpa only [star_star,h01] using congrArg star hj
      have hh := hi he
      norm_num at hh
    · change star (B 2)=B 1 at hj
      have he : B 2=B 0 := by simpa only [star_star,h10] using congrArg star hj
      have hh := hi he
      norm_num at hh
    · change star (B 2)=B 2 at hj
      have him := congrArg Complex.im hj
      simp only [Complex.star_def,Complex.conj_im] at him
      exact (hn 2 (by linarith)).elim
    · exact hj
  exact ⟨h23,by rw [← h23,star_star]⟩

#print axioms conjugate_second_pair_of_no_real

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
