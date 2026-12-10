module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairContinuation
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.SheetReflection
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Intervals

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem minus_one_disc (e : Ends) : ∃ ρ > (0 : ℝ), ∀ x : ℝ,
    (x : ℂ) ∈ ball (-1 : ℂ) ρ → x ≠ -1 →
    x ≠ 0 ∧ ((x ∈ e.interval 1 ∧ x < -1) ∨ (x ∈ e.interval 2 ∧ -1 < x)) := by
  obtain ⟨ρ,hρ,hρL,hρR,hρa⟩ := exists_real_disc_radius e.order.1 e.order.2.1 (by norm_num : (-1 : ℝ) ≠ 0)
  refine ⟨ρ,hρ,?_⟩
  intro x hx hxa
  have hh := real_disc_sides hρL hρR hρa (by simpa using hx) hxa
  exact ⟨hh.1,hh.2.elim (fun h => Or.inl ⟨h,h.2⟩) (fun h => Or.inr ⟨h,h.1⟩)⟩

theorem minus_one_reflections {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) :
    ∃ ρ > (0 : ℝ),
      DifferentiableOn ℂ (reflectedPair (pairAverage (y 0) (y 2)) (pairAverage (y 0) (y 2))) (ball (-1 : ℂ) ρ \ {-1}) ∧
      DifferentiableOn ℂ (reflectedPair (pairCoefficient (y 0) (y 2) (-1) true)
        (pairCoefficient (y 0) (y 2) (-1) true)) (ball (-1 : ℂ) ρ \ {-1}) ∧
      (∀ q : Fin 4, q = 1 ∨ q = 3 → DifferentiableOn ℂ (reflectedPair (y q) (y q)) (ball (-1 : ℂ) ρ \ {-1})) := by
  obtain ⟨ρ,hρ,hgeom⟩ := minus_one_disc e
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball ((-1 : ℝ) : ℂ) ρ → x ≠ -1 →
      ∃ I : Fin 9, x ∈ e.interval I ∧ x ≠ 0 ∧ PairPreserved I 0 2 := by
    intro x hx hxa
    obtain ⟨hx0,hxL | hxR⟩ := hgeom x (by simpa using hx) hxa
    · exact ⟨1,hxL.1,hx0,by simp [PairPreserved,Ends.sheet,Equiv.swap_apply_def]⟩
    · exact ⟨2,hxR.1,hx0,by simp [PairPreserved,Ends.sheet]⟩
  have hAv : DifferentiableOn ℂ (reflectedPair (pairAverage (y 0) (y 2)) (pairAverage (y 0) (y 2)))
      (ball (-1 : ℂ) ρ \ {-1}) := by
    apply pairAverage_reflected_holo hy 0 2
    intro x hx
    have hxa : x ≠ -1 := by intro hh; apply hx.2; simp [hh]
    exact hreal x (by simpa using hx.1) hxa
  have htrace : ∀ x : ℝ, (x : ℂ) ∈ ball ((-1 : ℝ) : ℂ) ρ → x ≠ -1 →
      star (y 0 x-y 2 x) = (if x < -1 then -(1 : ℂ) else 1) * (y 0 x-y 2 x) := by
    intro x hx hxa
    obtain ⟨hx0,hxL | hxR⟩ := hgeom x (by simpa using hx) hxa
    · have h0 : star (y 0 x) = y 2 x := by simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 1 x hxL.1 hx0 0).2
      have h2 : star (y 2 x) = y 0 x := by simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 1 x hxL.1 hx0 2).2
      rw [if_pos hxL.2,star_sub,h0,h2]
      ring
    · have h0 : star (y 0 x) = y 0 x := by simpa [Ends.sheet] using (hy.y_real 2 x hxR.1 hx0 0).2
      have h2 : star (y 2 x) = y 2 x := by simpa [Ends.sheet] using (hy.y_real 2 x hxR.1 hx0 2).2
      rw [if_neg (not_lt.mpr hxR.2.le),star_sub,h0,h2,one_mul]
  have hCo := sheet_pairCoefficient_holo hy 0 2 true (by norm_num : (1 : ℝ)^2=1)
    (fun x hx hxa => by obtain ⟨I,hi,hx0,hp⟩ := hreal x hx hxa; exact ⟨I,hi,hx0⟩)
    (by simpa only [Complex.ofReal_one] using htrace)
  refine ⟨ρ,hρ,hAv,?_,?_⟩
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,one_mul] using hCo
  · intro q hq
    have hH : DifferentiableOn ℂ (reflectedPair (y q) (y q))
        (ball ((-1 : ℝ) : ℂ) ρ \ {((-1 : ℝ) : ℂ)}) := by
      apply sheet_reflected_holo hy q q (a := (-1 : ℝ)) (ρ := ρ)
      intro x hx hxa
      obtain ⟨hx0,hxL | hxR⟩ := hgeom x (by simpa using hx) hxa
      · refine ⟨1,hxL.1,hx0,?_⟩
        rcases hq with rfl | rfl <;> simp [Ends.sheet,Equiv.swap_apply_def]
      · exact ⟨2,hxR.1,hx0,by simp [Ends.sheet]⟩
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hH

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
