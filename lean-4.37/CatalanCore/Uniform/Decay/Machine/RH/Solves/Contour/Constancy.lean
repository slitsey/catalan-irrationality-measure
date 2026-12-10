module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Imaginary
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem interval_convex (e : Ends) (I : Fin 9) : Convex ℝ (e.interval I) := by
  fin_cases I
  · exact convex_Iio _
  · exact convex_Ioo _ _
  · exact convex_Ioo _ _
  · exact convex_Ioo _ _
  · exact convex_Ioo _ _
  · exact convex_Ioo _ _
  · exact convex_Ioo _ _
  · exact convex_Ioo _ _
  · exact convex_Ioi _

theorem interval_ne_fixed (e : Ends) {I : Fin 9} {x : ℝ} (hx : x ∈ e.interval I) :
    x ≠ -1 ∧ x ≠ 1 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := e.order
  fin_cases I <;> simp [Ends.interval] at hx <;> constructor <;> intro h <;> subst x <;> linarith

/-- The corrected imaginary primitive sums along the two sheets of each seam are constant. -/
theorem imaginary_pair_derivative {P : Parameters} (C : Curve P) {I : Fin 9} {x : ℝ}
    (hx : x ∈ C.interval I) (h0 : x ≠ 0) (a : Fin 4) :
    HasDerivAt (fun t : ℝ => imaginary C a t + imaginary C (Ends.sheet I a) t) 0 x := by
  obtain ⟨hm,h1⟩ := interval_ne_fixed C.toEnds hx
  have hd := (hasDerivAt_imaginary C hx hm h0 h1 a).add
    (hasDerivAt_imaginary C hx hm h0 h1 (Ends.sheet I a))
  have he := congrArg Complex.im (C.y_real I x hx h0 a).2
  have hh : (C.y a x).im + (C.y (Ends.sheet I a) x).im = 0 := by
    simp only [Complex.star_def, Complex.conj_im] at he
    linarith
  rwa [hh] at hd

theorem imaginary_pair_eq {P : Parameters} (C : Curve P) (I : Fin 9) (a : Fin 4)
    {x y : ℝ} (hx : x ∈ C.interval I) (hy : y ∈ C.interval I) :
    imaginary C a x + imaginary C (Ends.sheet I a) x =
      imaginary C a y + imaginary C (Ends.sheet I a) y := by
  have hc := (continuous_imaginary C a).add (continuous_imaginary C (Ends.sheet I a))
  have hseg {a b : ℝ} (ha : a ∈ C.interval I) (hb : b ∈ C.interval I) :
      Icc a b ⊆ C.interval I := (interval_convex C.toEnds I).ordConnected.out ha hb
  rcases le_total x y with h | h
  · exact ((eq_on_Icc_except_zero hc.continuousOn
      (fun z hz h0 => imaginary_pair_derivative C (hseg hx hy ⟨hz.1.le,hz.2.le⟩) h0 a)) y ⟨h,le_rfl⟩).symm
  · exact (eq_on_Icc_except_zero hc.continuousOn
      (fun z hz h0 => imaginary_pair_derivative C (hseg hy hx ⟨hz.1.le,hz.2.le⟩) h0 a)) x ⟨h,le_rfl⟩

/-- Continuity propagates each seam sum all the way to both finite band ends. -/
theorem imaginary_pair_eq_closure {P : Parameters} (C : Curve P) (I : Fin 9) (a : Fin 4)
    {x y : ℝ} (hx : x ∈ closure (C.interval I)) (hy : y ∈ closure (C.interval I)) :
    imaginary C a x + imaginary C (Ends.sheet I a) x =
      imaginary C a y + imaginary C (Ends.sheet I a) y := by
  classical
  have hne : (C.interval I).Nonempty := by
    by_contra h
    simp only [Set.not_nonempty_iff_eq_empty] at h
    simpa [h] using hx
  obtain ⟨z,hz⟩ := hne
  have hc := (continuous_imaginary C a).add (continuous_imaginary C (Ends.sheet I a))
  have hsub : closure (C.interval I) ⊆
      {w | imaginary C a w + imaginary C (Ends.sheet I a) w = imaginary C a z + imaginary C (Ends.sheet I a) z} := by
    apply closure_minimal
    · intro w hw; exact imaginary_pair_eq C I a hw hz
    · exact isClosed_eq hc continuous_const
  exact (hsub hx).trans (hsub hy).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
