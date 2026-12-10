module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GapGerm
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem gap_disc_with_decay {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 3 ∨ I = 5) {x : ℝ}
    (hx : x ∈ C.interval I) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ X : PrimitiveDisc C I x, ∃ B : BandDisc X D,
      0 ≤ x → ∀ z ∈ ball (x : ℂ) B.radius, columnGermExponent X z < 0 := by
  obtain ⟨X,⟨B⟩⟩ := gap_disc C D hD hI hx hxmark
  by_cases hx0 : 0 ≤ x
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (by intro he; exact hxmark (by simp [marked,← he]))
    have hx1 : x < 1 := by rcases hI with rfl | rfl <;> linarith [hx.2,C.order.2.2.2.2.1,C.order.2.2.2.2.2.1]
    have hxgap : x ∈ Ioo (0 : ℝ) C.s₁ ∪ C.interval 5 := by
      rcases hI with rfl | rfl
      · exact Or.inl ⟨hxpos,hx.2⟩
      · exact Or.inr hx
    have hcol : C.colPhase x < 0 := (C.real_signs hP).2.2.2.1 x hxgap
    have hn : columnGermExponent X x < 0 := by
      rw [columnGermExponent_centre hP X hxpos hx1]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hP.1) hcol
    have he := (columnGermExponent_continuousAt X X.centre_mem).eventually (Iio_mem_nhds hn)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
    refine ⟨X,B.shrink (min B.radius r) (lt_min B.radius_pos hr) (min_le_left _ _),?_⟩
    intro _ z hz
    exact hs (ball_subset_ball (min_le_right B.radius r) hz)
  · exact ⟨X,B,fun hh => False.elim (hx0 hh)⟩

theorem BandDisc.free_gap_jump_limit {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 3 ∨ I = 5) {x : ℝ}
    {X : PrimitiveDisc C I x} (B : BandDisc X D)
    (hneg : 0 ≤ x → ∀ z ∈ ball (x : ℂ) B.radius, columnGermExponent X z < 0)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ball (x : ℂ) B.radius \ marked C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) → ∀ o z, z ∈ K → z.im ≠ 0 →
      ‖germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z-
        monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I z‖ ≤ ε := by
  by_cases hx : 0 ≤ x
  · obtain ⟨c,hc,A,hA,hbound⟩ := column_germ_bound X hK
      (fun z hz => B.subset_primitives (hKU hz).1) (fun z hz => hneg hx z (hKU hz).1)
    have he := exponential_eventually_small hc hε (A := 4*A)
    filter_upwards [he] with j hj
    intro t ht k hk o z hz him
    rw [B.free_gap_error_eq hD hI j t k o ht (hKU hz).1]
    simp only [hx,ite_true]
    exact (Seams.norm_single_le 2 3 _).trans ((mul_le_mul_of_nonneg_left (hbound j o z hz) (by norm_num)).trans (by nlinarith [hj]))
  · apply Eventually.of_forall
    intro j t ht k hk o z hz him
    rw [B.free_gap_error_eq hD hI j t k o ht (hKU hz).1]
    simpa only [hx,ite_false,norm_zero] using hε.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

