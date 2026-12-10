module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorBaseline
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FirstGermDecay
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

 def ExteriorFirstControl {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (D : Lenses) (δ : ℝ) (X : PrimitiveDisc C I x) (r : ℝ) : Prop :=
  (I = 0 → ball (x : ℂ) r ⊆ D.left ∨ ∀ z ∈ ball (x : ℂ) r, firstGermExponent X z < 0) ∧
  (I ≠ 0 → ball (x : ℂ) r ⊆ D.leftᶜ ∧
    (ball (x : ℂ) r ⊆ D.right ∨ ∀ z ∈ ball (x : ℂ) r, firstGermExponent X z-δ < 0))

theorem exterior_disc_with_control {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (hδ : 0 < δ) (D : Lenses) (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 0 ∨ I = 6 ∨ I = 8)
    {x : ℝ} (hx : x ∈ C.interval I) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ X : PrimitiveDisc C I x, ∃ B : BandDisc X (exteriorLenses D I),
      (∀ z ∈ ball (x : ℂ) B.radius, rowGermExponent X z < 0) ∧ ExteriorFirstControl D δ X B.radius := by
  obtain ⟨X,B,hrow⟩ := exterior_disc_with_row_decay hP C D hD hI hx hxmark
  have hn0 : (0 : ℝ) < P.n0 := by exact_mod_cast hP.1
  by_cases hi : I = 0
  · subst I
    by_cases hl : (x : ℂ) ∈ D.left
    · obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hD.open_left.mem_nhds hl)
      refine ⟨X,B.shrink (min B.radius r) (lt_min B.radius_pos hr) (min_le_left _ _),?_,?_⟩
      · exact fun z hz => hrow z (ball_subset_ball (min_le_left _ _) hz)
      · exact ⟨fun _ => Or.inl (fun z hz => hs (ball_subset_ball (min_le_right _ _) hz)),fun hi => False.elim (hi rfl)⟩
    · obtain ⟨xL,hxL,htrace,hnegative,hclosed⟩ := hD.left_trace
      have hxcb : x < C.cb := lt_trans hx (lt_trans C.order.1 C.order.2.1)
      have hxxL : x ≤ xL := by
        by_contra hh
        exact hl ((htrace x).mpr ⟨lt_of_not_ge hh,hxcb⟩)
      have hw : C.lensPhase x < 0 := lt_trans (hnegative x hxxL) (by norm_num)
      have hp : firstGermExponent X x < 0 := by
        rw [firstGermExponent_centre hP X]
        exact mul_neg_of_pos_of_neg hn0 hw
      have he := (B.firstGermExponent_continuousAt (mem_ball_self B.radius_pos)).eventually (Iio_mem_nhds hp)
      obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
      refine ⟨X,B.shrink (min B.radius r) (lt_min B.radius_pos hr) (min_le_left _ _),?_,?_⟩
      · exact fun z hz => hrow z (ball_subset_ball (min_le_left _ _) hz)
      · exact ⟨fun _ => Or.inr (fun z hz => hs (ball_subset_ball (min_le_right _ _) hz)),fun hi => False.elim (hi rfl)⟩
  · have hxpos : 1 < x := by
      rcases hI with h | rfl | rfl
      · exact False.elim (hi h)
      · exact hx.1
      · exact lt_trans C.order.2.2.2.2.2.2.1 (lt_trans C.order.2.2.2.2.2.2.2 hx)
    have hnl : (x : ℂ) ∉ closure D.left := by
      obtain ⟨xL,hxL,htrace,hnegative,hclosed⟩ := hD.left_trace
      intro hh
      have hxcb := ((hclosed x).mp hh).2
      linarith [C.order.2.2.1]
    by_cases hr : (x : ℂ) ∈ D.right
    · have hn : ∀ᶠ z in 𝓝 (x : ℂ), z ∉ closure D.left ∧ z ∈ D.right := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnl,hD.open_right.mem_nhds hr] with z hl hr
        exact ⟨hl,hr⟩
      obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
      refine ⟨X,B.shrink (min B.radius r) (lt_min B.radius_pos hr) (min_le_left _ _),?_,?_⟩
      · exact fun z hz => hrow z (ball_subset_ball (min_le_left _ _) hz)
      · refine ⟨fun h => False.elim (hi h),fun _ => ⟨?_,Or.inl ?_⟩⟩
        · intro z hz hh
          exact (hs (ball_subset_ball (min_le_right _ _) hz)).1 (subset_closure hh)
        · exact fun z hz => (hs (ball_subset_ball (min_le_right _ _) hz)).2
    · have hw := hD.positive_exterior x hxpos hr
      have hp : firstGermExponent X x-δ < 0 := by
        rw [firstGermExponent_centre hP X]
        have hh := (lt_div_iff₀ (show (0 : ℝ) < 2*P.n0 by positivity)).mp hw
        nlinarith
      have he := ((B.firstGermExponent_continuousAt (mem_ball_self B.radius_pos)).sub continuousAt_const).eventually (Iio_mem_nhds hp)
      have hn : ∀ᶠ z in 𝓝 (x : ℂ), z ∉ closure D.left ∧ firstGermExponent X z-δ < 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnl,he] with z hl hp
        exact ⟨hl,hp⟩
      obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
      refine ⟨X,B.shrink (min B.radius r) (lt_min B.radius_pos hr) (min_le_left _ _),?_,?_⟩
      · exact fun z hz => hrow z (ball_subset_ball (min_le_left _ _) hz)
      · refine ⟨fun h => False.elim (hi h),fun _ => ⟨?_,Or.inr ?_⟩⟩
        · intro z hz hh
          exact (hs (ball_subset_ball (min_le_right _ _) hz)).1 (subset_closure hh)
        · exact fun z hz => (hs (ball_subset_ball (min_le_right _ _) hz)).2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
