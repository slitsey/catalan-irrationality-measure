module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorGerm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowGermDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RealSigns
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem exterior_disc_with_row_decay {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ}
    (hx : x ∈ C.interval I) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ X : PrimitiveDisc C I x, ∃ B : BandDisc X (exteriorLenses D I),
      ∀ z ∈ ball (x : ℂ) B.radius, rowGermExponent X z < 0 := by
  obtain ⟨X,⟨B⟩⟩ := exterior_disc C D hD hI hx hxmark
  have hxgap : x ∈ C.interval 0 ∪ C.interval 6 ∪ C.interval 8 := by
    rcases hI with rfl | rfl | rfl
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hp : C.rowPhase x < 0 := (C.real_signs hP).2.1 x hxgap
  have hn : rowGermExponent X x < 0 := by
    rw [rowGermExponent_centre hP X]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hP.1) hp
  have he := (B.rowGermExponent_continuousAt (mem_ball_self B.radius_pos)).eventually (Iio_mem_nhds hn)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨X,B.shrink (min B.radius r) (lt_min B.radius_pos hr) (min_le_left _ _),?_⟩
  intro z hz
  exact hs (ball_subset_ball (min_le_right B.radius r) hz)

theorem BandDisc.exterior_jump_limit {P : Parameters} {C : Curve P} (δ : ℝ) (D : Lenses)
    {I : Fin 9} (hI : I = 0 ∨ I = 6 ∨ I = 8) {x : ℝ} {X : PrimitiveDisc C I x}
    (B : BandDisc X (exteriorLenses D I)) (hneg : ∀ z ∈ ball (x : ℂ) B.radius, rowGermExponent X z < 0)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ball (x : ℂ) B.radius \ marked C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) → ∀ o z, z ∈ K → z.im ≠ 0 →
      ‖germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z-
        monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I z‖ ≤ ε := by
  obtain ⟨c,hc,A,hA,hbound⟩ := B.row_germ_bound hK (fun z hz => (hKU hz).1)
    (fun z hz => hneg z (hKU hz).1)
  have he := exponential_eventually_small hc hε (A := 4*A)
  filter_upwards [he] with j hj
  intro t ht k hk o z hz him
  rw [B.exterior_error_eq D hI j t k o ht (hKU hz).1]
  have hr := germOuter_ratio_norm C j X.upperG X.lowerG z 0 2
    (germRawRow (Beta.tuple P j o) t (exteriorRight I) X.root z)
  calc
    _ ≤ 4*‖germOuter C j X.lowerG z 0 0*germRawRow (Beta.tuple P j o) t (exteriorRight I) X.root z*
        (germOuter C j X.upperG z 2 2)⁻¹‖ := Seams.norm_single_le _ _ _
    _ ≤ 4*(A*Real.exp (-c*j)) := by rw [hr]; exact mul_le_mul_of_nonneg_left (hbound j t ht (exteriorRight I) o z hz) (by norm_num)
    _ ≤ ε := by nlinarith [hj]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
