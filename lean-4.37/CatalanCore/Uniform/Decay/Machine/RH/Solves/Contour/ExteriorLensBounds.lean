module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LensBounds
@[expose] public section
set_option autoImplicit false
open Filter Topology Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem left_gap_lens_bound {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ C.interval 0) :
    ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ o : Offset P, ∀ x ∈ K, (x : ℂ) ∉ D.left →
      ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 0 x))*Beta.z₂ x^(2*(Beta.tuple P j o).g)‖ ≤ A := by
  let L : Set ℝ := K ∩ (fun x : ℝ => (x : ℂ)) ⁻¹' D.leftᶜ
  have hL : IsCompact L := hK.inter_right (hD.open_left.isClosed_compl.preimage Complex.continuous_ofReal)
  have hLc := hL.image Complex.continuous_ofReal
  have hU : (fun x : ℝ => (x : ℂ)) '' L ⊆ {z : ℂ | 0 ≤ z.im} := by rintro z ⟨x,hx,rfl⟩; simp
  obtain ⟨xL,hLu,htrace,hnegative,hclosed⟩ := hD.left_trace
  have hneg : ∀ z ∈ (fun x : ℝ => (x : ℂ)) '' L, C.lensPhase z < 0 := by
    rintro z ⟨x,hx,rfl⟩
    have hxray : x < C.uL := hKI hx.1
    have hxcb : x < C.cb := lt_trans hxray (lt_trans C.order.1 C.order.2.1)
    have hxL : x ≤ xL := by
      by_contra hn
      exact hx.2 ((htrace x).mpr ⟨lt_of_not_ge hn,hxcb⟩)
    exact lt_trans (hnegative x hxL) (by norm_num)
  obtain ⟨c,hc,A,hA,hb⟩ := first_lens_negative_bound hP C hLc hU hneg
  refine ⟨A,hA,?_⟩
  intro j o x hx hxl
  have h := hb j o x ⟨x,⟨hx,hxl⟩,rfl⟩
  apply h.trans
  have he : Real.exp (-c*j) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg j))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he hA.le

theorem right_gap_lens_bound {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (K : Set ℝ) (hK : IsCompact K) (hKI : ∀ x ∈ K, 1 < x) :
    ∃ A > (0 : ℝ), ∀ j : ℕ, ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) → ∀ o : Offset P,
      ∀ x ∈ K, (x : ℂ) ∉ D.right →
      ‖k*(Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 0 x))*Beta.z₂ x^(2*(Beta.tuple P j o).g))‖ ≤ A := by
  let L : Set ℝ := K ∩ (fun x : ℝ => (x : ℂ)) ⁻¹' D.rightᶜ
  have hL : IsCompact L := hK.inter_right (hD.open_right.isClosed_compl.preimage Complex.continuous_ofReal)
  have hLc := hL.image Complex.continuous_ofReal
  have hU : (fun x : ℝ => (x : ℂ)) '' L ⊆ {z : ℂ | 0 ≤ z.im} := by rintro z ⟨x,hx,rfl⟩; simp
  have hphase : ∀ z ∈ (fun x : ℝ => (x : ℂ)) '' L, C.lensPhase z ≤ δ/(2*P.n0) := by
    rintro z ⟨x,hx,rfl⟩
    exact (hD.positive_exterior x (hKI x hx.1) hx.2).le
  obtain ⟨A,hA,hb⟩ := first_lens_suppressed_bound hP C hδ hLc hU hphase
  refine ⟨A,hA,?_⟩
  intro j k hk o x hx hxr
  have h := hb j k hk o x ⟨x,⟨hx,hxr⟩,rfl⟩
  apply h.trans
  have he : Real.exp (-(δ/2)*j) ≤ 1 := Real.exp_le_one_iff.mpr (by have hj := Nat.cast_nonneg (α := ℝ) j; nlinarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he hA.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

