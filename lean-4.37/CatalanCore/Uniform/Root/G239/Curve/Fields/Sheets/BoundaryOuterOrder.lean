module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryInfinityValues

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryReality

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_all_real_star_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (y : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca)
    (hfour : (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I=4) (k : Fin 4) :
    star (boundaryValue (y k) x)=boundaryValue (y k) x := by
  have hi := Marked.boundary_all_real_of_count_four_core h y hra hrq hri I hx hx0 hxca hfour k
  apply Complex.ext <;> simp [hi]

theorem boundary_outer_order_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (i j : Fin 4)
    (hij : (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i <
      (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) j) :
    (∀ x ∈ e.interval 0, (boundaryValue (y j) x).re < (boundaryValue (y i) x).re) ∧
    (∀ x ∈ e.interval 8, (boundaryValue (y i) x).re < (boundaryValue (y j) x).re) := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have hweighted := boundary_weighted_order_infinity_core h hra hrq hri hinfty i j hij
  have hzero0 : ∀ x ∈ e.interval 0, x ≠ 0 := by intro x hx; change x<e.uL at hx; linarith
  have hzero8 : ∀ x ∈ e.interval 8, x ≠ 0 := by intro x hx; change e.m₂<x at hx; linarith
  have hnode0 : ∀ x ∈ e.interval 0, x ≠ d.ca := fun x hx =>
    four_root_interval_away_node h 0 hx (by decide)
  have hnode8 : ∀ x ∈ e.interval 8, x ≠ d.ca := fun x hx =>
    four_root_interval_away_node h 8 hx (by decide)
  have hr0 (x : ℝ) (hx : x ∈ e.interval 0) (k : Fin 4) : (boundaryValue (y k) x).im=0 := by
    have he := boundary_all_real_star_core h y hra hrq hri 0 hx (hzero0 x hx) (hnode0 x hx) (by decide) k
    have hi := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at hi
    linarith
  have hr8 (x : ℝ) (hx : x ∈ e.interval 8) (k : Fin 4) : (boundaryValue (y k) x).im=0 := by
    have he := boundary_all_real_star_core h y hra hrq hri 8 hx (hzero8 x hx) (hnode8 x hx) (by decide) k
    have hi := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at hi
    linarith
  constructor
  · have he := hweighted.filter_mono (IsOrderBornology.atBot_le_cobounded : atBot ≤ cobounded ℝ)
    obtain ⟨s,hs,hsorder⟩ := ((eventually_lt_atBot e.uL).and he).exists
    have hsneg : s < 0 := by linarith
    have horder : (boundaryValue (y j) s).re < (boundaryValue (y i) s).re := by
      nlinarith
    exact Marked.boundary_order_propagates h 0 isPreconnected_Iio (fun _ hx => hx) hzero0 hnode0
      y hra hrq hri j i hs (hr0 s hs j) (hr0 s hs i) horder
  · have he := hweighted.filter_mono (IsOrderBornology.atTop_le_cobounded : atTop ≤ cobounded ℝ)
    obtain ⟨s,hs,hsorder⟩ := ((eventually_gt_atTop e.m₂).and he).exists
    have hspos : 0 < s := by linarith
    have horder : (boundaryValue (y i) s).re < (boundaryValue (y j) s).re := by
      nlinarith
    exact Marked.boundary_order_propagates h 8 isPreconnected_Ioi (fun _ hx => hx) hzero8 hnode8
      y hra hrq hri i j hs (hr8 s hs i) (hr8 s hs j) horder

theorem boundary_outer_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (i j : Fin 4)
    (hij : (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) i <
      (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) j) :
    (∀ x ∈ e.interval 0, (boundaryValue (y j) x).re < (boundaryValue (y i) x).re) ∧
    (∀ x ∈ e.interval 8, (boundaryValue (y i) x).re < (boundaryValue (y j) x).re) :=
  boundary_outer_order_core h hy.analytic hy.quartic hy.injective hy.mark_infty i j hij

#print axioms boundary_outer_order

theorem boundary_outer_signed_order_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (I : Fin 9) (hI : I=0 ∨ I=8) (k : Fin 4) (hk : k=1 ∨ k=3)
    {x : ℝ} (hx : x ∈ e.interval I) :
    (if I=0 then (1 : ℝ) else -1)*(boundaryValue (y 2) x).re ≤
      (if I=0 then (1 : ℝ) else -1)*(boundaryValue (y 0) x).re ∧
    (if I=0 then (1 : ℝ) else -1)*(boundaryValue (y 0) x).re ≤
      (if I=0 then (1 : ℝ) else -1)*(boundaryValue (y k) x).re := by
  obtain ⟨hb1,hb1a,hb2,hh,ha1,hab⟩ := residue_orders h
  have h02 := boundary_outer_order_core h hra hrq hri hinfty 0 2 (by simpa using neg_lt_zero.mpr ha1)
  have hρ : (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k <
      (![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) 0 := by
    rcases hk with rfl|rfl <;> simpa using neg_lt_neg hab
  have hk0 := boundary_outer_order_core h hra hrq hri hinfty k 0 hρ
  rcases hI with rfl|rfl
  · simpa only [ite_true,one_mul] using And.intro (h02.1 x hx).le (hk0.1 x hx).le
  · have h20 := h02.2 x hx
    have h0k := hk0.2 x hx
    norm_num only [Fin.reduceEq,ite_false,neg_one_mul]
    exact ⟨by linarith,by linarith⟩

theorem boundary_outer_signed_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) (hI : I=0 ∨ I=8) (k : Fin 4) (hk : k=1 ∨ k=3)
    {x : ℝ} (hx : x ∈ e.interval I) :
    (if I=0 then (1 : ℝ) else -1)*(boundaryValue (y 2) x).re ≤
      (if I=0 then (1 : ℝ) else -1)*(boundaryValue (y 0) x).re ∧
    (if I=0 then (1 : ℝ) else -1)*(boundaryValue (y 0) x).re ≤
      (if I=0 then (1 : ℝ) else -1)*(boundaryValue (y k) x).re :=
  boundary_outer_signed_order_core h hy.analytic hy.quartic hy.injective hy.mark_infty I hI k hk hx

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
