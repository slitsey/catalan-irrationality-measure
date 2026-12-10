module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhaseData
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Gauges
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.JoukowskiPrimitive
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Neighborhood
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric Bornology CatalanMeasure.Parametric

structure CurveData {P : Parameters} (C : Curve P) (D : Lenses) where
  U : Set ℂ
  open_set : IsOpen U
  center : (-1 : ℂ) ∈ U
  in_left : U ⊆ D.left
  bounded : IsBounded U
  negative_re : ∀ z ∈ U, z.re < 0
  marked_unique : ∀ z ∈ U, z ∈ marked C → z = -1
  no_other_openings : Disjoint U (closure D.rowRight ∪ closure D.column)
  A : ℂ → ℂ
  B : ℂ → ℂ
  H : ℂ → ℂ
  f : ℂ → ℂ
  S₀ : ℂ → ℂ
  S₁ : ℂ → ℂ
  S₃ : ℂ → ℂ
  analytic : ∀ z ∈ U, AnalyticAt ℂ A z ∧ AnalyticAt ℂ H z ∧ AnalyticAt ℂ f z ∧
    AnalyticAt ℂ S₀ z ∧ AnalyticAt ℂ S₁ z ∧ AnalyticAt ℂ S₃ z
  regular_derivative : ∀ z ∈ U, HasDerivAt A (regularCorrection P z) z
  coefficient_ne : ∀ z ∈ U, H z ≠ 0
  coefficient_reflection : ∀ z ∈ U, H (star z) = star (H z)
  coefficient_center : (H (-1)).im = 0 ∧ 0 < (H (-1)).re
  primitive : ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1) ∧ B (-1) = 0
  coordinate : f (-1) = 0 ∧ deriv f (-1) ≠ 0
  upper : ∀ z ∈ U, 0 < z.im → HasDerivAt B (1 / Beta.sq z) z ∧ 0 < (f z).im ∧
    4 * f z ^ (1 / 2 : ℂ) = 4 * phaseRoot H z ∧
    4 * phaseRoot H z = C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * B z - A z ∧
    S₀ z = C.g 0 z + C.g 2 z - (P.g0 / P.n0 : ℝ) * B z ∧
    S₁ z = C.g 1 z + (P.g0 / P.n0 : ℝ) * B z ∧ S₃ z = C.g 3 z ∧
    Beta.z₂ z = -Complex.exp (B z)

private theorem analytic_germ_event {g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x) :
    ∀ᶠ z in 𝓝 x, AnalyticAt ℂ g z := by
  obtain ⟨r, hr, hball⟩ := hg.exists_ball_analyticOnNhd
  exact Filter.mem_of_superset (ball_mem_nhds x hr) hball

/-- All phase and gauge germs can be chosen on one fixed geometric hard-edge neighborhood. -/
theorem curve_data {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses) (hD : D.Adapted C δ) :
    Nonempty (CurveData C D) := by
  obtain ⟨A, B, H, f, hA, hBc, hB0, hH, hHi, hHr, hreflect, hf, hf0, hdf, hAd, hphase⟩ := curve_phase_data_full C
  have hBd := hphase.mono fun z hz him => (hz him).1
  obtain ⟨S₀, S₁, S₃, hS₀, hS₁, hS₃, hgauge⟩ := curve_analytic_gauges C B hBc hBd
  have hexp := exp_root_primitive hBc hB0 hBd
  have hH0 : H (-1) ≠ 0 := by intro he; simpa [he] using hHr
  have hre : ∀ᶠ z : ℂ in 𝓝 (-1), z.re < 0 :=
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have hnear : ∀ᶠ z : ℂ in 𝓝 (-1),
      (AnalyticAt ℂ A z ∧ AnalyticAt ℂ H z ∧ AnalyticAt ℂ f z ∧
        AnalyticAt ℂ S₀ z ∧ AnalyticAt ℂ S₁ z ∧ AnalyticAt ℂ S₃ z) ∧
      (H z ≠ 0 ∧ H (star z) = star (H z)) ∧ z.re < 0 ∧
      (0 < z.im → HasDerivAt B (1 / Beta.sq z) z ∧ 0 < (f z).im ∧
        4 * f z ^ (1 / 2 : ℂ) = 4 * phaseRoot H z ∧
        4 * phaseRoot H z = C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * B z - A z ∧
        S₀ z = C.g 0 z + C.g 2 z - (P.g0 / P.n0 : ℝ) * B z ∧
        S₁ z = C.g 1 z + (P.g0 / P.n0 : ℝ) * B z ∧ S₃ z = C.g 3 z ∧
        Beta.z₂ z = -Complex.exp (B z)) := by
    filter_upwards [analytic_germ_event hA, analytic_germ_event hH, analytic_germ_event hf,
      analytic_germ_event hS₀, analytic_germ_event hS₁, analytic_germ_event hS₃,
      hH.continuousAt.eventually_ne hH0, hreflect, hre, hphase, hgauge, hexp] with z ha hh hff hs0 hs1 hs3 hn hsym hr hp hg he
    refine ⟨⟨ha, hh, hff, hs0, hs1, hs3⟩, ⟨hn, hsym⟩, hr, ?_⟩
    intro him
    have hroot : 4 * phaseRoot H z = (z + 1) ^ (1 / 2 : ℂ) * H z := by dsimp [phaseRoot]; ring
    exact ⟨(hp him).1, (hp him).2.1, (hp him).2.2.1.trans hroot.symm,
      hroot.trans (hp him).2.2.2, (hg him).1, (hg him).2.1, (hg him).2.2, he him⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hnear.and hAd)
  obtain ⟨V, hV, heV, hVl, hVb, hVm, hVd⟩ := chart_neighborhood hD
  refine ⟨{
    U := V ∩ ball (-1) r
    open_set := hV.inter isOpen_ball
    center := ⟨heV, mem_ball_self hr⟩
    in_left := fun z hz => hVl hz.1
    bounded := hVb.subset inter_subset_left
    negative_re := fun z hz => (hball hz.2).1.2.2.1
    marked_unique := fun z hz hm => hVm z hz.1 hm
    no_other_openings := Set.disjoint_left.mpr fun z hz => Set.disjoint_left.mp hVd hz.1
    A := A
    B := B
    H := H
    f := f
    S₀ := S₀
    S₁ := S₁
    S₃ := S₃
    analytic := fun z hz => (hball hz.2).1.1
    regular_derivative := fun z hz => (hball hz.2).2
    coefficient_ne := fun z hz => (hball hz.2).1.2.1.1
    coefficient_reflection := fun z hz => (hball hz.2).1.2.1.2
    coefficient_center := ⟨hHi, hHr⟩
    primitive := ⟨hBc, hB0⟩
    coordinate := ⟨hf0, hdf⟩
    upper := fun z hz => (hball hz.2).1.2.2.2
  }⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

