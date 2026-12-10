module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRealAnalytic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_conjugation_near_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca)
    (hnear : ∀ᶠ u : ℝ in 𝓝 x, u ∈ e.interval I) (i j : Fin 4)
    (hpair : star (boundaryValue (y i) x) = boundaryValue (y j) x) :
    ∀ᶠ u : ℝ in 𝓝 x, star (boundaryValue (y i) u) = boundaryValue (y j) u := by
  have hc (k : Fin 4) : ContinuousAt (boundaryValue (y k)) x :=
    (boundary_analytic_on_interval_core h hra hrq hri I k x ⟨hx,hx0⟩).continuousAt
  have hstar : ContinuousAt (fun u => star (boundaryValue (y i) u)) x := by
    simpa only [Function.comp_def] using continuous_star.continuousAt.comp (hc i)
  have hinj := boundaryValue_injective_core h y hra hrq hri I hx hx0 hxca
  have havoid : ∀ᶠ u : ℝ in 𝓝 x, ∀ k : Fin 4, k ≠ j →
      star (boundaryValue (y i) u) ≠ boundaryValue (y k) u := by
    apply eventually_all.mpr
    intro k
    by_cases hkj : k=j
    · exact Eventually.of_forall (fun _ hk => False.elim (hk hkj))
    · have hn : star (boundaryValue (y i) x) ≠ boundaryValue (y k) x := by
        rw [hpair]
        exact hinj.ne (Ne.symm hkj)
      filter_upwards [(hstar.ne_iff_eventually_ne (hc k)).mp hn] with u hu
      exact fun _ => hu
  filter_upwards [hnear,eventually_ne_nhds hx0,eventually_ne_nhds hxca,havoid] with u hu hu0 huca hav
  obtain ⟨k,hk,_⟩ := boundary_conjugate_index_core h y hra hrq hri I hu hu0 huca i
  by_cases hkj : k=j
  · simpa only [hkj] using hk
  · exact False.elim (hav k hkj hk)

theorem boundary_conjugation_near {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca)
    (hnear : ∀ᶠ u : ℝ in 𝓝 x, u ∈ e.interval I) (i j : Fin 4)
    (hpair : star (boundaryValue (y i) x) = boundaryValue (y j) x) :
    ∀ᶠ u : ℝ in 𝓝 x, star (boundaryValue (y i) u) = boundaryValue (y j) u :=
  boundary_conjugation_near_core h hy.analytic hy.quartic hy.injective I hx hx0 hxca hnear i j hpair

theorem boundary_pair_on_connected_interval_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hra : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z)) (I : Fin 9)
    {S : Set ℝ} (hS : IsOpen S) (hconn : IsPreconnected S)
    (hsub : S ⊆ e.interval I ∩ {u : ℝ | u ≠ 0}) (i j : Fin 4) {x : ℝ}
    (hx : x ∈ S) (hxca : x ≠ d.ca)
    (hpair : star (boundaryValue (y i) x) = boundaryValue (y j) x) :
    ∀ u ∈ S, star (boundaryValue (y i) u) = boundaryValue (y j) u := by
  apply boundary_conjugation_propagates_core h hra hrq hri I hconn hsub i j hx
  apply boundary_conjugation_near_core h hra hrq hri I (hsub hx).1 (hsub hx).2 hxca _ i j hpair
  filter_upwards [hS.mem_nhds hx] with u hu
  exact (hsub hu).1

theorem boundary_pair_on_connected_interval {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) (I : Fin 9)
    {S : Set ℝ} (hS : IsOpen S) (hconn : IsPreconnected S)
    (hsub : S ⊆ e.interval I ∩ {u : ℝ | u ≠ 0}) (i j : Fin 4) {x : ℝ}
    (hx : x ∈ S) (hxca : x ≠ d.ca)
    (hpair : star (boundaryValue (y i) x) = boundaryValue (y j) x) :
    ∀ u ∈ S, star (boundaryValue (y i) u) = boundaryValue (y j) u :=
  boundary_pair_on_connected_interval_core h hy.analytic hy.quartic hy.injective I hS hconn hsub i j hx hxca hpair

#print axioms boundary_conjugation_near
#print axioms boundary_pair_on_connected_interval

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

