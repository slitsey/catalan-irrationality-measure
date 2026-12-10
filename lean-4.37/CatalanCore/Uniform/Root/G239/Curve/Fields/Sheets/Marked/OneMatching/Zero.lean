module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryProfilePair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.ResidueOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryFour
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointGerms
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryCounting

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_zero_profiles {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (h0 : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ))
      (𝓝 ((![-a3 P,-a3 P,0,-b1 P] : Fin 4 → ℝ) k : ℂ))) (k : Fin 4) :
    Tendsto (fun x : ℝ => (x : ℂ)*boundaryValue (r k) x)
      (𝓝[e.interval 3 ∩ {x : ℝ | x ≠ 0}] (0 : ℝ))
      (𝓝 ((![-a3 P,-a3 P,0,-b1 P] : Fin 4 → ℝ) k : ℂ)) := by
  apply boundary_profile_limit (r := r k) (A := fun z => z) (p := 0)
  · simpa only [Complex.ofReal_zero] using h0 k
  · intro x hx
    exact exists_upper_boundary_germ h 3 hx.1 hx.2 (r k) (hra k) (hrq k)
  · exact fun _ _ => continuousAt_id

theorem oneMatching_zero_pair_near {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (h0 : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ))
      (𝓝 ((![-a3 P,-a3 P,0,-b1 P] : Fin 4 → ℝ) k : ℂ))) :
    ∀ᶠ x : ℝ in 𝓝[e.interval 3 ∩ {x : ℝ | x ≠ 0}] 0,
      ∀ k, star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x := by
  obtain ⟨hb,hba,_,_,_,_⟩ := residue_orders h
  have ha : -a3 P ≠ (0 : ℝ) := by intro he; linarith
  have hc : -a3 P ≠ -b1 P := by intro he; linarith
  have hbc : (0 : ℝ) ≠ -b1 P := by intro he; linarith
  have hca (x : ℝ) (hx : x ∈ e.interval 3) : x ≠ d.ca := by
    intro he
    have hi := node_in_interval_four e d.ca h.ca_between 3 (he ▸ hx)
    norm_num at hi
  apply profiles_pair_eventually (fun x => x) (fun k x => boundaryValue (r k) x)
    (-a3 P) 0 (-b1 P) ha hc hbc (oneMatching_zero_profiles h r hra hrq h0)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro i
    exact (boundary_conjugate_index_core h r hra hrq hri 3 hx.1 hx.2 (hca x hx.1) i).exists
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact boundary_real_index_count h r hra hrq hri 3 hx.1 hx.2 (hca x hx.1)

theorem pair_propagates_from_within_eventual {r s : ℂ → ℂ} {S : Set ℝ} {a : ℝ}
    (hS : IsOpen S) (hconn : IsPreconnected S)
    (hr : ∀ x ∈ S, HasUpperGerm r x) (hs : ∀ x ∈ S, HasUpperGerm s x)
    (hne : NeBot (𝓝[S] a))
    (he : ∀ᶠ x : ℝ in 𝓝[S] a, star (boundaryValue r x)=boundaryValue s x) :
    ∀ x ∈ S, star (boundaryValue r x)=boundaryValue s x := by
  haveI := hne
  have he' := eventually_nhdsWithin_iff.mp he
  obtain ⟨U,hUP,hU,haU⟩ := _root_.eventually_nhds_iff.mp he'
  have hu : ∀ᶠ x : ℝ in 𝓝[S] a, x ∈ U :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hU.mem_nhds haU)
  have hm : ∀ᶠ x : ℝ in 𝓝[S] a, x ∈ S := self_mem_nhdsWithin
  obtain ⟨x,hxS,hxU⟩ := (hm.and hu).exists
  have hnear : ∀ᶠ t : ℝ in 𝓝 x, star (boundaryValue r t)=boundaryValue s t := by
    filter_upwards [hU.mem_nhds hxU,hS.mem_nhds hxS] with t htU htS
    exact hUP t htU htS
  exact boundary_pair_propagates_with_germs hr hs hconn hxS hnear

theorem oneMatching_zero_positive_pair {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (h0 : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ))
      (𝓝 ((![-a3 P,-a3 P,0,-b1 P] : Fin 4 → ℝ) k : ℂ))) :
    ∀ x ∈ Ioo 0 e.s₁, ∀ k,
      star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have hsub : Ioo 0 e.s₁ ⊆ e.interval 3 ∩ {x : ℝ | x ≠ 0} := by
    intro x hx
    exact ⟨⟨lt_trans ho2 hx.1,hx.2⟩,ne_of_gt hx.1⟩
  have hg (k : Fin 4) (x : ℝ) (hx : x ∈ Ioo 0 e.s₁) : HasUpperGerm (r k) x :=
    exists_upper_boundary_germ h 3 (hsub hx).1 (hsub hx).2 (r k) (hra k) (hrq k)
  intro x hx k
  apply pair_propagates_from_within_eventual isOpen_Ioo isPreconnected_Ioo
    (hg k) (hg ((Equiv.swap (0 : Fin 4) 1) k)) (left_nhdsWithin_Ioo_neBot ho3) _ x hx
  have hn := Filter.Eventually.filter_mono (nhdsWithin_mono 0 hsub)
    (oneMatching_zero_pair_near h r hra hrq hri h0)
  filter_upwards [hn] with t ht
  exact ht k

#print axioms oneMatching_zero_pair_near
#print axioms oneMatching_zero_positive_pair

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
