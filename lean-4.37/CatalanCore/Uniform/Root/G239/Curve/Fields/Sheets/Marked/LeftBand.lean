module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LeftEndpoint
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SpectatorInterval
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryCounting
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LimitOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OrderFromLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem left_band_sorted_with_beta_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ x < e.uL, StrictMono (fun i => (boundaryValue (r (σ i)) x).re)) ∧
      (∀ x ∈ e.interval 1, ∀ i,
        star (boundaryValue (r (σ i)) x)=boundaryValue (r (σ (Equiv.swap 0 1 i))) x) ∧
      (∀ x ∈ e.interval 1, (boundaryValue (r (σ 2)) x).re < (boundaryValue (r (σ 3)) x).re) := by
  obtain ⟨σ,v,y,hs,hv,hpair,hy,hdy⟩ := left_endpoint_sorted_pair h r hra hrq hri
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have h0 : ∀ x ∈ Set.Ioo e.uL (-1), x ≠ 0 := by
    intro x hx he; change e.uL < x ∧ x < -1 at hx; rw [he] at hx; linarith [hx.2]
  have hca : ∀ x ∈ Set.Ioo e.uL (-1), x ≠ d.ca := by
    intro x hx he; change e.uL < x ∧ x < -1 at hx; rw [he] at hx
    have ha := h.ca_between.1; linarith [hx.2]
  have hreal (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
      ∀ x ∈ e.interval 1, (boundaryValue (r (σ k)) x).im=0 := by
    have hne : v k ≠ (y : ℂ) := by intro he; have hh := (hpair k).mp he; omega
    have hsp := simple_end_other_roots_simple h e.uL (by simp) y hy hdy hne (hv k).1
    exact simple_real_limit_real_on_interval h 1 isPreconnected_Ioo
      (by intro x hx; exact hx) h0 hca
      (by rw [closure_Ioo ho0.ne]; exact ⟨le_rfl,ho0.le⟩)
      (hra (σ k)) (hrq (σ k)) (hv k).2.2 (hv k).1 hsp (hv k).2.1
  let R : Fin 4 → ℂ → ℂ := fun k => r (σ k)
  have hRa : ∀ k, AnalyticOnNhd ℂ (R k) {z | 0 < z.im} := fun k => hra (σ k)
  have hRq : ∀ k z, 0 < z.im → d.G (R k z) z=0 := fun k => hrq (σ k)
  have hRi : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => R k z) :=
    fun z hz hw => (hri z hz hw).comp σ.injective
  have hsp (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : d.Gy (v k) e.uL ≠ 0 := by
    have hne : v k ≠ (y : ℂ) := by intro he; have hh := (hpair k).mp he; omega
    exact simple_end_other_roots_simple h e.uL (by simp) y hy hdy hne (hv k).1
  have hne : v 2 ≠ v 3 := upper_simple_limits_ne h r hrq hri (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (hv 2).2.2 (hv 3).2.2 (hv 2).1 (hsp 2 (by decide) (by decide))
  have hle : (v 2).re ≤ (v 3).re := by
    apply boundary_order_limits_le h 0 (J := Set.Iio e.uL) (by intro x hx; exact hx)
      (by intro x hx he; change x < e.uL at hx; rw [he] at hx; linarith)
      (by simp) (r (σ 2)) (r (σ 3)) (hra _) (hra _) (hrq _) (hrq _) (hv 2).2.2 (hv 3).2.2
    intro x hx
    exact (hs x hx (show (2 : Fin 4) < 3 by decide)).le
  have hlt : (v 2).re < (v 3).re := lt_of_le_of_ne hle (by
    intro he
    apply hne
    apply Complex.ext he
    rw [(hv 2).2.1,(hv 3).2.1])
  have hbeta : ∀ x ∈ e.interval 1, (boundaryValue (r (σ 2)) x).re < (boundaryValue (r (σ 3)) x).re :=
    boundary_order_from_simple_limits h 1 isPreconnected_Ioo
      (by intro x hx; exact hx) h0 hca
      (by rw [closure_Ioo ho0.ne]; exact ⟨le_rfl,ho0.le⟩)
      r hra hrq hri (σ 2) (σ 3) (hv 2).2.2 (hv 3).2.2 (hv 2).1 (hv 3).1
      (hsp 2 (by decide) (by decide)) (hsp 3 (by decide) (by decide)) (hv 2).2.1 (hv 3).2.1 hlt
  refine ⟨σ,hs,?_,hbeta⟩
  intro x hx
  have hi := boundaryValue_injective_core h R hRa hRq hRi 1 hx (h0 x hx) (hca x hx)
  have hcount : Set.ncard {i : Fin 4 | (boundaryValue (R i) x).im=0}=2 := by
    simpa using boundary_real_index_count h R hRa hRq hRi 1 hx (h0 x hx) (hca x hx)
  have hn := nonreal_of_two_real_indices (fun i => boundaryValue (R i) x) hcount 2 3
    (by decide) (hreal 2 (by decide) (by decide) x hx) (hreal 3 (by decide) (by decide) x hx)
    0 (by decide) (by decide)
  apply conjugation_of_one_nonreal_pair (fun i => boundaryValue (R i) x) hi
    (fun i => by obtain ⟨j,hj,_⟩ := boundary_conjugate_index_core h R hRa hRq hRi 1 hx (h0 x hx) (hca x hx) i; exact ⟨j,hj⟩)
    0 1 (by decide) hn
  exact fun i hi0 hi1 => hreal i hi0 hi1 x hx

theorem left_band_sorted_conjugation {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ x < e.uL, StrictMono (fun i => (boundaryValue (r (σ i)) x).re)) ∧
      ∀ x ∈ e.interval 1, ∀ i,
        star (boundaryValue (r (σ i)) x)=boundaryValue (r (σ (Equiv.swap 0 1 i))) x := by
  obtain ⟨σ,hs,hc,_⟩ := left_band_sorted_with_beta_order h r hra hrq hri
  exact ⟨σ,hs,hc⟩

#print axioms left_band_sorted_with_beta_order

#print axioms left_band_sorted_conjugation
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
