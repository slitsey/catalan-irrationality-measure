module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ZeroMatching.Endpoint
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SpectatorInterval
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RepeatedFiber
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem zeroMatching_negative_band {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k,AnalyticOnNhd ℂ (r k) {z:ℂ | 0<z.im})
    (hrq : ∀ k z,0<z.im → d.G (r k z) z=0)
    (hri : ∀ z,0<z.im → z≠d.w → Function.Injective (fun k => r k z))
    (horder : ∀ x∈e.interval 2,(boundaryValue (r 2) x).re<(boundaryValue (r 3) x).re ∧
      (boundaryValue (r 3) x).re<(boundaryValue (r 1) x).re ∧
      (boundaryValue (r 1) x).re<(boundaryValue (r 0) x).re) :
    (∀ x∈Ioo e.cb (0:ℝ),star (boundaryValue (r 0) x)=boundaryValue (r 1) x) ∧
    (∀ x∈Ioo e.cb (0:ℝ),(boundaryValue (r 2) x).re<(boundaryValue (r 3) x).re) := by
  obtain ⟨v,y,hv,hpair,hy,hdy,h23⟩:=zeroMatching_cb_limits h r hra hrq hri horder
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have h0 : ∀ x∈Ioo e.cb (0:ℝ),x≠0 := fun x hx => ne_of_lt hx.2
  have hca : ∀ x∈Ioo e.cb (0:ℝ),x≠d.ca := by
    intro x hx he; have hh:=h.ca_between.1; rw [he] at hx; linarith [hx.2]
  have hJI : Ioo e.cb (0:ℝ) ⊆ e.interval 3 := by
    intro x hx; exact ⟨hx.1,hx.2.trans ho3⟩
  have hcb : e.cb∈closure (Ioo e.cb (0:ℝ)) := by
    rw [closure_Ioo ho2.ne]; exact ⟨le_rfl,ho2.le⟩
  have hreal (k : Fin 4) (hk0 : k≠0) (hk1 : k≠1) :
      ∀ x∈Ioo e.cb (0:ℝ),(boundaryValue (r k) x).im=0 := by
    have hne : v k≠(y:ℂ) := by intro he; exact ((hpair k).mp he).elim hk0 hk1
    have hsp:=simple_end_other_roots_simple h e.cb (by simp) y hy hdy hne (hv k).1
    exact simple_real_limit_real_on_interval h 3 isPreconnected_Ioo hJI h0 hca hcb
      (hra k) (hrq k) (hv k).2.2 (hv k).1 hsp (hv k).2.1
  have hconj (x : ℝ) (hx : x∈Ioo e.cb (0:ℝ)) :
      star (boundaryValue (r 0) x)=boundaryValue (r 1) x := by
    have hi:=boundaryValue_injective_core h r hra hrq hri 3 (hJI hx) (h0 x hx) (hca x hx)
    have hcount : Set.ncard {i:Fin 4 | (boundaryValue (r i) x).im=0}=2 := by
      simpa using boundary_real_index_count h r hra hrq hri 3 (hJI hx) (h0 x hx) (hca x hx)
    have hn:=nonreal_of_two_real_indices (fun i => boundaryValue (r i) x) hcount 2 3 (by decide)
      (hreal 2 (by decide) (by decide) x hx) (hreal 3 (by decide) (by decide) x hx) 0 (by decide) (by decide)
    have hh:=conjugation_of_one_nonreal_pair (fun i => boundaryValue (r i) x) hi
      (fun i => by obtain ⟨j,hj,_⟩:=boundary_conjugate_index_core h r hra hrq hri 3 (hJI hx) (h0 x hx) (hca x hx) i; exact ⟨j,hj⟩)
      0 1 (by decide) hn (fun i hi0 hi1 => hreal i hi0 hi1 x hx) 0
    simpa using hh
  haveI : NeBot (𝓝[Ioo e.cb (0:ℝ)] e.cb) := left_nhdsWithin_Ioo_neBot ho2
  have hb (i:Fin 4) : Tendsto (fun x:ℝ => boundaryValue (r i) x)
      (𝓝[Ioo e.cb (0:ℝ)] e.cb) (𝓝 (v i)) := by
    have hl : Tendsto (fun z:ℂ => (1:ℂ)*r i z)
        (𝓝[{z:ℂ | 0<z.im}] (e.cb:ℂ)) (𝓝 (v i)) := by simpa only [one_mul] using (hv i).2.2
    simpa only [one_mul] using boundary_profile_limit hl
      (fun x hx => exists_upper_boundary_germ h 3 (hJI hx) (h0 x hx) (r i) (hra i) (hrq i))
      (fun _ _ => continuousAt_const)
  have hevent : ∀ᶠ x in 𝓝[Ioo e.cb (0:ℝ)] e.cb,
      (boundaryValue (r 2) x).re<(boundaryValue (r 3) x).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hb 2)).eventually_lt
      (Complex.continuous_re.continuousAt.tendsto.comp (hb 3)) h23
  obtain ⟨x,hx,hxo⟩:=((show ∀ᶠ x in 𝓝[Ioo e.cb (0:ℝ)] e.cb,x∈Ioo e.cb (0:ℝ) from self_mem_nhdsWithin).and hevent).exists
  exact ⟨hconj,boundary_order_propagates h 3 isPreconnected_Ioo hJI h0 hca r hra hrq hri 2 3 hx
    (hreal 2 (by decide) (by decide) x hx) (hreal 3 (by decide) (by decide) x hx) hxo⟩

#print axioms zeroMatching_negative_band
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
