module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointGerms
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryFiniteSwaps

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_s2_trace_limit {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    {L : Fin 4 → ℂ}
    (hL : ∀ k, Tendsto (y k) (𝓝[{z : ℂ | 0 < z.im}] (e.s₂ : ℂ)) (𝓝 (L k)))
    (k : Fin 4) : Tendsto (boundaryValue (y k)) (𝓝[e.interval 5] e.s₂) (𝓝 (L k)) := by
  have ht := boundary_profile_limit (A := fun _ => 1) (S := e.interval 5)
    (by simpa using hL k)
    (fun x hx => exists_upper_boundary_germ h 5 hx (one_left_ordinary h hx).1
      (y k) (hy.analytic k) (hy.quartic k))
    (fun _ _ => continuousAt_const)
  simpa only [one_mul] using ht

theorem boundary_s2_limit_relations {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    {L : Fin 4 → ℂ}
    (hL : ∀ k, Tendsto (y k) (𝓝[{z : ℂ | 0 < z.im}] (e.s₂ : ℂ)) (𝓝 (L k))) :
    star (L 0)=L 1 ∧ (L 2).im=0 ∧ (L 3).im=0 := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  haveI : NeBot (𝓝[e.interval 5] e.s₂) := left_nhdsWithin_Ioo_neBot ho5
  have hrel (k : Fin 4) : star (L k)=L (Ends.sheet 5 k) := by
    apply tendsto_nhds_unique ((continuous_star.tendsto (L k)).comp (boundary_s2_trace_limit h hy hL k))
    apply (boundary_s2_trace_limit h hy hL (Ends.sheet 5 k)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (boundary_one_interval_swap h hy ht k).symm
  have h01 : star (L 0)=L 1 := by simpa [Ends.sheet] using hrel 0
  have h22 : star (L 2)=L 2 := by simpa [Ends.sheet,Equiv.swap_apply_def] using hrel 2
  have h33 : star (L 3)=L 3 := by simpa [Ends.sheet,Equiv.swap_apply_def] using hrel 3
  have him2 := congrArg Complex.im h22
  have him3 := congrArg Complex.im h33
  simp only [Complex.star_def,Complex.conj_im] at him2 him3
  exact ⟨h01,by linarith,by linarith⟩

theorem boundary_s2_limit_zero_nonreal {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    {L : Fin 4 → ℂ} (hroot : ∀ k, d.G (L k) e.s₂=0)
    (hL : ∀ k, Tendsto (y k) (𝓝[{z : ℂ | 0 < z.im}] (e.s₂ : ℂ)) (𝓝 (L k))) :
    (L 0).im ≠ 0 := by
  intro him0
  obtain ⟨h01,him2,him3⟩ := boundary_s2_limit_relations h hy hL
  have hreal : star (L 0)=L 0 := by apply Complex.ext <;> simp [him0]
  have he : L 0=L 1 := hreal.symm.trans h01
  have hf := quartic_limit_factorization h e.s₂ y hy.quartic hy.injective L hL
  have hsimple := simple_end_remaining_limits_simple h e.s₂ (by simp) L hroot hf he 2
    (by decide) (by decide)
  have hnear := simple_upper_limit_real_near d (hL 2) (hroot 2) hsimple him2 (hy.quartic 2)
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  haveI : NeBot (𝓝[e.interval 4] e.s₂) := right_nhdsWithin_Ioo_neBot ho4
  have hmem : ∀ᶠ t : ℝ in 𝓝[e.interval 4] e.s₂, t ∈ e.interval 4 := self_mem_nhdsWithin
  have hca : ∀ᶠ t : ℝ in 𝓝[e.interval 4] e.s₂, t ≠ d.ca :=
    (eventually_ne_nhds (ne_of_gt h.ca_between.2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,htca,htreal⟩ := (hmem.and (hca.and (hnear.filter_mono nhdsWithin_le_nhds))).exists
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans ho3 ht.1)
  have hc := boundary_real_indices_count h hy 4 ht ht0 htca
  have hpos : 0 < Set.ncard {i : Fin 4 | (boundaryValue (y i) t).im=0} :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨2,htreal⟩
  change Set.ncard {i : Fin 4 | (boundaryValue (y i) t).im=0}=0 at hc
  omega

#print axioms boundary_s2_limit_zero_nonreal

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
