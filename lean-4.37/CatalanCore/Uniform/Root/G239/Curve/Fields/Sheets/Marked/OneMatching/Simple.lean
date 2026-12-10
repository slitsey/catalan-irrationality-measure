module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Interlacing
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Repeated
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Multiplicity
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FinitePairProfile
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryNoRealPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_simple_one_values {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-a1 P,-beta P,0,-beta P] : Fin 4 → ℝ) k : ℂ)))
    (c : Fin 4 → ℂ)
    (hc : ∀ k, (finitePolePolynomial d true 1).IsRoot (c k) ∧
      Tendsto (fun z : ℂ => (z-1)*r k z) (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ)) (𝓝 (c k)))
    (hf : d.onePolynomial 1=C (2 : ℂ)*∏ k : Fin 4, (X-C (c k)))
    (hc0 : c 0=(a2 P : ℂ)/2) (hc1 : c 1=(a2 P : ℂ)/2) :
    c 2=0 ∧ c 3= -(b2 P : ℂ) := by
  classical
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  obtain ⟨hb1,hba,hb2,hh,ha1,hab⟩ := residue_orders h
  have hq : ((a2 P : ℂ)/2).re=(P.h0 : ℝ)/P.n0 := by simp [a2]; ring
  have hnot (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : c k ≠ (a2 P : ℂ)/2 := by
    intro hk
    exact three_equal_factors_false c hf h.local_one.2.2.1 0 1 k
      (by decide) hk0.symm hk1.symm hc0 hc1 hk
  have hvals (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : c k=0 ∨ c k= -(b2 P : ℂ) := by
    rcases finite_residue_values d true (hc k).1 with he|he|he
    · exact Or.inl he
    · exact (hnot k hk0 hk1 (by simpa using he)).elim
    · exact Or.inr (by simpa using he)
  have hne : c 2 ≠ c 3 := by
    intro he
    have hd := repeated_fiber_derivative (by norm_num : (2 : ℂ) ≠ 0) c hf 2 3 (by decide) he
    have hv := finite_multiple_residue_value h true (hc 2).1 (by simpa [finitePolePolynomial,finitePole] using hd)
    exact hnot 2 (by decide) (by decide) (by simpa using hv)
  rcases hvals 2 (by decide) (by decide) with h20|h2b
  · refine ⟨h20,?_⟩
    rcases hvals 3 (by decide) (by decide) with h30|h3b
    · exact (hne (h20.trans h30.symm)).elim
    · exact h3b
  · rcases hvals 3 (by decide) (by decide) with h30|h3b
    · have hL (k : Fin 4) := (hc k).2
      have hB (k : Fin 4) := oneMatching_one_right_profiles h r hra hrq c hL k
      have h23 : ∀ᶠ x : ℝ in 𝓝[e.interval 6] 1,
          (x-1)*(boundaryValue (r 2) x).re < (x-1)*(boundaryValue (r 3) x).re :=
        (hB 2).eventually_lt (hB 3) (by simp only [h2b,h30,Complex.neg_re,Complex.ofReal_re,Complex.zero_re]; linarith)
      have h30' : ∀ᶠ x : ℝ in 𝓝[e.interval 6] 1,
          (x-1)*(boundaryValue (r 3) x).re < (x-1)*(boundaryValue (r 0) x).re :=
        (hB 3).eventually_lt (hB 0) (by rw [h30,hc0,hq]; simp only [Complex.zero_re]; exact hh)
      haveI : NeBot (𝓝[e.interval 6] (1 : ℝ)) := left_nhdsWithin_Ioo_neBot ho6
      have hm : ∀ᶠ x : ℝ in 𝓝[e.interval 6] 1, x ∈ e.interval 6 := self_mem_nhdsWithin
      obtain ⟨x,hx,hx23,hx30⟩ := (hm.and (h23.and h30')).exists
      have hxpos : 0 < x-1 := sub_pos.mpr hx.1
      have hx23' : (boundaryValue (r 2) x).re < (boundaryValue (r 3) x).re :=
        by nlinarith
      have hx30'' : (boundaryValue (r 3) x).re < (boundaryValue (r 0) x).re :=
        by nlinarith
      have hz (t : ℝ) (ht : t ∈ e.interval 6) : t ≠ 0 := ne_of_gt (by linarith [ht.1] : 0 < t)
      have hca (t : ℝ) (ht : t ∈ e.interval 6) : t ≠ d.ca :=
        four_root_interval_away_node h 6 ht (by decide)
      have hreal (k : Fin 4) : (boundaryValue (r k) x).im=0 :=
        boundary_all_real_of_count_four_core h r hra hrq hri 6 hx (hz x hx) (hca x hx) (by decide) k
      have horder23 := boundary_order_propagates h 6 isPreconnected_Ioo (fun _ ht => ht)
        hz hca r hra hrq hri 2 3 hx (hreal 2) (hreal 3) hx23'
      have horder30 := boundary_order_propagates h 6 isPreconnected_Ioo (fun _ ht => ht)
        hz hca r hra hrq hri 3 0 hx (hreal 3) (hreal 0) hx30''
      exact (oneMatching_right_interlacing_impossible h r hra hrq hri hinfty
        (fun t ht => ⟨horder23 t ht,horder30 t ht⟩)).elim
    · exact (hne (h2b.trans h3b.symm)).elim

#print axioms oneMatching_simple_one_values

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
