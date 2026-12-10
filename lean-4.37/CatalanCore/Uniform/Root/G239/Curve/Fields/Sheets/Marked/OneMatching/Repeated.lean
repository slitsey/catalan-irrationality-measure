module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.S2
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Multiplicity
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FinitePairProfile
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryNoRealPair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.OneTrace

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_repeated_one_profiles {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hc : ∀ x ∈ Ioo 0 e.s₁, ∀ k,
      star (boundaryValue (r k) x)=boundaryValue (r ((Equiv.swap (0 : Fin 4) 1) k)) x)
    (hbeta : ∀ x ∈ e.interval 6, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) :
    Tendsto (fun z : ℂ => (z-1)*r 0 z) (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ))
      (𝓝 ((a2 P : ℂ)/2)) ∧
    Tendsto (fun z : ℂ => (z-1)*r 1 z) (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ))
      (𝓝 ((a2 P : ℂ)/2)) := by
  classical
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have hz5 (x : ℝ) (hx : x ∈ e.interval 5) : x ≠ 0 :=
    ne_of_gt (lt_trans ho3 (lt_trans ho4 hx.1))
  have hcl : (1 : ℝ) ∈ closure (e.interval 5) :=
    mem_closure_iff_nhdsWithin_neBot.mpr (right_nhdsWithin_Ioo_neBot ho5)
  have hpair (i j : Fin 4) (hij : i ≠ j)
      (hp : ∀ x ∈ e.interval 5, star (boundaryValue (r i) x)=boundaryValue (r j) x) :=
    finite_pair_profile_of_conjugation h true r hra hrq hri 5 (fun _ hx => hx)
      hz5 (a := 1) (by rfl) hcl i j hij hp
  rcases oneMatching_one_interval_pair_alternative h r hra hrq hri hc with hp01|hp23
  · simpa only [finitePole,ite_true] using hpair 0 1 (by decide) hp01
  · obtain ⟨c,hc0,hf⟩ := finite_residues_factorized h true r (fun k => (hra k).continuousOn) hrq hri
    have hL (k : Fin 4) : Tendsto (fun z : ℂ => (z-1)*r k z)
        (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ)) (𝓝 (c k)) := by
      simpa only [finitePole,ite_true] using (hc0 k).2
    haveI := upper_real_nhds_neBot 1
    obtain ⟨h2,h3⟩ := hpair 2 3 (by decide) hp23
    have he2 : c 2=(a2 P : ℂ)/2 := tendsto_nhds_unique (hL 2) (by simpa [finitePole] using h2)
    have he3 : c 3=(a2 P : ℂ)/2 := tendsto_nhds_unique (hL 3) (by simpa [finitePole] using h3)
    have he1 : c 1 ≠ (a2 P : ℂ)/2 := by
      intro he
      exact three_equal_factors_false c (by simpa [finitePolePolynomial,finitePole] using hf)
        h.local_one.2.2.1 1 2 3 (by decide) (by decide) (by decide) he he2 he3
    have hc1 : (c 1).re ≤ 0 := by
      rcases finite_residue_values d true (hc0 1).1 with he|he|he
      · simp [he]
      · exact (he1 (by simpa using he)).elim
      · have hb := (residue_orders h).2.2.1
        simp only [ite_true] at he
        simp only [he,Complex.neg_re,Complex.ofReal_re]
        linarith
    have hB (k : Fin 4) := oneMatching_one_right_profiles h r hra hrq c hL k
    haveI : NeBot (𝓝[e.interval 6] (1 : ℝ)) := left_nhdsWithin_Ioo_neBot ho6
    have hle : (c 3).re ≤ (c 1).re := by
      apply le_of_tendsto_of_tendsto (hB 3) (hB 1)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (mul_lt_mul_of_pos_left (hbeta x hx) (sub_pos.mpr hx.1)).le
    have hh := (residue_orders h).2.2.2.1
    have hq : ((a2 P : ℂ)/2).re=(P.h0 : ℝ)/P.n0 := by
      simp [a2]
      ring
    rw [he3,hq] at hle
    exfalso
    linarith

#print axioms oneMatching_repeated_one_profiles

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
