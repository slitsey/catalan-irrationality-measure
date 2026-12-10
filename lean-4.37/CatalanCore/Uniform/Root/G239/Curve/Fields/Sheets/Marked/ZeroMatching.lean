module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ZeroMatching.Band
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ZeroMatching.Factors
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem zero_marks_of_second_interval_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z = 0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (horder : ∀ x ∈ e.interval 2,
      (boundaryValue (r 2) x).re < (boundaryValue (r 3) x).re ∧
      (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re ∧
      (boundaryValue (r 1) x).re < (boundaryValue (r 0) x).re) :
    ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ))
      (𝓝 ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) k : ℂ)) := by
  obtain ⟨hconj,hord⟩:=zeroMatching_negative_band h r hra hrq hri horder
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have hJI : Ioo e.cb (0:ℝ) ⊆ e.interval 3 := by
    intro x hx; exact ⟨hx.1,hx.2.trans ho3⟩
  have h0 : ∀ x∈Ioo e.cb (0:ℝ),x≠0 := fun x hx => ne_of_lt hx.2
  have hbase : ((0:ℝ):ℂ)=finitePole false := by simp [finitePole]
  have ha : (0:ℝ)∈closure (Ioo e.cb (0:ℝ)) := by
    rw [closure_Ioo ho2.ne]; exact ⟨ho2.le,le_rfl⟩
  have hpair := finite_pair_profile_of_conjugation h false r hra hrq hri 3 hJI h0 hbase ha
    0 1 (by decide) hconj
  have hp0 : Tendsto (fun z:ℂ => z*r 0 z) (𝓝[{z:ℂ | 0<z.im}] (0:ℂ))
      (𝓝 (-(AlgebraicData.a3 P:ℂ))) := by simpa [finitePole] using hpair.1
  have hp1 : Tendsto (fun z:ℂ => z*r 1 z) (𝓝[{z:ℂ | 0<z.im}] (0:ℂ))
      (𝓝 (-(AlgebraicData.a3 P:ℂ))) := by simpa [finitePole] using hpair.2
  obtain ⟨c,hc,hf⟩:=finite_residues_factorized h false r (fun i => (hra i).continuousOn) hrq hri
  have hlim (i:Fin 4) : Tendsto (fun z:ℂ => z*r i z) (𝓝[{z:ℂ | 0<z.im}] (0:ℂ)) (𝓝 (c i)) := by
    simpa [finitePole] using (hc i).2
  haveI : NeBot (𝓝[{z:ℂ | 0<z.im}] (0:ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simpa only [Complex.ofReal_zero] using real_mem_closure_upper 0)
  have hc0 : c 0= -(AlgebraicData.a3 P:ℂ) := tendsto_nhds_unique (hlim 0) hp0
  have hc1 : c 1= -(AlgebraicData.a3 P:ℂ) := tendsto_nhds_unique (hlim 1) hp1
  have hf' : finitePolePolynomial d false (finitePole false)=C (-1)*∏ i:Fin 4,(X-C (c i)) := by
    simpa using hf
  have hpoly : finitePolePolynomial d false (finitePole false)=
      C (-1)*(X-C (-(AlgebraicData.a3 P:ℂ)))^2*X*(X-C (-(AlgebraicData.b1 P:ℂ))) := by
    apply Polynomial.funext
    intro z
    rw [finite_polynomial_at_pole]
    simp only [Bool.false_eq_true,ite_false,eval_mul,eval_pow,eval_sub,eval_C,eval_X]
    ring
  have hcases:=zeroMatching_remaining_factors (by norm_num : (-1:ℂ)≠0) c hf' hpoly hc0 hc1
  haveI : NeBot (𝓝[Ioo e.cb (0:ℝ)] (0:ℝ)) := right_nhdsWithin_Ioo_neBot ho2
  have hb (i:Fin 4) : Tendsto (fun x:ℝ => (x:ℂ)*boundaryValue (r i) x)
      (𝓝[Ioo e.cb (0:ℝ)] (0:ℝ)) (𝓝 (c i)) := by
    apply boundary_profile_limit (A:=fun z => z) (p:=0)
    · simpa only [Complex.ofReal_zero] using hlim i
    · intro x hx
      exact exists_upper_boundary_germ h 3 (hJI hx) (h0 x hx) (r i) (hra i) (hrq i)
    · exact fun _ _ => continuousAt_id
  have hcle : (c 3).re≤(c 2).re := by
    apply le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hb 3))
      (Complex.continuous_re.continuousAt.tendsto.comp (hb 2))
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hh:=mul_le_mul_of_nonpos_left (hord x hx).le hx.2.le
    simpa only [Function.comp_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hh
  have hspec : c 2=0 ∧ c 3= -(AlgebraicData.b1 P:ℂ) := by
    rcases hcases with hh|hh
    · exact hh
    · have hpos: 0<AlgebraicData.b1 P := (residue_orders h).1
      rw [hh.1,hh.2] at hcle
      simp only [Complex.zero_re,Complex.neg_re,Complex.ofReal_re] at hcle
      linarith
  intro k
  fin_cases k
  · simpa using hp0
  · simpa using hp1
  · simpa [hspec.1] using hlim 2
  · simpa [hspec.2] using hlim 3

#print axioms zero_marks_of_second_interval_order
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

