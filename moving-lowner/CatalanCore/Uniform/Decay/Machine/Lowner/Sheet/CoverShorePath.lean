module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverEndPath
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
 theorem plusTrace_raw_of_circle_path (L : AnalyticLeg) {ξ η J t b c : ℝ}
    (hη : 0<η) (ha : L.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ s ∈ Ico (0:ℝ) 1,0<(L.γ (s:ℂ)).im) (ht : t ∈ Ioo (0:ℝ) 1)
    (hb : 0<b) (hc : 0<c) {p : ℝ → ℂ} (hpb : p b=L.γ (t:ℂ))
    (hpd : HasDerivAt p (I*(c:ℂ)*(L.γ (t:ℂ)-(J:ℂ))) b)
    (hq : ((L.γ (t:ℂ)-(J:ℂ))/deriv L.γ (t:ℂ)).re<0)
    (hraw : ∀ x ∈ Ico (0:ℝ) b, q L J (p x)=Complex.sqrt (p x-L.γ 0))
    (hsa : L.γ (t:ℂ)-((ξ:ℂ)+(η:ℂ)*I) ∈ slitPlane)
    (hsb : L.γ (t:ℂ)-(starRingEnd ℂ) ((ξ:ℂ)+(η:ℂ)*I) ∈ slitPlane) :
    plusTrace L ξ η J (fun s hs => hup s ⟨hs.1.le,hs.2⟩) ⟨t,ht⟩=rawBranch ξ η (L.γ (t:ℂ)) := by
  have hγ := L.hasStrictDerivAt (Ioo_subset_Icc_self ht)
  have hn := L.deriv_ne_zero t ht
  let g := hγ.localInverse L.γ (deriv L.γ (t:ℂ)) (t:ℂ) hn
  have hg : HasDerivAt g (deriv L.γ (t:ℂ))⁻¹ (L.γ (t:ℂ)) := (hγ.to_localInverse hn).hasDerivAt
  have hleft : ∀ᶠ τ in 𝓝 (t:ℂ), g (L.γ τ)=τ := hγ.eventually_left_inverse hn
  have hright : ∀ᶠ z in 𝓝 (L.γ (t:ℂ)), L.γ (g z)=z := hγ.eventually_right_inverse hn
  have hgt : g (L.γ (t:ℂ))=(t:ℂ) := Filter.EventuallyEq.eq_of_nhds hleft
  have hd : HasDerivAt (fun x => g (p x))
      ((deriv L.γ (t:ℂ))⁻¹*(I*(c:ℂ)*(L.γ (t:ℂ)-(J:ℂ)))) b := by
    have hh := (show HasDerivAt g (deriv L.γ (t:ℂ))⁻¹ (p b) by rw [hpb]; exact hg).scomp b hpd
    convert hh using 1 <;> first | rfl | ring
  have him : HasDerivAt (fun x => (g (p x)).im)
      (c*((L.γ (t:ℂ)-(J:ℂ))/deriv L.γ (t:ℂ)).re) b := by
    have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt b hd
    have he : ((deriv L.γ (t:ℂ))⁻¹*(I*(c:ℂ)*(L.γ (t:ℂ)-(J:ℂ)))).im=
        c*((L.γ (t:ℂ)-(J:ℂ))/deriv L.γ (t:ℂ)).re := by
      have hc' : (deriv L.γ (t:ℂ))⁻¹*(I*(c:ℂ)*(L.γ (t:ℂ)-(J:ℂ)))=
          I*(c:ℂ)*((L.γ (t:ℂ)-(J:ℂ))/deriv L.γ (t:ℂ)) := by ring
      rw [hc']
      simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    simpa only [Function.comp_def,Complex.imCLM_apply,he] using hh
  have hnf : HasDerivAt (fun x => -(g (p x)).im)
      (-(c*((L.γ (t:ℂ)-(J:ℂ))/deriv L.γ (t:ℂ)).re)) b := by
    convert! him.neg using 1
  have hsign := real_sign_near_zero hnf (neg_pos.mpr (mul_neg_of_pos_of_neg hc hq))
    (by rw [hpb,hgt,Complex.ofReal_im,neg_zero])
  have hpu : ∀ᶠ x : ℝ in 𝓝[<] b, g (p x) ∈ upper := by
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hxb
    change 0<(g (p x)).im
    linarith [hx.2 hxb]
  have hlim : Tendsto (fun x => g (p x)) (𝓝[<] b) (𝓝[upper] (t:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,hpu⟩
    have hh : Tendsto (fun x => g (p x)) (𝓝[<] b) (𝓝 (g (p b))) := hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hpb,hgt] using hh
  let H : ∀ s ∈ Ioo (0:ℝ) 1,0<(L.γ (s:ℂ)).im := fun s hs => hup s ⟨hs.1.le,hs.2⟩
  let S := shoreAt L H ⟨t,ht⟩
  have hshore := (S.plus_parameter_limit (ξ := ξ) (J := J) hη S.center).comp hlim
  have heq : (fun x => sheet L ξ η J (L.γ (g (p x)))) =ᶠ[𝓝[<] b]
      (fun x => rawBranch ξ η (p x)) := by
    have hpLim : Tendsto p (𝓝 b) (𝓝 (L.γ (t:ℂ))) := by simpa only [hpb] using hpd.continuousAt.tendsto
    have hpr := hpLim.eventually hright
    have hx0 : ∀ᶠ x : ℝ in 𝓝[<] b,0<x := nhdsWithin_le_nhds (Ioi_mem_nhds hb)
    filter_upwards [hpr.filter_mono nhdsWithin_le_nhds,hx0,self_mem_nhdsWithin] with x hx hx0 hxb
    rw [hx]
    unfold sheet radical rawBranch
    rw [hraw x ⟨hx0.le,hxb⟩,ha]
  have hpLim : Tendsto p (𝓝[<] b) (𝓝 (L.γ (t:ℂ))) := by
    simpa only [hpb] using (hpd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
  have hrawlim := (rawBranch_differentiableAt ξ η hsa hsb).continuousAt.tendsto.comp hpLim
  exact tendsto_nhds_unique hshore (hrawlim.congr' heq.symm)
#print axioms plusTrace_raw_of_circle_path
end CatalanCore.Uniform.Decay.Machine.LownerSheet



