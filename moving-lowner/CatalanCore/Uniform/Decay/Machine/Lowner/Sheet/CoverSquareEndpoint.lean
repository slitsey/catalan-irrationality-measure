module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverShorePath
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
 theorem plusTrace_raw_at_square_end (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0<η)
    (ha : L.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ s ∈ Ico (0:ℝ) 1,0<(L.γ (s:ℂ)).im)
    {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0=0) (hud : deriv u 0≠0)
    (he : (fun ζ => L.γ (1-ζ)) =ᶠ[𝓝 (0:ℂ)] (fun ζ => (J:ℂ)+(u ζ)^2)) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, ∃ ht : t ∈ Ioo (0:ℝ) 1,
      plusTrace L ξ η J (fun s hs => hup s ⟨hs.1.le,hs.2⟩) ⟨t,ht⟩=rawBranch ξ η (L.γ (t:ℂ)) := by
  obtain ⟨a,ha0,hanti,hquot⟩ := square_end_radius L hJ hu hu0 hud he
  obtain ⟨ρ,hρ,hfar⟩ := closed_leg_separation L (show (1:ℝ) ∈ Icc 0 1 by norm_num) (sub_pos.mpr ha0.2)
  have hγc : ContinuousAt (fun t : ℝ => L.γ (t:ℂ)) 1 :=
    (L.hasStrictDerivAt (show (1:ℝ) ∈ Icc 0 1 by norm_num)).hasDerivAt.comp_ofReal.continuousAt
  have hclose : ∀ᶠ t : ℝ in 𝓝[<] 1, ‖L.γ (t:ℂ)-(J:ℂ)‖<min ρ η := by
    have hh : Tendsto (fun t : ℝ => ‖L.γ (t:ℂ)-(J:ℂ)‖) (𝓝[<] 1) (𝓝 0) := by
      simpa only [Complex.ofReal_one,hJ,sub_self,norm_zero] using
        (hγc.tendsto.mono_left nhdsWithin_le_nhds).sub_const (J:ℂ) |>.norm
    exact hh.eventually (Iio_mem_nhds (lt_min hρ hη))
  have hta : ∀ᶠ t : ℝ in 𝓝[<] 1, a<t := nhdsWithin_le_nhds (Ioi_mem_nhds ha0.2)
  filter_upwards [hclose,hta,self_mem_nhdsWithin] with t hcl hta ht1
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨ha0.1.trans hta,ht1⟩
  have htip : 0<(L.γ (t:ℂ)).im := hup t ⟨ht.1.le,ht.2⟩
  let r := ‖L.γ (t:ℂ)-(J:ℂ)‖
  have hr : 0<r := by
    apply norm_pos_iff.mpr
    intro hh
    have hi := congrArg Complex.im hh
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hi
    linarith
  have hrρ : r<ρ := hcl.trans_le (min_le_left _ _)
  have hrη : r<η := hcl.trans_le (min_le_right _ _)
  let v : ℂ := (L.γ (t:ℂ)-(J:ℂ))/(r:ℂ)
  have hv : ‖v‖=1 := by simp only [v,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]; exact div_self hr.ne'
  have hvi : 0<v.im := by
    change 0<((L.γ (t:ℂ)-(J:ℂ))/(r:ℂ)).im
    rw [Complex.div_im]
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,zero_div]
    exact div_pos (mul_pos htip hr) (Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))
  obtain ⟨hb,hbv⟩ := endCircle_parameter hv hvi
  let b := v.im/(1+v.re)
  let p : ℝ → ℂ := fun x => (J:ℂ)+(r:ℂ)*endCircleDirection x
  have hχ : (r:ℂ)*endCircleDirection b=L.γ (t:ℂ)-(J:ℂ) := by
    rw [hbv]
    dsimp only [v]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have hpb : p b=L.γ (t:ℂ) := by dsimp only [p]; rw [hχ]; ring
  have hnorm (x : ℝ) : ‖p x-(J:ℂ)‖=r := by
    dsimp only [p]
    rw [add_sub_cancel_left,norm_mul,endCircle_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  have hsep : ∀ s ∈ Icc (0:ℝ) 1, s≤a → r<‖L.γ (s:ℂ)-(J:ℂ)‖ := by
    intro s hs hsa
    have hh := hfar s hs (by rw [abs_of_nonpos (by linarith [hs.2] : s-1≤0)]; linarith)
    simp only [Complex.ofReal_one,hJ] at hh
    exact hrρ.trans_le hh
  have hoff : ∀ x ∈ Ico (0:ℝ) b, p x ∉ L.range := by
    intro x hx
    apply radial_circle_off_arc L ⟨hta.le,ht.2.le⟩ (by rfl) hanti hsep (hnorm x)
    intro hh
    have hmul : (r:ℂ)*endCircleDirection x=(r:ℂ)*endCircleDirection b := by
      have hh' := hh.trans hpb.symm
      exact add_left_cancel hh'
    have he := endCircle_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hmul)
    exact hx.2.ne he
  have hpc : Continuous p := by
    have hh : Continuous endCircleDirection := continuous_iff_continuousAt.mpr (fun x => (endCircle_derivative x).continuousAt)
    exact continuous_const.add (continuous_const.mul hh)
  have hsJ : ∀ x ∈ Ico (0:ℝ) b, p x-(J:ℂ) ∈ slitPlane := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hz|hz
    · subst x
      apply mem_slitPlane_iff.mpr
      left
      simpa only [p,endCircle_zero,mul_one,add_sub_cancel_left,Complex.ofReal_re] using hr
    · apply mem_slitPlane_iff.mpr
      right
      have hi : 0<(p x-(J:ℂ)).im := by
        simp only [p,add_sub_cancel_left,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        exact mul_pos hr (endCircle_upper hz)
      exact hi.ne'
  have hsa (x : ℝ) : p x-L.γ 0 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    have hh := Complex.im_le_norm (p x-(J:ℂ))
    rw [hnorm x] at hh
    have hi : (L.γ 0).im=η := by rw [ha]; simp
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hh
    have hn : (p x-L.γ 0).im<0 := by rw [Complex.sub_im,hi]; linarith
    exact hn.ne
  have hraw : ∀ x ∈ Ico (0:ℝ) b, q L J (p x)=Complex.sqrt (p x-L.γ 0) :=
    q_raw_along_path L hJ hup isPreconnected_Ico ⟨le_rfl,hb⟩ hpc.continuousOn hoff hsJ
      (fun x _ => hsa x) (show p 0=((J+r:ℝ):ℂ) by simp [p,endCircle_zero]) (by linarith)
  have hpd : HasDerivAt p (I*((2/(1+b^2):ℝ):ℂ)*(L.γ (t:ℂ)-(J:ℂ))) b := by
    have hh := ((endCircle_derivative b).const_mul (r:ℂ)).const_add (J:ℂ)
    convert hh using 1 <;> try rfl
    rw [←hχ]
    push_cast
    ring
  have hsb : L.γ (t:ℂ)-(starRingEnd ℂ) ((ξ:ℂ)+(η:ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    have hi : 0<(L.γ (t:ℂ)-(starRingEnd ℂ) ((ξ:ℂ)+(η:ℂ)*I)).im := by simp; linarith
    exact hi.ne'
  refine ⟨ht,plusTrace_raw_of_circle_path L hη ha hJ hup ht hb (by positivity) hpb hpd
    (hquot t ⟨hta,ht.2⟩) hraw ?_ hsb⟩
  simpa only [hpb,ha] using hsa b
#print axioms plusTrace_raw_at_square_end
end CatalanCore.Uniform.Decay.Machine.LownerSheet

