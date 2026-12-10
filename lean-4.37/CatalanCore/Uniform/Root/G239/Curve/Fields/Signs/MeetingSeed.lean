module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.HalfPower

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set
open CatalanCore.Uniform.Decay.Machine.RH

 theorem half_meeting_seed_from_left {a c b : ℝ} {f g : ℂ → ℂ}
    (hac : a < c) (hcb : c < b) (hm : MeetAt (1/2) c f g)
    (hgap : ∀ x ∈ Ioo a c, 0 < (f x-g x).re ∧ (f x-g x).im = 0)
    (hconj : ∀ x ∈ Ioo c b, (starRingEnd ℂ) (f x) = g x) :
    ∃ x ∈ Ioo c b, 0 < (g x).im := by
  obtain ⟨A,B,hA,hB,hB0,hex⟩ := hm
  have he : ∀ᶠ z : ℂ in 𝓝 (c : ℂ), z ≠ (c : ℂ) → 0 ≤ z.im →
      f z-g z=2*B z*(z-c)^(1/2 : ℂ) := by
    have hh : ∀ᶠ z : ℂ in 𝓝 (c : ℂ), z ≠ (c : ℂ) → 0 ≤ z.im →
        f z=A z+B z*(z-c)^(1/2 : ℂ) ∧ g z=A z-B z*(z-c)^(1/2 : ℂ) := by
      simpa only [nhdsWithin,Filter.eventually_inf_principal,mem_compl_iff,mem_singleton_iff] using hex
    filter_upwards [hh] with z hz hne hup
    rw [(hz hne hup).1,(hz hne hup).2]
    ring
  have hcast : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 c) (𝓝 (c : ℂ)) :=
    Complex.continuous_ofReal.tendsto c
  have hl := hcast.mono_left (nhdsWithin_le_nhds : 𝓝[Ioo a c] c ≤ 𝓝 c)
  haveI := right_nhdsWithin_Ioo_neBot hac
  have hleft : ∀ᶠ x : ℝ in 𝓝[Ioo a c] c, (B x).re=0 ∧ (B x).im<0 := by
    filter_upwards [hl.eventually he,self_mem_nhdsWithin] with x hx hxi
    have hd := hx (by exact_mod_cast hxi.2.ne) (by simp)
    have hp := halfPower_negative (sub_neg.mpr hxi.2)
    have hre := congrArg Complex.re hd
    have him := congrArg Complex.im hd
    have hpow : (x : ℂ)-(c : ℂ)=((x-c : ℝ) : ℂ) := by simp
    rw [hpow] at hre him
    simp only [Complex.mul_re,Complex.mul_im,
      zero_mul,add_zero,sub_zero,hp.1,mul_zero,zero_add] at hre him
    norm_num at hre him hp
    obtain ⟨hg,hgi⟩ := hgap x hxi
    simp only [Complex.sub_re,Complex.sub_im] at hg hgi
    constructor
    · nlinarith [hp.2]
    · nlinarith [hp.2]
  have hBt := hB.continuousAt.tendsto.comp hl
  have hbre : (B c).re=0 := tendsto_nhds_unique
    (Complex.continuous_re.continuousAt.tendsto.comp hBt)
    (tendsto_const_nhds.congr' (hleft.mono (fun x hx => hx.1.symm)))
  have hbim : (B c).im ≤ 0 := le_of_tendsto
    (Complex.continuous_im.continuousAt.tendsto.comp hBt)
    (hleft.mono (fun x hx => hx.2.le))
  have hbim' : (B c).im < 0 := lt_of_le_of_ne hbim (by
    intro hh
    apply hB0
    apply Complex.ext <;> simp [hbre,hh])
  have hneg : ∀ᶠ z : ℂ in 𝓝 (c : ℂ), (B z).im<0 :=
    (Complex.continuous_im.continuousAt.comp hB.continuousAt).eventually
      (isOpen_Iio.eventually_mem hbim')
  have hr := hcast.mono_left (nhdsWithin_le_nhds : 𝓝[Ioo c b] c ≤ 𝓝 c)
  haveI := left_nhdsWithin_Ioo_neBot hcb
  have hright : ∀ᶠ x : ℝ in 𝓝[Ioo c b] c, 0 < (g x).im := by
    filter_upwards [hr.eventually he,hr.eventually hneg,self_mem_nhdsWithin] with x hx hn hxi
    have hd := hx (by exact_mod_cast hxi.1.ne') (by simp)
    have hp := halfPower_positive (sub_pos.mpr hxi.1)
    have him := congrArg Complex.im hd
    have hpow : (x : ℂ)-(c : ℂ)=((x-c : ℝ) : ℂ) := by simp
    rw [hpow] at him
    simp only [Complex.sub_im,Complex.mul_im,Complex.mul_re,zero_mul,add_zero,sub_zero,hp.1,mul_zero,zero_add] at him
    norm_num at him hp
    have hcj := congrArg Complex.im (hconj x hxi)
    simp only [Complex.conj_im] at hcj
    nlinarith [mul_neg_of_neg_of_pos hn hp.2]
  have hh : ∀ᶠ x : ℝ in 𝓝[Ioo c b] c, x ∈ Ioo c b ∧ 0 < (g x).im := by
    filter_upwards [hright,self_mem_nhdsWithin] with x hp hx
    exact ⟨hx,hp⟩
  obtain ⟨x,hx,hpx⟩ := Filter.Eventually.exists hh
  exact ⟨x,hx,hpx⟩

#print axioms half_meeting_seed_from_left
end CatalanCore.Uniform.Root.G239.Curve
