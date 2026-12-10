module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.InversePower

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set
open scoped ComplexConjugate
open CatalanCore.Uniform.Decay.Machine.RH

 theorem inverse_half_meeting_gap_seed {a c b : ℝ} {f g h : ℂ → ℂ}
    (hac : a < c) (hcb : c < b) (hm : MeetAt (-1/2) c f g) (hh : PoleAt 0 c h)
    (hband : ∀ x ∈ Ioo a c, 0 < (g x).im ∧ conj (f x)=g x) :
    ∃ x ∈ Ioo c b, (h x).re < (f x).re := by
  obtain ⟨A,B,hA,hB,hB0,hex⟩ := hm
  obtain ⟨H,hH,hhex⟩ := hh
  have he : ∀ᶠ z : ℂ in 𝓝 (c : ℂ), z ≠ (c : ℂ) → 0 ≤ z.im →
      f z=A z+B z*(z-c)^(-1/2 : ℂ) ∧ g z=A z-B z*(z-c)^(-1/2 : ℂ) := by
    simpa only [nhdsWithin,Filter.eventually_inf_principal,mem_compl_iff,mem_singleton_iff] using hex
  have hhe : ∀ᶠ z : ℂ in 𝓝 (c : ℂ), z ≠ (c : ℂ) → 0 ≤ z.im → h z=H z := by
    simpa only [nhdsWithin,Filter.eventually_inf_principal,mem_compl_iff,mem_singleton_iff,Complex.ofReal_zero,zero_div,zero_add] using hhex
  have hcast : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 c) (𝓝 (c : ℂ)) := Complex.continuous_ofReal.tendsto c
  have hl := hcast.mono_left (nhdsWithin_le_nhds : 𝓝[Ioo a c] c ≤ 𝓝 c)
  haveI := right_nhdsWithin_Ioo_neBot hac
  have hcoeff : ∀ᶠ x : ℝ in 𝓝[Ioo a c] c, (B x).im=0 ∧ 0<(B x).re := by
    filter_upwards [hl.eventually he,self_mem_nhdsWithin] with x hx hxi
    have hx' := hx (by exact_mod_cast hxi.2.ne) (by simp)
    have hd : f x-g x=2*B x*((x-c : ℝ) : ℂ)^(-1/2 : ℂ) := by
      rw [hx'.1,hx'.2,Complex.ofReal_sub]
      ring
    have hp := inverseHalfPower_negative (sub_neg.mpr hxi.2)
    have hre := congrArg Complex.re hd
    have him := congrArg Complex.im hd
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,hp.1,
      zero_mul,mul_zero,add_zero,zero_add,sub_zero] at hre him
    norm_num at hre him hp
    obtain ⟨hg,hconj⟩ := hband x hxi
    have hcr := congrArg Complex.re hconj
    have hci := congrArg Complex.im hconj
    simp only [Complex.conj_re] at hcr
    simp only [Complex.conj_im] at hci
    constructor <;> nlinarith [hp.2]
  have hBt := hB.continuousAt.tendsto.comp hl
  have hbim : (B c).im=0 := tendsto_nhds_unique
    (Complex.continuous_im.continuousAt.tendsto.comp hBt)
    (tendsto_const_nhds.congr' (hcoeff.mono (fun x hx => hx.1.symm)))
  have hbre : 0 ≤ (B c).re := ge_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp hBt) (hcoeff.mono (fun x hx => hx.2.le))
  have hbre' : 0 < (B c).re := lt_of_le_of_ne hbre (by
    intro heq; apply hB0; apply Complex.ext <;> simp [hbim,heq.symm])
  have hr := hcast.mono_left (nhdsWithin_le_nhds : 𝓝[Ioo c b] c ≤ 𝓝 c)
  haveI := left_nhdsWithin_Ioo_neBot hcb
  have harg : Tendsto (fun x : ℝ => (x : ℂ)-c) (𝓝[Ioo c b] c) (𝓝 (0 : ℂ)) := by
    simpa using hr.sub_const (c : ℂ)
  have hcp : ContinuousAt (fun z : ℂ => z^(1/2 : ℂ)) (0 : ℂ) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  have hpt : Tendsto (fun x : ℝ => ((x : ℂ)-c)^(1/2 : ℂ)) (𝓝[Ioo c b] c) (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def,Complex.zero_cpow (by norm_num : (1/2 : ℂ) ≠ 0)] using hcp.tendsto.comp harg
  have hlim : Tendsto (fun x : ℝ => ((x : ℂ)-c)^(1/2 : ℂ)*(f x-h x))
      (𝓝[Ioo c b] c) (𝓝 (B c)) := by
    have ht := (hpt.mul ((hA.continuousAt.tendsto.comp hr).sub (hH.continuousAt.tendsto.comp hr))).add
      (hB.continuousAt.tendsto.comp hr)
    have ht' : Tendsto (fun x : ℝ => ((x : ℂ)-c)^(1/2 : ℂ)*(A x-H x)+B x)
        (𝓝[Ioo c b] c) (𝓝 (B c)) := by simpa only [zero_mul,zero_add,Function.comp_def] using ht
    apply ht'.congr'
    filter_upwards [hr.eventually he,hr.eventually hhe,self_mem_nhdsWithin] with x hx hhx hxi
    have hn : (x : ℂ) ≠ (c : ℂ) := by exact_mod_cast hxi.1.ne'
    rw [(hx hn (by simp)).1,hhx hn (by simp)]
    have hp := halfPower_mul_inverseHalfPower (sub_ne_zero.mpr hn)
    symm
    calc
      ((x : ℂ)-c)^(1/2 : ℂ)*(A x+B x*((x : ℂ)-c)^(-1/2 : ℂ)-H x)
          = ((x : ℂ)-c)^(1/2 : ℂ)*(A x-H x)+B x*
              (((x : ℂ)-c)^(1/2 : ℂ)*((x : ℂ)-c)^(-1/2 : ℂ)) := by ring
      _ = ((x : ℂ)-c)^(1/2 : ℂ)*(A x-H x)+B x := by rw [hp,mul_one]
  have hpos := (Complex.continuous_re.continuousAt.tendsto.comp hlim).eventually
    (isOpen_Ioi.eventually_mem hbre')
  have hfinal : ∀ᶠ x : ℝ in 𝓝[Ioo c b] c, x ∈ Ioo c b ∧ (h x).re < (f x).re := by
    filter_upwards [hpos,self_mem_nhdsWithin] with x hp hx
    refine ⟨hx,?_⟩
    have hpow := halfPower_positive (sub_pos.mpr hx.1)
    change 0 < (((x : ℂ)-c)^(1/2 : ℂ)*(f x-h x)).re at hp
    rw [← Complex.ofReal_sub] at hp
    simp only [Complex.mul_re,Complex.sub_re,hpow.1,zero_mul,sub_zero] at hp
    have he : 0 < (f x).re-(h x).re := (mul_pos_iff.mp hp).resolve_right (fun ht => (not_lt_of_ge hpow.2.le) ht.1)
      |>.2
    exact sub_pos.mp he
  exact Filter.Eventually.exists hfinal

#print axioms inverse_half_meeting_gap_seed
end CatalanCore.Uniform.Root.G239.Curve
