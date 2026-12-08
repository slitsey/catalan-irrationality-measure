module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Clocked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology
open CatalanCore.Uniform.Decay.Machine.Lowner
 theorem regular_coordinate_radial {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hu0 : u 0=0) (hud : deriv u 0≠0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, deriv u (δ:ℂ) ≠ 0 ∧ 0<(u (δ:ℂ)/deriv u (δ:ℂ)).re := by
  have hs := hu.differentiableAt.hasDerivAt.comp_ofReal.tendsto_slope_zero_right
  simp only [zero_add,Complex.ofReal_zero,hu0,sub_zero,Complex.real_smul,Complex.ofReal_inv] at hs
  have hlim : Tendsto (fun δ : ℝ => u (δ:ℂ)/(δ:ℂ)) (𝓝[>] 0) (𝓝 (deriv u 0)) := by
    simpa only [div_eq_mul_inv,mul_comm] using hs
  have hder : Tendsto (fun δ : ℝ => deriv u (δ:ℂ)) (𝓝[>] 0) (𝓝 (deriv u 0)) := by
    have hc := hu.deriv.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto (0:ℝ))
    simpa only [Function.comp_def,Complex.ofReal_zero] using hc.mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun δ : ℝ => (u (δ:ℂ)/(δ:ℂ))/deriv u (δ:ℂ)) (𝓝[>] 0) (𝓝 (1:ℂ)) := by
    have hh := hlim.div hder hud
    rw [show (fun δ : ℝ => u (δ:ℂ)/(δ:ℂ))/(fun δ : ℝ => deriv u (δ:ℂ))=
      (fun δ : ℝ => (u (δ:ℂ)/(δ:ℂ))/deriv u (δ:ℂ)) from by funext δ; rfl] at hh
    simpa only [div_self hud] using hh
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<((u (δ:ℂ)/(δ:ℂ))/deriv u (δ:ℂ)).re :=
    ((Complex.continuous_re.tendsto (1:ℂ)).comp hquot).eventually (Ioi_mem_nhds (by norm_num))
  have hn : ∀ᶠ δ : ℝ in 𝓝[>] 0, deriv u (δ:ℂ) ≠ 0 := hder.eventually (isOpen_ne.mem_nhds hud)
  filter_upwards [hpos,hn,self_mem_nhdsWithin] with δ hδ hd hδpos
  refine ⟨hd,?_⟩
  have hδ0 : (δ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδpos)
  have he : u (δ:ℂ)/deriv u (δ:ℂ)=(δ:ℂ)*((u (δ:ℂ)/(δ:ℂ))/deriv u (δ:ℂ)) := by
    field_simp
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos hδpos hδ

 theorem square_end_radial_quotient (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1=(J:ℂ))
    {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0=0) (hud : deriv u 0≠0)
    (he : (fun ζ => L.γ (1-ζ)) =ᶠ[𝓝 (0:ℂ)] (fun ζ => (J:ℂ)+(u ζ)^2)) :
    ∀ᶠ σ : ℝ in 𝓝[<] 1, ((L.γ (σ:ℂ)-(J:ℂ))/deriv L.γ (σ:ℂ)).re<0 := by
  have hpow : deriv (fun ζ => (J:ℂ)+(u ζ)^2) =ᶠ[𝓝 (0:ℂ)]
      (fun ζ => 2*u ζ*deriv u ζ) := by
    filter_upwards [hu.eventually_analyticAt] with ζ hζ
    simpa only [show (2:ℕ)-1=1 from rfl,pow_one,Nat.cast_ofNat] using
      ((hζ.differentiableAt.hasDerivAt.fun_pow 2).const_add (J:ℂ)).deriv
  have hrev : Tendsto (fun σ : ℝ => 1-σ) (𝓝[<] 1) (𝓝[>] 0) := BandArc.reverse_end
  have hcast : Tendsto (fun σ : ℝ => ((1-σ:ℝ):ℂ)) (𝓝[<] 1) (𝓝 (0:ℂ)) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (hrev.mono_right nhdsWithin_le_nhds)
  have hsmall : ∀ᶠ σ : ℝ in 𝓝[<] 1, 0<σ := nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hrev.eventually (regular_coordinate_radial hu hu0 hud),hcast.eventually he,
    hcast.eventually (he.deriv.trans hpow),hsmall,self_mem_nhdsWithin] with σ hrad hval hder hσ0 hσ1
  have hσ : σ ∈ Ioo (0:ℝ) 1 := ⟨hσ0,hσ1⟩
  have hc : ((1-σ:ℝ):ℂ)=1-(σ:ℂ) := by simp only [Complex.ofReal_sub,Complex.ofReal_one]
  rw [hc,sub_sub_cancel] at hval
  have hd : HasDerivAt (fun ζ : ℂ => L.γ (1-ζ)) (-deriv L.γ (σ:ℂ)) (1-(σ:ℂ)) := by
    have hout : HasDerivAt L.γ (deriv L.γ (σ:ℂ)) (1-(1-(σ:ℂ))) := by
      simpa only [sub_sub_cancel] using (L.hasStrictDerivAt (Ioo_subset_Icc_self hσ)).hasDerivAt
    have hh := hout.comp (1-(σ:ℂ))
      ((hasDerivAt_id (1-(σ:ℂ))).const_sub 1)
    convert! hh using 1 <;> simp [Function.comp_def,id_eq]
  rw [hc,hd.deriv] at hder
  have hun : u (1-(σ:ℂ)) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at hval
    have hh := L.injOn (Ioo_subset_Icc_self hσ) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
      (by simpa only [Complex.ofReal_one] using hval.trans hJ.symm)
    exact hσ.2.ne hh
  rw [hc] at hrad
  have heq : (L.γ (σ:ℂ)-(J:ℂ))/deriv L.γ (σ:ℂ)=-(u (1-(σ:ℂ))/deriv u (1-(σ:ℂ)))/2 := by
    have hg : deriv L.γ (σ:ℂ)=-(2*u (1-(σ:ℂ))*deriv u (1-(σ:ℂ))) := by linear_combination -hder
    rw [hval,hg]
    field_simp [hun,hrad.1]
    <;> ring
  have hr : -(u (1-(σ:ℂ))/deriv u (1-(σ:ℂ)))/(2:ℂ)=
      ((-1/2:ℝ):ℂ)*(u (1-(σ:ℂ))/deriv u (1-(σ:ℂ))) := by push_cast; ring
  rw [heq,hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith [hrad.2]
#print axioms regular_coordinate_radial
#print axioms square_end_radial_quotient
end CatalanCore.Uniform.Decay.Machine.LownerSheet


