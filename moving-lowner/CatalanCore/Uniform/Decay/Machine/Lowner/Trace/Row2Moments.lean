module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.InfinityPhase
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Filter Topology

namespace Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2

 theorem logarithmic_balance (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) : Primitive.logarithmicMoment v.xi v.eta charges = 0 := by
  obtain ⟨Θ,hΘ,hexp,hzero,hodd⟩ := (coverData v).exists_phase (coverData_admissible v hn hb)
  have heq := phase_eq_sub_moment v hn hb hΘ hexp hzero
  let m := Primitive.logarithmicMoment v.xi v.eta charges
  let F : ℂ → ℝ := fun ζ => ‖Complex.exp (phaseInfinity v.xi v.eta charges ζ-(m:ℂ))‖^2
  have hF : ContinuousAt F 0 := by
    exact (((phaseInfinity_analyticAt v.xi v.eta charges).continuousAt.sub_const (m:ℂ)).cexp.norm.pow 2)
  have hlim : Tendsto F (𝓝[CoverAux.upper] 0) (𝓝 (F 0)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto F (𝓝[CoverAux.upper] 0) (𝓝 1) := by
    apply (phaseExp_norm_limit v hn).congr'
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    dsimp only [F]
    rw [phaseInfinity_eq v.xi v.eta charges hn.eta_pos hζ]
    have hh : Θ (CoverAux.deck ζ) = phase v.xi v.eta charges (CoverAux.deck ζ)-(m:ℂ) := heq (CoverAux.deck_mem_upper hζ)
    rw [←hh,hexp _ (CoverAux.deck_mem_upper hζ)]
  haveI : NeBot (𝓝[CoverAux.upper] (0:ℂ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    simp [CoverAux.upper,Complex.closure_setOfPred_lt_im]
  have hval : F 0 = 1 := tendsto_nhds_unique hlim hlim'
  change ‖Complex.exp (phaseInfinity v.xi v.eta charges 0-(m:ℂ))‖^2 = 1 at hval
  rw [phaseInfinity_zero,Complex.norm_exp] at hval
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub] at hval
  have he : Real.exp (-m) = 1 := by nlinarith [Real.exp_pos (-m)]
  have hm : -m = 0 := Real.exp_injective (he.trans Real.exp_zero.symm)
  dsimp only [m] at hm
  linarith

 theorem moments (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) : Moments v.xi v.eta charges :=
  ⟨charges_weight,radical_balance v hn hb,logarithmic_balance v hn hb⟩

 theorem phase_eq (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (hexp : ∀ w ∈ CoverAux.upper, Complex.exp (Θ w) = (coverData v).phaseExp w)
    (hzero : Θ I = 0) : CoverAux.upper.EqOn Θ (phase v.xi v.eta charges) := by
  apply phase_eq_of_differential v.xi v.eta charges hn.eta_pos (moments v hn hb) hΘ hzero
  exact fun w hw => cover_deriv v hn hb hΘ hexp hw

#print axioms moments
#print axioms phase_eq
end Row2
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

