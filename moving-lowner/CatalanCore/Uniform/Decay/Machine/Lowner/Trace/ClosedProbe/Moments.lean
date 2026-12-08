module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.InfinityPhase
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Filter Topology

namespace ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple

 theorem logarithmic_balance (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) : Primitive.logarithmicMoment v.xi v.eta p.charges = 0 := by
  obtain ⟨ε,hε,had⟩ := exists_admissible p v hv
  have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  obtain ⟨Θ,hΘ,hexp,hzero,hodd⟩ := (coverData p v ε).exists_phase had
  have heq := phase_eq_sub_moment p v hv hRight ε hε0 had hΘ hexp hzero
  let m := Primitive.logarithmicMoment v.xi v.eta p.charges
  let F : ℂ → ℝ := fun ζ => ‖Complex.exp (phaseInfinity v.xi v.eta p.charges ζ-(m:ℂ))‖^2
  have hF : ContinuousAt F 0 := by
    exact (((phaseInfinity_analyticAt v.xi v.eta p.charges).continuousAt.sub_const (m:ℂ)).cexp.norm.pow 2)
  have hlim : Tendsto F (𝓝[CoverAux.upper] 0) (𝓝 (F 0)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto F (𝓝[CoverAux.upper] 0) (𝓝 1) := by
    apply (phaseExp_norm_limit p v ε hv hε).congr'
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    dsimp only [F]
    rw [phaseInfinity_eq v.xi v.eta p.charges hv.eta_pos hζ]
    have hh : Θ (CoverAux.deck ζ) = phase v.xi v.eta p.charges (CoverAux.deck ζ)-(m:ℂ) := heq (CoverAux.deck_mem_upper hζ)
    rw [←hh,hexp _ (CoverAux.deck_mem_upper hζ)]
  haveI : NeBot (𝓝[CoverAux.upper] (0:ℂ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    simp [CoverAux.upper,Complex.closure_setOfPred_lt_im]
  have hval : F 0 = 1 := tendsto_nhds_unique hlim hlim'
  change ‖Complex.exp (phaseInfinity v.xi v.eta p.charges 0-(m:ℂ))‖^2 = 1 at hval
  rw [phaseInfinity_zero,Complex.norm_exp] at hval
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub] at hval
  have he : Real.exp (-m) = 1 := by nlinarith [Real.exp_pos (-m)]
  have hm : -m = 0 := Real.exp_injective (he.trans Real.exp_zero.symm)
  dsimp only [m] at hm
  linarith

 theorem moments (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) : Moments v.xi v.eta p.charges :=
  ⟨charges_weight p,radical_balance p v hv hRight,logarithmic_balance p v hv hRight⟩

 theorem phase_eq (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (ε : ℝ)
    (hε : ε ≠ 0) (had : (coverData p v ε).Admissible) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (hexp : ∀ w ∈ CoverAux.upper, Complex.exp (Θ w) = (coverData p v ε).phaseExp w)
    (hzero : Θ I = 0) : CoverAux.upper.EqOn Θ (phase v.xi v.eta p.charges) := by
  apply phase_eq_of_differential v.xi v.eta p.charges hv.eta_pos (moments p v hv hRight) hΘ hzero
  exact fun w hw => cover_deriv p v hv hRight ε hε had hΘ hexp hw

#print axioms moments
#print axioms phase_eq
end ClosedProbe
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

