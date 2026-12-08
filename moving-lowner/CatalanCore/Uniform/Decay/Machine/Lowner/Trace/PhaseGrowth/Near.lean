module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.Global
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set Filter Topology

 theorem log_distance_local_bound (a x : ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ z in 𝓝 a,
      |Real.log ‖z-x‖|≤C+|Real.log ‖z-a‖| := by
  by_cases hx : x=a
  · subst x
    exact ⟨0,le_rfl,Filter.Eventually.of_forall (fun z => by simp)⟩
  let f : ℂ → ℝ := fun z => |Real.log ‖z-x‖|
  have hf : ContinuousAt f a := by
    unfold f
    fun_prop (disch := exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hx)))
  have he : ∀ᶠ z in 𝓝 a, f z<f a+1 :=
    hf.eventually (Iio_mem_nhds (by linarith : f a<f a+1))
  refine ⟨f a+1,by dsimp [f]; positivity,?_⟩
  filter_upwards [he] with z hz
  dsimp only [f] at hz ⊢
  linarith [abs_nonneg (Real.log ‖z-a‖)]

 theorem logarithmic_sum_local_bound (a : ℂ) (charges : List (ℝ × ℝ)) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ z in 𝓝 a,
      (charges.map fun q => |q.2| *|Real.log ‖z-(q.1:ℂ)‖|).sum ≤
        C+(charges.map fun q => |q.2|).sum*|Real.log ‖z-a‖| := by
  induction charges with
  | nil => exact ⟨0,le_rfl,Filter.Eventually.of_forall (fun z => by simp)⟩
  | cons q qs ih =>
    obtain ⟨Cq,hCq,hq⟩ := log_distance_local_bound a (q.1:ℂ)
    obtain ⟨Cs,hCs,hs⟩ := ih
    refine ⟨|q.2| *Cq+Cs,by positivity,?_⟩
    filter_upwards [hq,hs] with z hzq hzs
    have h := mul_le_mul_of_nonneg_left hzq (abs_nonneg q.2)
    simp only [List.map_cons,List.sum_cons]
    linarith

/-- All finite physical ends have at most logarithmic phase growth, uniformly
for both upper-cover preimages of the physical coordinate. -/
 theorem phase_logarithmic_growth (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η) (a : ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ z in 𝓝 a, ∀ w ∈ CoverAux.upper,
      CoverAux.projection ξ η w=z →
      ‖phase ξ η charges w‖≤C*(1+|Real.log ‖z-a‖|) := by
  obtain ⟨C0,hC0,h0⟩ := phase_bound_of_coordinate ξ η (‖a‖+1) charges hη (by positivity)
  obtain ⟨Cs,hCs,hs⟩ := logarithmic_sum_local_bound a charges
  let R := (charges.map fun q => |q.2|).sum
  have hR : 0≤R := List.sum_nonneg (by intro x hx; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hn : ∀ᶠ z in 𝓝 a, ‖z‖<‖a‖+1 :=
    continuous_norm.continuousAt.eventually (Iio_mem_nhds (by linarith : ‖a‖<‖a‖+1))
  refine ⟨C0+Cs+R,by positivity,?_⟩
  filter_upwards [hs,hn] with z hsz hnz
  intro w hw he
  have hh := h0 w hw (by rw [he]; exact hnz.le)
  rw [he] at hh
  have hp : 0≤|Real.log ‖z-a‖| := abs_nonneg _
  have hC : 0≤(C0+Cs)*|Real.log ‖z-a‖| := mul_nonneg (add_nonneg hC0 hCs) hp
  dsimp only [R] at hC ⊢
  nlinarith

 theorem logarithm_half_power_bound :
    ∃ r : ℝ, 0<r ∧ ∀ d ∈ Ioo (0:ℝ) r, 1+|Real.log d|≤2*d^(-1/2:ℝ) := by
  have h := (isLittleO_log_rpow_nhdsGT_zero (by norm_num : (-1/2:ℝ)<0)).bound (by norm_num : (0:ℝ)<1)
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, 1+|Real.log d|≤2*d^(-1/2:ℝ) := by
    filter_upwards [h,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with d hd hdi
    simp only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.rpow_nonneg hdi.1.le _)] at hd
    have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hdi.1 hdi.2.le (by norm_num : (-1/2:ℝ)≤0)
    linarith
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨r,hr,fun d hd => hsub ⟨?_,hd.1⟩⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd.1] using hd.2

#print axioms phase_logarithmic_growth
#print axioms logarithm_half_power_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

