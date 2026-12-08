module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Moments
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.BoundaryCoordinates
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set Filter Topology

namespace Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2

noncomputable def normQuotient (v : Numbers.Values) (w : ℂ) : ℝ :=
  ‖CoverAux.eval (coverData v).N ((coverData v).z w)+(coverData v).y w‖^2 /
    ‖CoverAux.eval (coverData v).E ((coverData v).z w)‖
noncomputable def realY (v : Numbers.Values) (t : ℝ) : ℝ :=
  Real.sqrt v.A*(t-v.s)*Primitive.R v.xi v.eta t

 theorem normQuotient_eq (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {w : ℂ} (hw : w ∈ CoverAux.upper) :
    normQuotient v w = ‖Complex.exp (phase v.xi v.eta charges w)‖^2 := by
  obtain ⟨Θ,hΘ,hexp,hzero,hodd⟩ := (coverData v).exists_phase (coverData_admissible v hn hb)
  rw [←phase_eq v hn hb hΘ hexp hzero hw,hexp w hw]
  unfold normQuotient CoverAux.Data.phaseExp
  rw [←(coverData v).piValue_sq w]
  simp [norm_div,norm_pow,div_pow]

 theorem eval_n_real (v : Numbers.Values) (t : ℝ) :
    CoverAux.eval (coverData v).N (t:ℂ) = (Numbers.n v.v t:ℂ) := by
  simp [CoverAux.eval,coverData,Numbers.numerator,Numbers.n]

 theorem eval_E_real (v : Numbers.Values) (t : ℝ) :
    CoverAux.eval (coverData v).E (t:ℂ) = (Numbers.E t:ℂ) := by
  rw [coverData_E]
  simp [CoverAux.eval,Numbers.energy,Numbers.E,Numbers.p,Numbers.q] <;> ring

 theorem energy_ne_zero (v : Numbers.Values) {t : ℝ}
    (ht : ∀ q ∈ charges, t ≠ q.1) : Numbers.E t ≠ 0 := by
  have hh : t ≠ -(Numbers.g:ℝ) ∧ t ≠ 0 ∧ t ≠ 1 ∧ t ≠ (Numbers.e:ℝ) := by
    exact ⟨ht (-(Numbers.g:ℝ),-1) (by simp [charges]),ht (0,-2) (by simp [charges]),ht (1,1/2) (by simp [charges]),ht ((Numbers.e:ℝ),1/2) (by simp [charges])⟩
  unfold Numbers.E Numbers.p Numbers.q
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hh.2.1)
    (fun he => hh.1 (eq_neg_of_add_eq_zero_left he))))
    (mul_ne_zero (sub_ne_zero.mpr hh.2.2.1) (sub_ne_zero.mpr hh.2.2.2))

 theorem normQuotient_real (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v) (t : ℝ) :
    normQuotient v (Primitive.w v.xi v.eta t:ℂ) =
      (Numbers.n v.v t+realY v t)^2/|Numbers.E t| := by
  have hz : (coverData v).z (Primitive.w v.xi v.eta t:ℂ) = (t:ℂ) :=
    projection_real_coordinate v.xi v.eta t hn.eta_pos
  unfold normQuotient
  rw [y_formula,hz,tipRoot_coordinate v.xi v.eta t hn.eta_pos,eval_n_real,eval_E_real]
  have hy : (Real.sqrt v.A:ℂ)*((t:ℂ)-(v.s:ℂ))*(Primitive.R v.xi v.eta t:ℂ) = (realY v t:ℂ) := by
    simp [realY]
  rw [hy]
  rw [←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_real,Real.norm_eq_abs]

 theorem normQuotient_continuousAt (v : Numbers.Values) (u : ℝ) (hu : u ≠ 0)
    (hE : CoverAux.eval (coverData v).E ((coverData v).z (u:ℂ)) ≠ 0) :
    ContinuousAt (normQuotient v) (u:ℂ) := by
  have huc : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hz : ContinuousAt (fun w => (coverData v).z w) (u:ℂ) := by
    unfold CoverAux.Data.z coverData CoverAux.projection
    fun_prop (disch := assumption)
  have hN : ContinuousAt (fun w => CoverAux.eval (coverData v).N ((coverData v).z w)) (u:ℂ) := by
    unfold CoverAux.eval
    fun_prop
  have hy : ContinuousAt (fun w => (coverData v).y w) (u:ℂ) := by
    simp only [y_formula]
    unfold CoverAux.tipRoot
    fun_prop (disch := assumption)
  have hEE : ContinuousAt (fun w => CoverAux.eval (coverData v).E ((coverData v).z w)) (u:ℂ) := by
    unfold CoverAux.eval
    fun_prop
  exact ((hN.fun_add hy).norm.pow 2).div hEE.norm (norm_ne_zero_iff.mpr hE)

 theorem phase_norm_real (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {t : ℝ} (ht : ∀ q ∈ charges, t ≠ q.1) :
    ‖Complex.exp (phase v.xi v.eta charges (Primitive.w v.xi v.eta t:ℂ))‖^2 =
      (Numbers.n v.v t+realY v t)^2/|Numbers.E t| := by
  let u := Primitive.w v.xi v.eta t
  have hu := regular_coordinate v.xi v.eta charges hn.eta_pos ht
  have hE : CoverAux.eval (coverData v).E ((coverData v).z (u:ℂ)) ≠ 0 := by
    rw [show (coverData v).z (u:ℂ) = (t:ℂ) from projection_real_coordinate v.xi v.eta t hn.eta_pos,eval_E_real]
    exact Complex.ofReal_ne_zero.mpr (energy_ne_zero v ht)
  have hF := ((phase_continuousWithinAt v.xi v.eta charges u hn.eta_pos hu).cexp.norm.pow 2).tendsto
  have hG : Tendsto (normQuotient v) (𝓝[CoverAux.upper] (u:ℂ)) (𝓝 (normQuotient v (u:ℂ))) :=
    (normQuotient_continuousAt v u hu.1 hE).tendsto.mono_left nhdsWithin_le_nhds
  haveI : NeBot (𝓝[CoverAux.upper] (u:ℂ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    simp [CoverAux.upper,Complex.closure_setOfPred_lt_im]
  have he := tendsto_nhds_unique hF (hG.congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw; exact normQuotient_eq v hn hb hw))
  exact he.trans (normQuotient_real v hn t)

#print axioms phase_norm_real
end Row2
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


