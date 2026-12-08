module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Moments
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.BoundaryCoordinates
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set Filter Topology

namespace ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple

noncomputable def normQuotient (p : Parameters) (v : Coordinates) (ε : ℝ) (w : ℂ) : ℝ :=
  ‖CoverAux.eval (coverData p v ε).N ((coverData p v ε).z w)+(coverData p v ε).y w‖^2 /
    ‖CoverAux.eval (coverData p v ε).E ((coverData p v ε).z w)‖
noncomputable def realY (p : Parameters) (v : Coordinates) (t : ℝ) : ℝ :=
  Real.sqrt v.A*(t-v.s)*Primitive.R v.xi v.eta t

 theorem normQuotient_eq (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (ε : ℝ)
    (hε : ε ≠ 0) (had : (coverData p v ε).Admissible) {w : ℂ} (hw : w ∈ CoverAux.upper) :
    normQuotient p v ε w = ‖Complex.exp (phase v.xi v.eta p.charges w)‖^2 := by
  obtain ⟨Θ,hΘ,hexp,hzero,hodd⟩ := (coverData p v ε).exists_phase had
  rw [←phase_eq p v hv hRight ε hε had hΘ hexp hzero hw,hexp w hw]
  unfold normQuotient CoverAux.Data.phaseExp
  rw [←(coverData p v ε).piValue_sq w]
  simp [norm_div,norm_pow,div_pow]

 theorem eval_n_real (p : Parameters) (v : Coordinates) (ε : ℝ) (t : ℝ) :
    CoverAux.eval (coverData p v ε).N (t:ℂ) = ((ε*p.N v.v t:ℝ):ℂ) := by
  simp [CoverAux.eval,coverData,numerator,Parameters.N,Parameters.n0]

 theorem eval_E_real (p : Parameters) (v : Coordinates) (ε : ℝ) (t : ℝ) :
    CoverAux.eval (coverData p v ε).E (t:ℂ) = ((p.P t^2*p.q t):ℂ) := by
  rw [coverData_E]
  simp [CoverAux.eval,energy,Parameters.P,Parameters.q] <;> ring

 theorem energy_ne_zero (p : Parameters) (v : Coordinates) {t : ℝ}
    (ht : ∀ q ∈ p.charges, t ≠ q.1) : (p.P t^2*p.q t) ≠ 0 := by
  have hh : t ≠ -(p.g:ℝ) ∧ t ≠ 0 ∧ t ≠ 1 ∧ t ≠ (p.e:ℝ) := by
    exact ⟨ht (-(p.g:ℝ),-1) (by simp [Parameters.charges]),ht (0,-2) (by simp [Parameters.charges]),ht (1,1/2) (by simp [Parameters.charges]),ht ((p.e:ℝ),1/2) (by simp [Parameters.charges])⟩
  unfold Parameters.P Parameters.q
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hh.2.1)
    (fun he => hh.1 (eq_neg_of_add_eq_zero_left he))))
    (mul_ne_zero (sub_ne_zero.mpr hh.2.2.1) (sub_ne_zero.mpr hh.2.2.2))

 theorem normQuotient_real (p : Parameters) (v : Coordinates) (hv : Shape p v) (ε : ℝ) (hε : ε^2=1) (t : ℝ) :
    normQuotient p v ε (Primitive.w v.xi v.eta t:ℂ) =
      (p.N v.v t+realY p v t)^2/|(p.P t^2*p.q t)| := by
  have hz : (coverData p v ε).z (Primitive.w v.xi v.eta t:ℂ) = (t:ℂ) :=
    projection_real_coordinate v.xi v.eta t hv.eta_pos
  unfold normQuotient
  rw [y_formula,hz,tipRoot_coordinate v.xi v.eta t hv.eta_pos,eval_n_real,eval_E_real]
  have hy : (Real.sqrt v.A:ℂ)*(ε:ℂ)*((t:ℂ)-(v.s:ℂ))*(Primitive.R v.xi v.eta t:ℂ) =
      ((ε*realY p v t:ℝ):ℂ) := by
    simp [realY]
    ring
  rw [hy,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [←mul_add,mul_pow,hε,one_mul]


 theorem normQuotient_continuousAt (p : Parameters) (v : Coordinates) (ε : ℝ) (u : ℝ) (hu : u ≠ 0)
    (hE : CoverAux.eval (coverData p v ε).E ((coverData p v ε).z (u:ℂ)) ≠ 0) :
    ContinuousAt (normQuotient p v ε) (u:ℂ) := by
  have huc : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hz : ContinuousAt (fun w => (coverData p v ε).z w) (u:ℂ) := by
    unfold CoverAux.Data.z coverData CoverAux.projection
    fun_prop (disch := assumption)
  have hN : ContinuousAt (fun w => CoverAux.eval (coverData p v ε).N ((coverData p v ε).z w)) (u:ℂ) := by
    unfold CoverAux.eval
    fun_prop
  have hy : ContinuousAt (fun w => (coverData p v ε).y w) (u:ℂ) := by
    simp only [y_formula]
    unfold CoverAux.tipRoot
    fun_prop (disch := assumption)
  have hEE : ContinuousAt (fun w => CoverAux.eval (coverData p v ε).E ((coverData p v ε).z w)) (u:ℂ) := by
    unfold CoverAux.eval
    fun_prop
  exact ((hN.fun_add hy).norm.pow 2).div hEE.norm (norm_ne_zero_iff.mpr hE)

 theorem phase_norm_real (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {t : ℝ} (ht : ∀ q ∈ p.charges, t ≠ q.1) :
    ‖Complex.exp (phase v.xi v.eta p.charges (Primitive.w v.xi v.eta t:ℂ))‖^2 =
      (p.N v.v t+realY p v t)^2/|(p.P t^2*p.q t)| := by
  obtain ⟨ε,hε,had⟩ := exists_admissible p v hv
  have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  let u := Primitive.w v.xi v.eta t
  have hu := regular_coordinate v.xi v.eta p.charges hv.eta_pos ht
  have hE : CoverAux.eval (coverData p v ε).E ((coverData p v ε).z (u:ℂ)) ≠ 0 := by
    rw [show (coverData p v ε).z (u:ℂ) = (t:ℂ) from projection_real_coordinate v.xi v.eta t hv.eta_pos,eval_E_real]
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using
      Complex.ofReal_ne_zero.mpr (energy_ne_zero p v ht)
  have hF := ((phase_continuousWithinAt v.xi v.eta p.charges u hv.eta_pos hu).cexp.norm.pow 2).tendsto
  have hG : Tendsto (normQuotient p v ε) (𝓝[CoverAux.upper] (u:ℂ)) (𝓝 (normQuotient p v ε (u:ℂ))) :=
    (normQuotient_continuousAt p v ε u hu.1 hE).tendsto.mono_left nhdsWithin_le_nhds
  haveI : NeBot (𝓝[CoverAux.upper] (u:ℂ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    simp [CoverAux.upper,Complex.closure_setOfPred_lt_im]
  have he := tendsto_nhds_unique hF (hG.congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw; exact normQuotient_eq p v hv hRight ε hε0 had hw))
  exact he.trans (normQuotient_real p v hv ε hε t)

#print axioms phase_norm_real
end ClosedProbe
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace



