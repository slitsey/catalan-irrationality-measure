module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Defs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem reference_joukowski_hasDerivAt {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hz : 0<(γ t).im) :
    HasDerivAt (fun s => Real.log ‖γ s+Beta.sqUpper (γ s)‖) (v/Beta.sqUpper (γ t)).re t := by
  have hm : γ t≠-1 := by intro he; simp [he] at hz
  have hp : γ t≠1 := by intro he; simp [he] at hz
  have hs:=Beta.sqUpper_ne_zero hm hp
  have hd : HasDerivAt Beta.sqUpper (γ t/Beta.sqUpper (γ t)) (γ t) := by
    apply Beta.hasDerivAt_sqUpper
    · apply Complex.mem_slitPlane_iff.mpr; left; simpa using hz
    · apply Complex.mem_slitPlane_iff.mpr; left; simpa using hz
    · exact hs
  have hh:=hasDerivAt_log_norm (((hasDerivAt_id (γ t)).add hd).scomp t hγ)
    (Beta.add_sqUpper_ne_zero (γ t))
  convert hh using 1
  · rfl
  · simp only [smul_eq_mul,Function.comp_apply,Pi.add_apply,id_eq]
    congr 1
    field_simp [hs,Beta.add_sqUpper_ne_zero (γ t)]
    ring

noncomputable def refLogI : Fin 4 → ℝ := ![AlgebraicData.a1 CatalanCore.GNV.g239,
  AlgebraicData.beta CatalanCore.GNV.g239,0,1]
noncomputable def refLogZ : Fin 4 → ℝ := ![-(21/232:ℝ),21/232,0,0]
noncomputable def refLogOne : Fin 4 → ℝ := ![15/232,15/232,0,0]
noncomputable def refLogZero : Fin 4 → ℝ := ![-AlgebraicData.a3 CatalanCore.GNV.g239,
  -AlgebraicData.a3 CatalanCore.GNV.g239,0,0]

theorem referencePotential_eq_logs (C : Curve CatalanCore.GNV.g239) (k : Fin 4) (z : ℂ) :
    referencePotential C k z=(C.g k z).re+refLogI k*Real.log ‖z+Complex.I‖+
      refLogZ k*Real.log ‖z+Beta.sqUpper z‖+refLogOne k*Real.log ‖z-1‖+
      refLogZero k*Real.log ‖z‖ := by
  fin_cases k <;> simp [referencePotential,refLogI,refLogZ,refLogOne,refLogZero] <;> ring

theorem referencePotential_hasDerivAt (C : Curve CatalanCore.GNV.g239) (k : Fin 4)
    {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (hγ : HasDerivAt γ v t) (hz : 0<(γ t).im) :
    HasDerivAt (fun s => referencePotential C k (γ s))
      (v*(C.y k (γ t)-Source.physicalReference k (γ t))).re t := by
  have h0 : γ t≠0 := by intro he; simp [he] at hz
  have h1 : γ t-1≠0 := by intro he; have he':=sub_eq_zero.mp he; simp [he'] at hz
  have hi : γ t+Complex.I≠0 := by
    intro he; have hh:=congrArg Complex.im he; simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at hh; linarith
  have hg:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((C.g_deriv k (γ t) hz).scomp t hγ)
  have hI:=(hasDerivAt_log_norm (hγ.add_const Complex.I) hi).const_mul (refLogI k)
  have hZ:=(reference_joukowski_hasDerivAt hγ hz).const_mul (refLogZ k)
  have hOne:=(hasDerivAt_log_norm (hγ.sub_const 1) h1).const_mul (refLogOne k)
  have hZero:=(hasDerivAt_log_norm hγ h0).const_mul (refLogZero k)
  have hh:=(((hg.add hI).add hZ).add hOne).add hZero
  convert hh using 1
  · funext s; exact referencePotential_eq_logs C k (γ s)
  · simp only [Complex.reCLM_apply,smul_eq_mul]
    have halg : v*(correctedSheet CatalanCore.GNV.g239 C.y k (γ t))+
        (refLogI k:ℂ)*(v/(γ t+Complex.I))+(refLogZ k:ℂ)*(v/Beta.sqUpper (γ t))+
        (refLogOne k:ℂ)*(v/(γ t-1))+(refLogZero k:ℂ)*(v/γ t)=
          v*(C.y k (γ t)-Source.physicalReference k (γ t)) := by
      rw [Beta.sqUpper_eq_sq hz.le]
      fin_cases k <;> norm_num [correctedSheet,Source.physicalReference,refLogI,refLogZ,refLogOne,refLogZero,
        CatalanCore.GNV.g239,AlgebraicData.a1,AlgebraicData.beta,AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2] <;> ring
    have hr:=congrArg Complex.re halg
    simp only [Complex.add_re,Complex.re_ofReal_mul] at hr
    exact hr.symm

#print axioms referencePotential_hasDerivAt
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

