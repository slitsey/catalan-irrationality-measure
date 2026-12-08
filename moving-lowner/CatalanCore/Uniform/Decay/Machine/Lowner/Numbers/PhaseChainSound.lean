module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PhaseChainCertificate

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.PhaseChain

open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

noncomputable def Claim.Holds (n : NumbersAlgebra D) : Claim → Prop
  | .gap p k => ∀ x∈gapCell n.data n.certificate n.J p,
      (rawPhase n.data n.phase x).im=labelValue k
  | .point x k => (rawPhase n.data n.phase x).im=labelValue k
  | .band iv k => ∀ x∈Ioo iv.1 iv.2,
      (k : ℝ)*Real.pi<(rawPhase n.data n.phase x).im ∧
        (rawPhase n.data n.phase x).im<((k : ℝ)+1)*Real.pi

theorem phase_tail_limits (n : NumbersAlgebra D) (hm : n.phaseValue=(Real.pi : ℂ)*I) :
    Tendsto (rawPhase n.data n.phase) atBot (𝓝 (-(Real.pi : ℂ)*I)) ∧
      Tendsto (rawPhase n.data n.phase) atTop (𝓝 ((Real.pi : ℂ)*I)) := by
  obtain ⟨f,B,hf,hf0,_,_,_,hfe,_⟩ := infinity_closed_germs n.data n.admissible
    n.N_degree n.discriminant_degree n.even_roots n.phase_spec.1 n.phase_spec.2.2.1
    n.phase_spec.2.1 n.potential_differentiable (n.data.potential_I n.phase) n.potential_derivative hm
  exact rawPhase_limits_of_closed_germ n.data n.admissible n.phase_spec.1
    n.phase_spec.2.2.1 n.phase_spec.2.1 hf hf0 hfe

theorem algebraicSine_eq (d : Data) (k : ℤ) (x : ℝ) :
    algebraicSine d k x=bandAlgebraicSine d k x := by
  simp only [algebraicSine,bandAlgebraicSine,Real.cos_int_mul_pi]

theorem raw_exponential (n : NumbersAlgebra D) {x : ℝ} (hx : x∈baseUncharged n.data) :
    Complex.exp (rawPhase n.data n.phase x)=n.data.phaseExpExtension x (rawLift n.data x) := by
  have hjx := rawLift_projection n.data n.admissible.η_pos x
  have he := phaseTrace_exponential n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1
    (j := rawLift n.data x) ⟨ne_of_gt (rawLift_pos n.data n.admissible.η_pos x),
      by simpa only [hjx] using hx.1,by simpa only [hjx] using hx.2.1,
      by simpa only [hjx] using hx.2.2⟩
  simpa only [hjx,rawPhase] using he

theorem charge_unit (d : Data) (a : ℝ) (pole : Bool)
    (hs : if pole then 0<chargeProduct d a else chargeProduct d a<0) :
    if pole then CoverAux.eval d.N (a : ℂ)+d.yExtension a (rawLift d a)≠0
      else CoverAux.eval d.N (a : ℂ)-d.yExtension a (rawLift d a)≠0 := by
  cases pole <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢
  · intro hz
    have hr := congrArg Complex.re hz
    rw [eval_real] at hr
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.zero_re] at hr
    dsimp only [chargeProduct] at hs
    have hy : (d.yExtension a (rawLift d a)).re=d.N.eval a := (sub_eq_zero.mp hr).symm
    rw [hy] at hs
    exact (not_lt_of_ge (mul_self_nonneg _)) hs
  · intro hz
    have hr := congrArg Complex.re hz
    rw [eval_real] at hr
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    dsimp only [chargeProduct] at hs
    have hy : (d.yExtension a (rawLift d a)).re= -d.N.eval a := by linarith [hr]
    rw [hy] at hs
    nlinarith [sq_nonneg (d.N.eval a)]

theorem Derivation.sound (n : NumbersAlgebra D) (hm : n.phaseValue=(Real.pi : ℂ)*I)
    {c : Claim} (hc : Derivation n c) : c.Holds n := by
  induction hc with
  | leftTail p hp =>
    have hh := rawPhase_gap_value_of_limit n.data n.certificate n.admissible
      n.phase_spec.1.continuousOn n.phase_spec.2.1
      (gapCell_convex n.data n.certificate n.admissible n.J p).isPreconnected
      (fun _ hx => hx.2.1) (fun _ hx iv hi hxo => hx.2.2 iv hi ⟨hxo.1.le,hxo.2.le⟩)
      (phase_tail_limits n hm).1 hp
    intro x hx
    have hv : (rawPhase n.data n.phase x).im= -Real.pi := by simpa using hh x hx
    change (rawPhase n.data n.phase x).im=labelValue (-2)
    rw [hv]
    norm_num [labelValue] <;> ring
  | rightTail p hp =>
    have hh := rawPhase_gap_value_of_limit n.data n.certificate n.admissible
      n.phase_spec.1.continuousOn n.phase_spec.2.1
      (gapCell_convex n.data n.certificate n.admissible n.J p).isPreconnected
      (fun _ hx => hx.2.1) (fun _ hx iv hi hxo => hx.2.2 iv hi ⟨hxo.1.le,hxo.2.le⟩)
      (phase_tail_limits n hm).2 hp
    intro x hx
    have hv : (rawPhase n.data n.phase x).im=Real.pi := by simpa using hh x hx
    change (rawPhase n.data n.phase x).im=labelValue 2
    rw [hv]
    norm_num [labelValue] <;> ring
  | charge p q k a m R pole previous hp hq ha hE hR hs hl hr ih =>
    let x := gapRepresentative n.data n.certificate n.J p
    have hx : x∈gapCell n.data n.certificate n.J p := gapRepresentative_mem n.data n.certificate n.J hp
    have hd := rawPhase_gap_difference_of_E_factor n.data n.certificate n.admissible
      n.phase_spec.1 n.phase_spec.2.1 ha hE hR pole (charge_unit n.data a pole hs)
      (gapCell_convex n.data n.certificate n.admissible n.J p).isPreconnected
      (gapCell_convex n.data n.certificate n.admissible n.J q).isPreconnected
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.1)
      (fun _ hz iv hi hxo => hz.2.2 iv hi ⟨hxo.1.le,hxo.2.le⟩)
      (fun _ hz iv hi hxo => hz.2.2 iv hi ⟨hxo.1.le,hxo.2.le⟩) hl hr
    intro y hy
    have hxy := hd x hx y hy
    have hv := ih x hx
    cases pole <;> simp [labelValue] at hv hxy ⊢ <;> push_cast <;> linarith
  | pointFromGap p k a previous ha hu ih =>
    exact rawPhase_gap_closure_value n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1
      (G := gapCell n.data n.certificate n.J p) (fun _ hx => hx.2.1) ha hu ih
  | gapFromPoint p k a previous hp ha hu ih =>
    let q := gapRepresentative n.data n.certificate n.J p
    have hq : q∈gapCell n.data n.certificate n.J p := gapRepresentative_mem n.data n.certificate n.J hp
    have hv := rawPhase_constant_on_gap n.data n.certificate n.admissible
      n.phase_spec.1.continuousOn n.phase_spec.2.1
      (gapCell_convex n.data n.certificate n.admissible n.J p).isPreconnected
      (fun _ hx => hx.2.1) (fun _ hx iv hi hxo => hx.2.2 iv hi ⟨hxo.1.le,hxo.2.le⟩) hq
    have he := rawPhase_gap_closure_value n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1
      (G := gapCell n.data n.certificate n.J p) (fun _ hx => hx.2.1) ha hu hv
    intro x hx
    exact (hv x hx).trans (he.symm.trans ih)
  | bandFromPoint iv q t k upward previous hi hlr hq ht hs ih =>
    have hqk : (rawPhase n.data n.phase q).im=(k : ℝ)*Real.pi := by
      rw [ih]
      simp only [labelValue,Int.cast_mul,Int.cast_ofNat]
      ring
    have hs' : if upward then 0<bandAlgebraicSine n.data k t else bandAlgebraicSine n.data k t<0 := by
      simpa only [algebraicSine_eq] using hs
    have hh := n.certificate.phase_strip_of_algebraic_sample n.admissible n.endpoints_uncharged
      n.phase_spec.1.continuousOn n.phase_spec.2.1 hi hlr hq k hqk upward ht hs'
    cases upward
    · intro x hx
      have hv := hh x hx
      dsimp only [Claim.Holds,stripLower]
      push_cast
      constructor <;> linarith [hv.1,hv.2]
    · exact hh
  | pointFromBand iv a k upper previous hi hlr ha hzero hs ih =>
    have hbase := n.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi
    have hre := n.certificate.phase_real_closed n.admissible n.endpoints_uncharged
      n.phase_spec.1.continuousOn n.phase_spec.2.1 hi hlr a ha
    have he := raw_exponential n (hbase ha)
    have hsin := congrArg Complex.im he
    simp only [Complex.exp_im,hre,Real.exp_zero,one_mul,hzero] at hsin
    have hcos := congrArg Complex.re he
    simp only [Complex.exp_re,hre,Real.exp_zero,one_mul] at hcos
    have hcont := Complex.continuous_im.comp_continuousOn
      ((rawPhase_continuousOn n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1).mono hbase)
    have hc : if upper then Real.cos ((rawPhase n.data n.phase a).im)*Real.cos ((k : ℝ)*Real.pi)<0
        else 0<Real.cos ((rawPhase n.data n.phase a).im)*Real.cos ((k : ℝ)*Real.pi) := by
      rw [hcos,Real.cos_int_mul_pi]
      simpa only [algebraicParity,mul_comm] using hs
    obtain ⟨m,hm'⟩ := Real.sin_eq_zero_iff.mp hsin
    have hv := endpoint_value_of_strip_and_cos hlr hcont ha k ih ⟨m,hm'.symm⟩ upper hc
    dsimp only [Function.comp_def] at hv
    change (rawPhase n.data n.phase a).im=labelValue (2*stripEnd k upper)
    rw [hv]
    cases upper <;> simp [labelValue,stripEnd] <;> ring

#print axioms Derivation.sound

end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.PhaseChain
