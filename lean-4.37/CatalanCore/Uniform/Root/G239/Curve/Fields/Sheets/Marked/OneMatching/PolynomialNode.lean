module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.OtherRoots
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.NodeBranches

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Polynomial

noncomputable def polynomialNodeBlowup (c : Fin 5 → ℂ[X]) (z y : ℂ) (p : ℂ × ℂ) : ℂ :=
  let q := translatedCoefficients c y
  (Polynomial.taylor z (q 0)).divX.divX.eval p.1 +
    (Polynomial.taylor z (q 1)).divX.eval p.1*p.2 +
    (q 2).eval (z+p.1)*p.2^2 + p.1*(q 3).eval (z+p.1)*p.2^3 +
    p.1^2*(q 4).eval (z+p.1)*p.2^4

theorem polynomialNodeBlowup_analytic (c : Fin 5 → ℂ[X]) (z y : ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (polynomialNodeBlowup c z y) p := by
  let q := translatedCoefficients c y
  have h0 : AnalyticAt ℂ (fun p : ℂ × ℂ => (Polynomial.taylor z (q 0)).divX.divX.eval p.1) p :=
    ((Polynomial.taylor z (q 0)).divX.divX.differentiable.analyticAt p.1).comp analyticAt_fst
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => (Polynomial.taylor z (q 1)).divX.eval p.1) p :=
    ((Polynomial.taylor z (q 1)).divX.differentiable.analyticAt p.1).comp analyticAt_fst
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => z+p.1) p := analyticAt_const.add analyticAt_fst
  have h2 := ((q 2).differentiable.analyticAt (z+p.1)).comp (f := fun p : ℂ × ℂ => z+p.1) ha
  have h3 := ((q 3).differentiable.analyticAt (z+p.1)).comp (f := fun p : ℂ × ℂ => z+p.1) ha
  have h4 := ((q 4).differentiable.analyticAt (z+p.1)).comp (f := fun p : ℂ × ℂ => z+p.1) ha
  exact (((h0.add (h1.mul analyticAt_snd)).add (h2.mul (analyticAt_snd.pow 2))).add
    ((analyticAt_fst.mul h3).mul (analyticAt_snd.pow 3))).add
      (((analyticAt_fst.pow 2).mul h4).mul (analyticAt_snd.pow 4))

theorem polynomialNodeBlowup_identity (c : Fin 5 → ℂ[X]) {z y : ℂ}
    (h0 : (quarticFamily c z).eval y=0)
    (hy : (quarticFamily c z).derivative.eval y=0)
    (ht : deriv (fun t => (quarticFamily c t).eval y) z=0) (t v : ℂ) :
    (quarticFamily c (z+t)).eval (y+t*v)=t^2*polynomialNodeBlowup c z y (t,v) := by
  let q := translatedCoefficients c y
  obtain ⟨hq0,hq1,hqt⟩ := translated_node_coefficients c z y h0 hy ht
  have he0 := polynomial_taylor_double (q 0) z hq0 hqt t
  have he1 := polynomial_taylor_simple (q 1) z hq1 t
  rw [← translated_family_eval,quarticFamily_eval]
  change (q 4).eval (z+t)*(t*v)^4+(q 3).eval (z+t)*(t*v)^3+
    (q 2).eval (z+t)*(t*v)^2+(q 1).eval (z+t)*(t*v)+(q 0).eval (z+t)=_
  rw [he0,he1]
  dsimp only [polynomialNodeBlowup]
  ring

theorem polynomialNodeBlowup_tangent (c : Fin 5 → ℂ[X]) (z y v : ℂ) :
    2*polynomialNodeBlowup c z y (0,v)=
      (translatedCoefficients c y 0).derivative.derivative.eval z+
      2*(translatedCoefficients c y 1).derivative.eval z*v+
      2*(translatedCoefficients c y 2).eval z*v^2 := by
  let q := translatedCoefficients c y
  have h0 := polynomial_taylor_second (q 0) z
  have h1 : (Polynomial.taylor z (q 1)).divX.eval 0=(q 1).derivative.eval z := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_divX]
    norm_num only [Nat.zero_add]
    rw [Polynomial.taylor_coeff_one]
  dsimp only [polynomialNodeBlowup]
  simp only [add_zero,zero_mul,zero_pow (by norm_num : 2 ≠ 0)]
  linear_combination h0+2*v*h1

theorem polynomialNodeBlowup_deriv (c : Fin 5 → ℂ[X]) (z y v : ℂ) :
    deriv (fun s : ℂ => polynomialNodeBlowup c z y (0,s)) v=
      (translatedCoefficients c y 1).derivative.eval z+
        2*(translatedCoefficients c y 2).eval z*v := by
  let q := translatedCoefficients c y
  have he : (fun s : ℂ => polynomialNodeBlowup c z y (0,s))=
      fun s => ((q 0).derivative.derivative.eval z+
        2*(q 1).derivative.eval z*s+2*(q 2).eval z*s^2)/2 := by
    funext s
    have hh := polynomialNodeBlowup_tangent c z y s
    linear_combination hh/2
  rw [he]
  have hd := (((hasDerivAt_const v ((q 0).derivative.derivative.eval z)).add
    ((hasDerivAt_id v).const_mul (2*(q 1).derivative.eval z))).add
      (((hasDerivAt_id v).pow 2).const_mul (2*(q 2).eval z))).div_const 2
  have hd' : HasDerivAt
      (fun s : ℂ => ((q 0).derivative.derivative.eval z+
        2*(q 1).derivative.eval z*s+2*(q 2).eval z*s^2)/2)
      ((q 1).derivative.eval z+2*(q 2).eval z*v) v := by
    convert hd using 1
    · funext s
      simp only [Pi.add_apply,Pi.pow_apply,id_eq]
    · norm_num [id_eq] <;> ring
  exact hd'.deriv

theorem polynomial_node_branch (c : Fin 5 → ℂ[X]) {z y v : ℂ}
    (h0 : (quarticFamily c z).eval y=0)
    (hy : (quarticFamily c z).derivative.eval y=0)
    (ht : deriv (fun t => (quarticFamily c t).eval y) z=0)
    (hv : 2*(translatedCoefficients c y 2).eval z*v^2+
      2*(translatedCoefficients c y 1).derivative.eval z*v+
      (translatedCoefficients c y 0).derivative.derivative.eval z=0)
    (hs : 2*(translatedCoefficients c y 2).eval z*v+
      (translatedCoefficients c y 1).derivative.eval z ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0=y ∧ HasDerivAt f v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), (quarticFamily c (z+t)).eval (f t)=0 := by
  have hB : polynomialNodeBlowup c z y (0,v)=0 := by
    have hh := polynomialNodeBlowup_tangent c z y v
    linear_combination (hh+hv)/2
  have hBs : deriv (fun s : ℂ => polynomialNodeBlowup c z y (0,s)) v ≠ 0 := by
    rw [polynomialNodeBlowup_deriv,add_comm]
    exact hs
  obtain ⟨s,hsa,hs0,hroot,_⟩ := exists_analytic_root
    (polynomialNodeBlowup_analytic c z y (0,v)) hB hBs
  refine ⟨fun t => y+t*s t,analyticAt_const.add (analyticAt_id.mul hsa),by simp,?_,?_⟩
  · simpa only [hs0,id_eq,Pi.mul_apply,one_mul,zero_mul,add_zero] using
      (((hasDerivAt_id (0 : ℂ)).mul hsa.differentiableAt.hasDerivAt).const_add y)
  · filter_upwards [hroot] with t htroot
    rw [polynomialNodeBlowup_identity c h0 hy ht t (s t),htroot,mul_zero]

theorem polynomial_node_branches (c : Fin 5 → ℂ[X]) {z y : ℂ}
    (h0 : (quarticFamily c z).eval y=0)
    (hy : (quarticFamily c z).derivative.eval y=0)
    (ht : deriv (fun t => (quarticFamily c t).eval y) z=0)
    (hyy : 2*(translatedCoefficients c y 2).eval z ≠ 0)
    (hH : 2*(translatedCoefficients c y 2).eval z*
      (translatedCoefficients c y 0).derivative.derivative.eval z-
      ((translatedCoefficients c y 1).derivative.eval z)^2 ≠ 0) :
    ∃ f g : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧ f 0=y ∧ g 0=y ∧
      deriv f 0 ≠ deriv g 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
        (quarticFamily c (z+t)).eval (f t)=0 ∧ (quarticFamily c (z+t)).eval (g t)=0 := by
  obtain ⟨v,u,hvu,hv,hu,hvd,hud⟩ := two_simple_tangents
    (2*(translatedCoefficients c y 2).eval z)
    ((translatedCoefficients c y 1).derivative.eval z)
    ((translatedCoefficients c y 0).derivative.derivative.eval z) hyy hH
  obtain ⟨f,hfa,hf0,hfd,hfr⟩ := polynomial_node_branch c h0 hy ht hv hvd
  obtain ⟨g,hga,hg0,hgd,hgr⟩ := polynomial_node_branch c h0 hy ht hu hud
  exact ⟨f,g,hfa,hga,hf0,hg0,by simpa only [hfd.deriv,hgd.deriv] using hvu,hfr.and hgr⟩

#print axioms polynomial_node_branches

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
