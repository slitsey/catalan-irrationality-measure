module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Factors
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Integrals Set

theorem finite_radical_parameter_continuous {T : Type*} [TopologicalSpace T]
    (g : T → FiniteFactors) (roots : List (T → ℝ)) (atRoot : Bool)
    (hξ : Continuous (fun x => (g x).ξ)) (hη : Continuous (fun x => (g x).η))
    (hA : Continuous (fun x => (g x).A)) (hq : Continuous (fun x => (g x).q))
    (hηpos : ∀ x,0<(g x).η) (hApos : ∀ x,0<(g x).A)
    (hr : ∀ r∈roots,Continuous r)
    (hroots : ∀ x,(g x).roots=roots.map (fun r => r x))
    (hflag : ∀ x,(g x).atRoot=atRoot) (m : ℕ) {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    Continuous (fun x => (g x).radical m s) := by
  have hup : Continuous (fun x => upperTip (g x).ξ (g x).η) := by unfold upperTip; fun_prop
  have hlo : Continuous (fun x => lowerTip (g x).ξ (g x).η) := by unfold lowerTip; fun_prop
  have hp : Continuous (fun x => (g x).path m s) := by
    unfold FiniteFactors.path
    exact hup.fun_add (continuous_const.fun_mul ((Complex.continuous_ofReal.comp hq).sub hup))
  have ha : Continuous (fun x => Complex.sqrt ((g x).A:ℂ)) :=
    sqrt_comp_continuous_of_re_nonneg _ (Complex.continuous_ofReal.comp hA) (by intro x; simpa using (hApos x).le)
  have hd : Continuous (fun x => Complex.sqrt ((g x).q-upperTip (g x).ξ (g x).η)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply sqrt_continuousAt_of_im_ne_zero _ x ((Complex.continuous_ofReal.comp hq).sub hup).continuousAt
    simpa [upperTip] using neg_ne_zero.mpr (ne_of_gt (hηpos x))
  have he : Continuous (fun x => Complex.sqrt (upperTip (g x).ξ (g x).η-(g x).q)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply sqrt_continuousAt_of_im_ne_zero _ x (hup.sub (Complex.continuous_ofReal.comp hq)).continuousAt
    simpa [upperTip] using ne_of_gt (hηpos x)
  have hlow : Continuous (fun x => Complex.sqrt ((g x).path m s-lowerTip (g x).ξ (g x).η)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply sqrt_continuousAt_of_im_ne_zero _ x (hp.sub hlo).continuousAt
    have hi := finite_path_im_pos (g x) (hηpos x) m hs
    have him : 0<((g x).path m s-lowerTip (g x).ξ (g x).η).im := by
      simp only [Complex.sub_im,lowerTip,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,
        Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,zero_sub]
      linarith [hηpos x]
    exact ne_of_gt him
  have hrp := moving_realRootProduct_continuous roots (fun x => (g x).path m s) hp
    (fun x => finite_path_im_pos (g x) (hηpos x) m hs) hr
  have heif : Continuous (fun x => if atRoot then Complex.sqrt (upperTip (g x).ξ (g x).η-(g x).q) else 1) := by
    cases atRoot <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact continuous_const
    · exact he
  have hc := (((ha.fun_mul hd).fun_mul heif).fun_mul
    (continuous_const : Continuous (fun _ : T => Complex.sqrt (betaTipFactor m s:ℂ)))).fun_mul
    (continuous_const : Continuous (fun _ : T => if atRoot then Complex.sqrt (FiniteFactors.endpointFactor m s) else 1))
  have hfinal := (hc.fun_mul hlow).fun_mul hrp
  simpa only [FiniteFactors.radical,hflag,hroots] using hfinal

#print axioms finite_radical_parameter_continuous
end CatalanCore.Uniform.Decay.Machine.Direct
