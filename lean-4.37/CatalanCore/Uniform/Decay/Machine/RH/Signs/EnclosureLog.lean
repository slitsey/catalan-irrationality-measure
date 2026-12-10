module

public import CatalanCore.Carried.PlanarSeparation.Analysis.Complex.ContinuousLog.Basic
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Hull

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Complex TauCeti

theorem continuousOn_clog_closedUpper_nonzero :
    ContinuousOn Complex.log {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  intro z hz
  by_cases hs : z ∈ Complex.slitPlane
  · exact (continuousAt_id.clog hs).continuousWithinAt
  · have him : z.im = 0 := by
      by_contra hh
      exact hs (Complex.mem_slitPlane_iff.mpr (Or.inr hh))
    have hre : z.re < 0 := by
      have hnon : ¬ 0 < z.re := fun hh => hs (Complex.mem_slitPlane_iff.mpr (Or.inl hh))
      have hne : z.re ≠ 0 := by
        intro he
        apply hz.2
        exact Complex.ext he him
      exact lt_of_le_of_ne (le_of_not_gt hnon) hne
    exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre him).mono (fun _ h => h.1)

/-- Two continuous logarithms along an interval have the same increment. -/
theorem log_lift_increment {f u v : ℝ → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Icc (0 : ℝ) 1))
    (heu : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (u t) = f t)
    (hev : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (v t) = f t)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    u 1 - v 1 = u 0 - v 0 := by
  apply eq_of_isPreconnected_of_forall_exp_eq_one
    (isPreconnected_Icc.image (fun t => u t - v t) (hu.sub hv))
  · rintro w ⟨t, ht, rfl⟩
    rw [Complex.exp_sub, heu t ht, hev t ht, div_self (hne t ht)]
  · exact mem_image_of_mem _ (by constructor <;> norm_num)
  · exact mem_image_of_mem _ (by constructor <;> norm_num)

/-- The upper path and its reflection obstruct a logarithm around every real
point strictly between their endpoints. No simplicity assumption is required. -/
theorem no_log_on_reflected_upper_path {c : ℝ → ℂ} (hc : Continuous c)
    {a b x y : ℝ} (hya : y < a) (hax : a < x) (hxb : x < b)
    (h0 : c 0 = b) (h1 : c 1 = a)
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (c t).im) :
    ¬ HasContinuousLogOn (fun z : ℂ => (z - x) / (z - y))
      (c '' Icc (0 : ℝ) 1 ∪ (fun t => star (c t)) '' Icc (0 : ℝ) 1) := by
  let S : Set ℝ := Icc 0 1
  let f : ℂ → ℂ := fun z => (z - x) / (z - y)
  have havoid (w : ℝ) (hw : w < a ∨ a < w ∧ w < b) :
      ∀ t ∈ S, c t ≠ w := by
    intro t ht he
    by_cases ht0 : t = 0
    · subst t
      rw [h0] at he
      have hh : b = w := by exact_mod_cast he
      rcases hw with hw | hw <;> linarith
    by_cases ht1 : t = 1
    · subst t
      rw [h1] at he
      have hh : a = w := by exact_mod_cast he
      rcases hw with hw | hw <;> linarith
    have hi := hup t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    have hh : (0 : ℝ) < 0 := by simpa only [he, Complex.ofReal_im] using hi
    exact (lt_irrefl (0 : ℝ)) hh
  have hny := havoid y (Or.inl hya)
  have hnx := havoid x (Or.inr ⟨hax, hxb⟩)
  have hfc : ContinuousOn (fun t => f (c t)) S :=
    ((hc.continuousOn.sub continuousOn_const).div (hc.continuousOn.sub continuousOn_const)
      (fun t ht => sub_ne_zero.mpr (hny t ht)))
  have hfn : ∀ t ∈ S, f (c t) ≠ 0 := fun t ht =>
    div_ne_zero (sub_ne_zero.mpr (hnx t ht)) (sub_ne_zero.mpr (hny t ht))
  have hfup : ∀ t ∈ S, 0 ≤ (f (c t)).im := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t; simp [f, h0, Complex.div_im]
    by_cases ht1 : t = 1
    · subst t; simp [f, h1, Complex.div_im]
    have hi := hup t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    dsimp [f]
    rw [Complex.div_im]
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re, Complex.ofReal_re]
    rw [← sub_div]
    apply div_nonneg
    · nlinarith
    · exact Complex.normSq_nonneg _
  have hLc : ContinuousOn (fun t => Complex.log (f (c t))) S :=
    continuousOn_clog_closedUpper_nonzero.comp hfc (fun t ht => ⟨hfup t ht, hfn t ht⟩)
  have hconjf (z : ℂ) : f (star z) = star (f z) := by simp [f]
  rw [TauCeti.hasContinuousLogOn_iff]
  rintro ⟨H, hHc, hHe0⟩
  have hHe : EqOn (fun z => Complex.exp (H z)) f
      (c '' Icc (0 : ℝ) 1 ∪ (fun t => star (c t)) '' Icc (0 : ℝ) 1) := fun z hz => hHe0 z hz
  have hHup : ContinuousOn (fun t => H (c t)) S :=
    hHc.comp hc.continuousOn (fun t ht => Or.inl (mem_image_of_mem c ht))
  have hHlow : ContinuousOn (fun t => H (star (c t))) S :=
    hHc.comp (Complex.continuous_conj.comp hc).continuousOn
      (fun t ht => Or.inr (mem_image_of_mem _ ht))
  have hplus := log_lift_increment hHup hLc
    (fun t ht => hHe (Or.inl (mem_image_of_mem c ht)))
    (fun t ht => Complex.exp_log (hfn t ht)) hfn
  have hminus := log_lift_increment hHlow (Complex.continuous_conj.comp_continuousOn hLc)
    (fun t ht => (hHe (Or.inr (mem_image_of_mem _ ht))).trans (hconjf (c t)))
    (fun t ht => by rw [Function.comp_apply, Complex.exp_conj, Complex.exp_log (hfn t ht), starRingEnd_apply])
    (fun t ht => by simpa using hfn t ht)
  have hf0 : f (c 0) = (((b - x) / (b - y) : ℝ) : ℂ) := by simp [f, h0, Complex.div_im]
  have hf1 : f (c 1) = (((a - x) / (a - y) : ℝ) : ℂ) := by simp [f, h1, Complex.div_im]
  have hp0 : 0 < (b - x) / (b - y) := div_pos (sub_pos.mpr hxb) (by linarith)
  have hn1 : (a - x) / (a - y) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hax) (sub_pos.mpr hya)
  have hi0 : (Complex.log (f (c 0))).im = 0 := by
    rw [hf0, Complex.log_im, Complex.arg_ofReal_of_nonneg hp0.le]
  have hi1 : (Complex.log (f (c 1))).im = Real.pi := by
    rw [hf1, Complex.log_im, Complex.arg_ofReal_of_neg hn1]
  have he0 : star (c 0) = c 0 := by simp [h0]
  have he1 : star (c 1) = c 1 := by simp [h1]
  have hp := congrArg Complex.im hplus
  have hm := congrArg Complex.im hminus
  simp only [Function.comp_apply, he0, he1, Complex.sub_im, Complex.conj_im, hi0, hi1] at hp hm
  linarith [Real.pi_pos]

end CatalanCore.Uniform.Decay.Machine.RH



