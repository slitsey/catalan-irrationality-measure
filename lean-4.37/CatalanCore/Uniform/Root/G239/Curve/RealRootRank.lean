/-
The continuous implicit-root construction below is adapted from
Fields/Sheets/Implicit.lean, whose source is TauCeti/Analysis/Analytic/Inverse.lean.
Copyright (c) 2026 The Tau Ceti contributors. Released under the Apache 2.0 license.
No Tau Ceti module is imported.
-/
module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RealRootRankCore
open Filter Topology Set Complex Polynomial Metric CatalanMeasure.Parametric
attribute [local fun_prop] analyticAt_fst analyticAt_snd
noncomputable def realRootRank {P : Parameters} (d : AlgebraicData P) (x y : ℝ) : ℕ :=
  Set.ncard {r : ℝ | d.G r x = 0 ∧ r < y}

theorem quartic_analytic {P : Parameters} (d : AlgebraicData P) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => d.G v.2 v.1) p := by
  simp only [AlgebraicData.G, AlgebraicData.GPolynomial, AlgebraicData.N2,
    AlgebraicData.N3, AlgebraicData.N4, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  fun_prop

theorem quartic_conjugation {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    star (d.G y z) = d.G (star y) (star z) := by
  simp [AlgebraicData.G, AlgebraicData.GPolynomial, AlgebraicData.N2,
    AlgebraicData.N3, AlgebraicData.N4, map_add, map_sub, map_mul, map_pow]

theorem continuous_local_root {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hroot : d.G y z = 0) (hsimple : d.Gy y z ≠ 0) :
    ∃ f : ℂ → ℂ, ContinuousAt f z ∧ f z = y ∧
      (∀ᶠ t in 𝓝 z, d.G (f t) t = 0) ∧
      ∀ᶠ v in 𝓝 (z,y), d.G v.2 v.1 = 0 ↔ f v.1 = v.2 := by
  let F : ℂ × ℂ → ℂ := fun q => d.G q.2 q.1
  have hF : AnalyticAt ℂ F (z,y) := quartic_analytic d (z,y)
  have dfu := hF.hasStrictFDerivAt
  have hder : deriv (fun w => F (z,w)) y ≠ 0 := by
    simpa only [F,AlgebraicData.Gy,AlgebraicData.G,Polynomial.deriv] using hsimple
  have hpartial : fderiv ℂ F (z,y) ∘L .inr ℂ ℂ ℂ =
      ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 _ hder) := by
    have hd : HasFDerivAt (fun w => F (z,w)) (fderiv ℂ F (z,y) ∘L .inr ℂ ℂ ℂ) y :=
      hF.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right z y)
    ext
    simp [hd.hasDerivAt.deriv]
  have hi : (fderiv ℂ F (z,y) ∘L .inr ℂ ℂ ℂ).IsInvertible := ⟨_,hpartial.symm⟩
  let g := dfu.implicitFunctionOfProdDomain hi
  have ht : Tendsto g (𝓝 z) (𝓝 y) := dfu.tendsto_implicitFunctionOfProdDomain hi
  have hg0 : g z = y := eq_of_tendsto_nhds ht
  refine ⟨g,?_,hg0,?_,?_⟩
  · change Tendsto g (𝓝 z) (𝓝 (g z))
    rw [hg0]
    exact ht
  · simpa only [F,hroot,sub_zero] using dfu.eventually_apply_implicitFunctionOfProdDomain hi
  · simpa only [F,hroot,sub_zero,eq_comm] using dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi

theorem quartic_degree_le {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    (d.GPolynomial z).natDegree ≤ 4 := by
  unfold AlgebraicData.GPolynomial
  compute_degree

theorem coefficient_continuous {P : Parameters} (d : AlgebraicData P) (i : ℕ) :
    Continuous (fun z : ℂ => (d.GPolynomial z).coeff i) := by
  simp only [AlgebraicData.GPolynomial,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
  unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4
  split_ifs <;> fun_prop

theorem local_enumeration {P : Parameters} (d : AlgebraicData P) {z : ℂ}
    (hd : (d.GPolynomial z).natDegree = 4) (hs : (d.GPolynomial z).Separable) :
    ∃ f : Fin 4 → ℂ → ℂ, (∀ i, ContinuousAt (f i) z) ∧
      ∀ᶠ t in 𝓝 z, Function.Injective (fun i => f i t) ∧
        ∀ w : ℂ, d.G w t = 0 ↔ ∃ i, f i t = w := by
  classical
  have hcard : (d.GPolynomial z).roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),IsAlgClosed.card_roots_eq_natDegree,hd]
  let E := (d.GPolynomial z).roots.toFinset.equivFinOfCardEq hcard
  let r : Fin 4 → ℂ := fun i => E.symm i
  have hr : Function.Injective r := Subtype.val_injective.comp E.symm.injective
  have hroot (i : Fin 4) : d.G (r i) z = 0 := by
    simpa only [AlgebraicData.G,Polynomial.IsRoot.def,r] using (mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp (E.symm i).property)
  have hsimple (i : Fin 4) : d.Gy (r i) z ≠ 0 := by
    have ha : Polynomial.aeval (r i) (d.GPolynomial z) = 0 := by
      simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.G] using hroot i
    simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.Gy] using hs.aeval_derivative_ne_zero ha
  choose f hfc hf0 hfr hfu using fun i => continuous_local_root d (hroot i) (hsimple i)
  have hinj : ∀ᶠ t in 𝓝 z, Function.Injective (fun i => f i t) := by
    simp only [Function.injective_iff_pairwise_ne,Pairwise,Function.onFun,eventually_all]
    intro i j hij
    exact ((hfc i).ne_iff_eventually_ne (hfc j)).mp (by simpa only [hf0] using hr.ne hij)
  have hroots : ∀ᶠ t in 𝓝 z, ∀ i, d.G (f i t) t = 0 := eventually_all.mpr hfr
  have hlead : (d.GPolynomial z).coeff 4 ≠ 0 := by
    rw [← hd]
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hs.ne_zero
  have hdegree : ∀ᶠ t in 𝓝 z, (d.GPolynomial t).natDegree = 4 := by
    filter_upwards [(coefficient_continuous d 4).continuousAt.eventually (isOpen_ne.mem_nhds hlead)] with t ht
    exact natDegree_eq_of_le_of_coeff_ne_zero (quartic_degree_le d t) ht
  refine ⟨f,hfc,?_⟩
  filter_upwards [hinj,hroots,hdegree] with t hi hroots hd
  refine ⟨hi,?_⟩
  let S : Finset ℂ := Finset.univ.image (fun i => f i t)
  have hS : S.card = 4 := by rw [Finset.card_image_of_injective _ hi]; simp
  have hSn : ∀ w ∈ S, (d.GPolynomial t).eval w = 0 := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    simpa only [AlgebraicData.G] using hroots i
  have hp : d.GPolynomial t ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  have heq := roots_eq_of_natDegree_le_card_of_ne_zero hSn (by rw [hd,hS]) hp
  intro w
  change (d.GPolynomial t).IsRoot w ↔ _
  rw [← mem_roots hp,heq]
  simp only [S,Finset.mem_val,Finset.mem_image,Finset.mem_univ,true_and]

theorem roots_eventually_equal {P : Parameters} (d : AlgebraicData P) {α : Type*} {l : Filter α}
    {b r s : α → ℂ} {z y : ℂ} (hb : Tendsto b l (𝓝 z))
    (hr : Tendsto r l (𝓝 y)) (hs : Tendsto s l (𝓝 y))
    (hroot : d.G y z = 0) (hsimple : d.Gy y z ≠ 0)
    (hrr : ∀ᶠ a in l, d.G (r a) (b a) = 0)
    (hss : ∀ᶠ a in l, d.G (s a) (b a) = 0) : ∀ᶠ a in l, r a = s a := by
  obtain ⟨f,hfa,hf0,hfr,huniq⟩ := continuous_local_root d hroot hsimple
  filter_upwards [(hb.prodMk_nhds hr).eventually huniq,(hb.prodMk_nhds hs).eventually huniq,hrr,hss]
    with a h1 h2 hr hs
  exact (h1.mp hr).symm.trans (h2.mp hs)

theorem real_root_germ_real {P : Parameters} (d : AlgebraicData P) {x : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousAt f (x : ℂ)) (hroot : ∀ᶠ z in 𝓝 (x : ℂ), d.G (f z) z = 0)
    (hs : d.Gy (f x) x ≠ 0) (hreal : (f x).im = 0) :
    ∀ᶠ t : ℝ in 𝓝 x, (f t).im = 0 := by
  have hstar : star (f x) = f x := by apply Complex.ext <;> simp [hreal]
  have hb := Complex.continuous_ofReal.tendsto x
  have ht := hf.tendsto.comp hb
  have hst : Tendsto (fun t : ℝ => star (f t)) (𝓝 x) (𝓝 (f x)) := by
    simpa only [hstar,Function.comp_def] using (continuous_star.tendsto (f x)).comp ht
  have hrr := hb.eventually hroot
  have hss : ∀ᶠ t : ℝ in 𝓝 x, d.G (star (f t)) t = 0 := by
    filter_upwards [hrr] with t ht
    have hh := quartic_conjugation d (f t) (t : ℂ)
    simpa only [show star (t : ℂ) = (t : ℂ) by simp,star_zero] using hh.symm.trans (congrArg star ht)
  have he := roots_eventually_equal d hb ht hst (mem_of_mem_nhds hroot) hs hrr hss
  filter_upwards [he] with t ht
  have hi := congrArg Complex.im ht
  simp only [Function.comp_def,Complex.star_def,Complex.conj_im] at hi
  linarith

theorem real_root_germ_reality_stable {P : Parameters} (d : AlgebraicData P) {x : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousAt f (x : ℂ)) (hroot : ∀ᶠ z in 𝓝 (x : ℂ), d.G (f z) z = 0)
    (hs : d.Gy (f x) x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 x, (f t).im = 0 ↔ (f x).im = 0 := by
  by_cases hr : (f x).im = 0
  · filter_upwards [real_root_germ_real d hf hroot hs hr] with t ht
    exact ⟨fun _ => hr,fun _ => ht⟩
  · have hn := (Complex.continuous_im.continuousAt.comp hf |>.comp Complex.continuous_ofReal.continuousAt).eventually (isOpen_ne.mem_nhds hr)
    filter_upwards [hn] with t ht
    exact iff_of_false ht hr
theorem order_eventually_stable {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hne : a ≠ b) :
    ∀ᶠ t in l, f t < g t ↔ a < b := by
  rcases lt_or_gt_of_ne hne with h | h
  · have ht := (hf.prodMk_nhds hg).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds h)
    filter_upwards [ht] with t ht
    exact iff_of_true ht h
  · have ht := (hg.prodMk_nhds hf).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds h)
    filter_upwards [ht] with t ht
    exact iff_of_false (not_lt_of_gt ht) (not_lt_of_gt h)
theorem realRootRank_eq_index_count {P : Parameters} (d : AlgebraicData P) (x b : ℝ)
    (r : Fin 4 → ℂ) (hi : Function.Injective r)
    (hr : ∀ w : ℂ, d.G w x = 0 ↔ ∃ i, r i = w) :
    realRootRank d x b = Set.ncard {i : Fin 4 | (r i).im = 0 ∧ (r i).re < b} := by
  let A : Set (Fin 4) := {i | (r i).im = 0 ∧ (r i).re < b}
  have he : {w : ℝ | d.G w x = 0 ∧ w < b} = (fun i => (r i).re) '' A := by
    ext w
    constructor
    · rintro ⟨hw,hwlt⟩
      obtain ⟨i,he⟩ := (hr w).mp hw
      exact ⟨i,by simp only [A,he,Complex.ofReal_im,Complex.ofReal_re,Set.mem_setOf_eq,true_and]; exact hwlt,
        by simp only [he,Complex.ofReal_re]⟩
    · rintro ⟨i,hi,rfl⟩
      have hri : r i = ((r i).re : ℂ) := by apply Complex.ext <;> simp [hi.1]
      exact ⟨(hr _).mpr ⟨i,hri⟩,hi.2⟩
  have hinj : Set.InjOn (fun i => (r i).re) A := by
    intro i hiA j hjA he
    apply hi
    apply Complex.ext he
    exact hiA.1.trans hjA.1.symm
  simpa only [realRootRank,he,A] using hinj.ncard_image
theorem real_root_rank_eventually {P : Parameters} (d : AlgebraicData P) {J : Set ℝ} {x : ℝ}
    (hd : (d.GPolynomial x).natDegree = 4) (hsep : (d.GPolynomial x).Separable)
    (r : ℝ → ℝ) (hc : ContinuousWithinAt r J x) (hroot : ∀ t ∈ J, d.G (r t) t = 0)
    (hx : x ∈ J) : ∀ᶠ t in 𝓝[J] x, realRootRank d t (r t) = realRootRank d x (r x) := by
  classical
  obtain ⟨f,hfc,henum⟩ := local_enumeration d hd hsep
  have hf0 := henum.self_of_nhds
  have hfr (i : Fin 4) : ∀ᶠ z in 𝓝 (x : ℂ), d.G (f i z) z = 0 := by
    filter_upwards [henum] with z hz
    exact (hz.2 _).mpr ⟨i,rfl⟩
  have hfs (i : Fin 4) : d.Gy (f i x) x ≠ 0 := by
    have hh := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ)
      (by simpa only [AlgebraicData.G,Set.mem_setOf_eq,Polynomial.eval₂_id] using mem_of_mem_nhds (hfr i))
    simpa only [AlgebraicData.Gy,Polynomial.eval₂_id] using hh
  obtain ⟨a,ha⟩ := (hf0.2 ((r x : ℝ) : ℂ)).mp (hroot x hx)
  have hb : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[J] x) (𝓝 (x : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrr : Tendsto (fun t : ℝ => (r t : ℂ)) (𝓝[J] x) (𝓝 (r x : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hft : Tendsto (fun t : ℝ => f a t) (𝓝[J] x) (𝓝 (r x : ℂ)) := by
    simpa only [ha,Function.comp_def] using (hfc a).tendsto.comp hb
  have hR : ∀ᶠ t in 𝓝[J] x, d.G (r t) t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hroot t ht
  have heq : ∀ᶠ t in 𝓝[J] x, (r t : ℂ) = f a t := by
    have hh := roots_eventually_equal d hb hrr hft (hroot x hx)
      (by simpa only [ha] using hfs a) hR (hb.eventually (hfr a))
    simpa only [Function.comp_def] using hh
  have hre (i : Fin 4) : ∀ᶠ t : ℝ in 𝓝[J] x, (f i t).im = 0 ↔ (f i x).im = 0 :=
    (real_root_germ_reality_stable d (hfc i) (hfr i) (hfs i)).filter_mono nhdsWithin_le_nhds
  have hpred (i : Fin 4) : ∀ᶠ t : ℝ in 𝓝[J] x,
      ((f i t).im = 0 ∧ (f i t).re < r t) ↔ ((f i x).im = 0 ∧ (f i x).re < r x) := by
    by_cases him : (f i x).im = 0
    · by_cases hia : i = a
      · subst i
        filter_upwards [heq] with t ht
        simp only [← ht,ha,Complex.ofReal_im,Complex.ofReal_re,lt_self_iff_false,and_false]
      · have hne : (f i x).re ≠ r x := by
          intro he
          apply hia
          apply hf0.1
          change f i (x : ℂ) = f a (x : ℂ)
          rw [ha]
          apply Complex.ext he
          simpa only [Complex.ofReal_im] using him
        have hfi : Tendsto (fun t : ℝ => (f i t).re) (𝓝[J] x) (𝓝 (f i x).re) := by
          simpa only [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp ((hfc i).tendsto.comp hb))
        filter_upwards [hre i,order_eventually_stable hfi hc hne] with t ht hr
        exact and_congr ht hr
    · filter_upwards [hre i] with t ht
      simp only [ht,him,false_and]
  filter_upwards [eventually_all.mpr hpred,hb.eventually henum] with t ht htEnum
  rw [realRootRank_eq_index_count d t (r t) (fun i => f i t) htEnum.1 htEnum.2,
    realRootRank_eq_index_count d x (r x) (fun i => f i x) hf0.1 hf0.2]
  congr 1
  ext i
  exact ht i
theorem real_root_rank_constant_core {P : Parameters} (d : AlgebraicData P) {J : Set ℝ}
    (hJ : Convex ℝ J) (hdegree : ∀ x ∈ J, (d.GPolynomial x).natDegree = 4)
    (hseparable : ∀ x ∈ J, (d.GPolynomial x).Separable)
    (r : ℝ → ℝ) (hc : ContinuousOn r J) (hr : ∀ x ∈ J, d.G (r x) x = 0)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    realRootRank d x (r x) = realRootRank d y (r y) := by
  letI : PreconnectedSpace J := Subtype.preconnectedSpace hJ.isPreconnected
  have hl : IsLocallyConstant (fun q : J => realRootRank d q (r q)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro q
    have he := real_root_rank_eventually d (hdegree q q.property) (hseparable q q.property)
      r (hc q q.property) hr q.property
    rw [nhdsWithin_eq_map_subtypeVal q.property] at he
    simpa only [Filter.eventually_map] using he
  exact hl.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
end CatalanCore.Uniform.Root.G239.Curve.RealRootRankCore

