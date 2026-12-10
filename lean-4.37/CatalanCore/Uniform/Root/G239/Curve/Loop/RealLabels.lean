module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.RowBands
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RealEndLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Meet
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.HardSeed
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Saturated

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve.LoopLabels
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_saturated_three {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∀ x ∈ e.interval 2, (y 3 x).re < (y 0 x).re := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hseed : ∃ x ∈ e.interval 2, (y 3 x).re < (y 0 x).re := by
    apply inverse_half_meeting_gap_seed hu hcb he.end_neg_one.1 he.end_neg_one.2.2
    intro x hx
    have hxI : x ∈ e.interval 1 := hx
    have hx0 : x ≠ 0 := by intro heq; subst x; linarith [hx.2]
    refine ⟨quartic_row_band h hy he x (Or.inl hxI),?_⟩
    simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 1 x hxI hx0 0).2
  have hx0 (x : ℝ) (hx : x ∈ e.interval 2) : x ≠ 0 := by
    have hh : x < e.cb := hx.2
    intro heq; subst x; linarith
  have hne (x : ℝ) (hx : x ∈ e.interval 2) : y 0 x ≠ y 3 x := by
    have hh : x < e.cb := hx.2
    exact SheetFields.interval_ne h hy 2 hx (hx0 x hx)
      (by intro heq; subst x; linarith [h.ca_between.1]) (by decide)
  obtain ⟨q,hq,hqpos⟩ := hseed
  exact hy.positive_trace_gap 2 (by simpa [Ends.interval] using (isPreconnected_Ioo : IsPreconnected (Ioo (-1) e.cb)))
    (fun x hx => hx) hx0 3 0 (by simp [Ends.sheet]) (by simp [Ends.sheet]) hne hq hqpos

theorem inverse_half_meeting_lower_seed {a c b : ℝ} {f g h : ℂ → ℂ}
    (hac : a<c) (hcb : c<b) (hm : MeetAt (-1/2) c f g) (hh : PoleAt 0 c h)
    (hband : ∀ x∈Ioo a c, 0<(g x).im ∧ star (f x)=g x) :
    ∃ x∈Ioo c b, (g x).re<(h x).re := by
  have hm' : MeetAt (-1/2) c (fun z => -g z) (fun z => -f z) := by
    obtain ⟨A,B,hA,hB,hB0,he⟩ := hm
    refine ⟨fun z => -A z,B,hA.neg,hB,hB0,?_⟩
    filter_upwards [he] with z hz hup
    obtain ⟨hf,hg⟩ := hz hup
    constructor
    · rw [hg]; ring
    · rw [hf]; ring
  have hh' : PoleAt 0 c (fun z => -h z) := by
    obtain ⟨H,hH,he⟩ := hh
    refine ⟨fun z => -H z,hH.neg,?_⟩
    filter_upwards [he] with z hz hup
    have hez := hz hup
    simp only [Complex.ofReal_zero,zero_div,zero_add] at hez ⊢
    rw [hez]
  have hb' : ∀ x∈Ioo a c, 0<(-f x).im ∧ star (-g x)=-f x := by
    intro x hx
    obtain ⟨hpos,hconj⟩ := hband x hx
    have hi := congrArg Complex.im hconj
    simp only [Complex.star_def,Complex.conj_im] at hi
    constructor
    · simp only [Complex.neg_im]; linarith
    · have hc := congrArg star hconj
      simpa only [star_star,star_neg] using congrArg Neg.neg hc.symm
  obtain ⟨x,hx,hpos⟩ := inverse_half_meeting_gap_seed hac hcb hm' hh' hb'
  refine ⟨x,hx,?_⟩
  change (-h x).re<(-g x).re at hpos
  simp only [Complex.neg_re] at hpos
  linarith

theorem quartic_three_above_two {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∀ x∈e.interval 2, (y 2 x).re<(y 3 x).re := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hseed : ∃ x∈e.interval 2, (y 2 x).re<(y 3 x).re := by
    apply inverse_half_meeting_lower_seed hu hcb he.end_neg_one.1 he.end_neg_one.2.2
    intro x hx
    have hx0 : x≠0 := by intro he; subst x; linarith [hx.2]
    refine ⟨quartic_row_band h hy he x (Or.inl hx),?_⟩
    simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 1 x hx hx0 0).2
  have hx0 (x : ℝ) (hx : x∈e.interval 2) : x≠0 := by
    intro he; subst x; linarith [hx.2]
  have hne (x : ℝ) (hx : x∈e.interval 2) : y 3 x≠y 2 x :=
    SheetFields.interval_ne h hy 2 hx (hx0 x hx)
      (by intro he; subst x; linarith [hx.2,h.ca_between.1]) (by decide)
  obtain ⟨q,hq,hpos⟩ := hseed
  exact hy.positive_trace_gap 2
    (by simpa [Ends.interval] using (isPreconnected_Ioo : IsPreconnected (Ioo (-1) e.cb)))
    (fun x hx => hx) hx0 2 3 (by simp [Ends.sheet]) (by simp [Ends.sheet]) hne hq hpos

theorem quartic_one_above_three {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∀ x∈e.interval 2, (y 3 x).re<(y 1 x).re := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  obtain ⟨A,B,hA,hB,hB0,hform⟩ := he.end_cb.1
  obtain ⟨H,hH,hHform⟩ := he.end_cb.2.2
  have hrest (q : Fin 4) (hq0 : q≠0) (hq1 : q≠1) : PoleAt 0 e.cb (y q) := by
    fin_cases q
    · exact (hq0 rfl).elim
    · exact (hq1 rfl).elim
    · exact he.end_cb.2.1
    · exact ⟨H,hH,hHform⟩
  obtain ⟨r,hr,hGy,hGyy,hGt⟩ := h.simple_ends e.cb (by simp)
  have hrA := EndsProof.simple_root_is_pair_limit h hy (by linarith) (by linarith)
    (by linarith) 0 1 hA hB hform hrest hr hGy hGt
  have hne : A e.cb≠H e.cb := by
    intro heq
    have hGyH : d.Gy (H e.cb) e.cb=0 := by rw [← heq,← hrA]; exact hGy
    have hroot : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0<z.im}] (e.cb:ℂ), d.G (H z) z=0 := by
      filter_upwards [hHform.filter_mono (EndsProof.upper_le_punctured_real e.cb),self_mem_nhdsWithin] with z hz him
      have hez := hz him.le
      simp only [Complex.ofReal_zero,zero_div,zero_add] at hez
      rw [← hez]
      exact hy.quartic 3 z him
    have hh := EndsProof.Gt_zero_of_differentiable_upper_root d hH.differentiableAt.hasDerivAt hGyH hroot
    apply hGt
    rwa [hrA,heq]
  have hp := pair_left_limits (a:=(-1)) hA hB hform
  have hq := pole_zero_left_limit (a:=(-1)) hH (by simpa only [Complex.ofReal_zero] using hHform)
  have hseed : ∃ x∈e.interval 2, (y 3 x).re<(y 1 x).re := by
    apply real_gap_transfer hcb hp.1 hp.2 hq ?_ (quartic_saturated_three h hy he) hne
    intro x hx
    have hx0 : x≠0 := by intro he; subst x; linarith [hx.2]
    exact ⟨hy.trace_im_eq_zero 2 hx hx0 0 (by simp [Ends.sheet]),
      hy.trace_im_eq_zero 2 hx hx0 3 (by simp [Ends.sheet])⟩
  have hx0 (x : ℝ) (hx : x∈e.interval 2) : x≠0 := by
    intro he; subst x; linarith [hx.2]
  have hne13 (x : ℝ) (hx : x∈e.interval 2) : y 1 x≠y 3 x :=
    SheetFields.interval_ne h hy 2 hx (hx0 x hx)
      (by intro he; subst x; linarith [hx.2,h.ca_between.1]) (by decide)
  obtain ⟨q,hq,hpos⟩ := hseed
  exact hy.positive_trace_gap 2
    (by simpa [Ends.interval] using (isPreconnected_Ioo : IsPreconnected (Ioo (-1) e.cb)))
    (fun x hx => hx) hx0 3 1 (by simp [Ends.sheet]) (by simp [Ends.sheet]) hne13 hq hpos

theorem quartic_interval_two_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) {x : ℝ} (hx : x∈e.interval 2) :
    (y 2 x).re<(y 3 x).re ∧ (y 3 x).re<(y 1 x).re ∧ (y 1 x).re<(y 0 x).re :=
  ⟨quartic_three_above_two h hy he x hx,quartic_one_above_three h hy he x hx,
    quartic_saturated h hy he x hx⟩

#print axioms quartic_interval_two_order
#print axioms quartic_one_above_three
#print axioms quartic_saturated_three
end CatalanCore.Uniform.Root.G239.Curve.LoopLabels
