module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.FiniteMonotonicity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
open Set Filter Topology

 theorem lt_of_hasDerivAt_pos_off_finset {f : ℝ → ℝ} (s : Finset ℝ)
    (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hd : ∀ x∈Ioo a b,x∉s → ∃ v,0<v ∧ HasDerivAt f v x) : f a < f b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuousOn _
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    intro x hx
    obtain ⟨v,hv,hdv⟩ := hd x (by simpa only [interior_Icc] using hx) (by simp)
    simpa only [hdv.deriv] using hv
  | @insert p s hp ih =>
    by_cases hpa : a < p
    · by_cases hpb : p < b
      · have hl : f a < f p := ih hpa (by
          intro x hx hxs
          apply hd x ⟨hx.1,hx.2.trans hpb⟩
          simp only [Finset.mem_insert,not_or]
          exact ⟨ne_of_lt hx.2,hxs⟩)
        have hr : f p < f b := ih hpb (by
          intro x hx hxs
          apply hd x ⟨hpa.trans hx.1,hx.2⟩
          simp only [Finset.mem_insert,not_or]
          exact ⟨ne_of_gt hx.1,hxs⟩)
        exact hl.trans hr
      · apply ih hab
        intro x hx hxs
        apply hd x hx
        simp only [Finset.mem_insert,not_or]
        exact ⟨ne_of_lt (hx.2.trans_le (le_of_not_gt hpb)),hxs⟩
    · apply ih hab
      intro x hx hxs
      apply hd x hx
      simp only [Finset.mem_insert,not_or]
      exact ⟨ne_of_gt ((le_of_not_gt hpa).trans_lt hx.1),hxs⟩

 theorem ge_of_hasDerivAt_nonpos_off_finset {f : ℝ → ℝ} (s : Finset ℝ)
    (hf : Continuous f) {a b : ℝ} (hab : a≤b)
    (hd : ∀ x∈Ioo a b,x∉s → ∃ v,v≤0 ∧ HasDerivAt f v x) : f b≤f a := by
  have hh := Band.le_of_hasDerivAt_nonneg_off_finset s hf.neg hab (by
    intro x hx hxs
    obtain ⟨v,hv,hdv⟩ := hd x hx hxs
    exact ⟨-v,neg_nonneg.mpr hv,hdv.neg⟩)
  exact neg_le_neg_iff.mp hh

 theorem positive_of_nonincreasing_tail {f : ℝ → ℝ} (s : Finset ℝ)
    (hf : Continuous f) {a L : ℝ} (hL : 0<L) (hlim : Tendsto f atTop (𝓝 L))
    (hd : ∀ x,a<x → x∉s → ∃ v,v≤0 ∧ HasDerivAt f v x) : ∀ x,a≤x → 0<f x := by
  intro x hx
  have hh : ∀ᶠ y in atTop,f y≤f x := by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact ge_of_hasDerivAt_nonpos_off_finset s hf hy (fun z hz hzs => hd z (hx.trans_lt hz.1) hzs)
  exact hL.trans_le (le_of_tendsto hlim hh)

/-- The old zero plateau and probe maximum determine every real sign without
head or node value queries. Only the positive limiting level is used. -/
 theorem signs_of_two_plateaus {f : ℝ → ℝ} (s : Finset ℝ) (hf : Continuous f)
    {l r a b L : ℝ} (hlr : l≤r) (hra : r<a) (hab : a≤b)
    (hzero : ∀ x∈Icc l r,f x=0) (hprobe : ∀ x∈Icc a b,f x=f a)
    (hL : 0<L) (hlim : Tendsto f atTop (𝓝 L))
    (hleft : ∀ x,x<l → x∉s → ∃ v,0<v ∧ HasDerivAt f v x)
    (hmiddle : ∀ x,x∈Ioo r a → x∉s → ∃ v,0<v ∧ HasDerivAt f v x)
    (hright : ∀ x,b<x → x∉s → ∃ v,v≤0 ∧ HasDerivAt f v x) :
    (∀ x,x<l → f x<0) ∧ (∀ x,r<x → 0<f x) := by
  have hrzero := hzero r (right_mem_Icc.mpr hlr)
  have hapos : 0<f a := by
    have hh := lt_of_hasDerivAt_pos_off_finset s hf hra hmiddle
    simpa only [hrzero] using hh
  refine ⟨?_,?_⟩
  · intro x hx
    have hh := lt_of_hasDerivAt_pos_off_finset s hf hx (fun y hy hys => hleft y hy.2 hys)
    simpa only [hzero l (left_mem_Icc.mpr hlr)] using hh
  · intro x hx
    by_cases hxa : x<a
    · have hh := lt_of_hasDerivAt_pos_off_finset s hf hx (fun y hy hys => hmiddle y ⟨hy.1,hy.2.trans hxa⟩ hys)
      simpa only [hrzero] using hh
    by_cases hxb : x≤b
    · rw [hprobe x ⟨le_of_not_gt hxa,hxb⟩]
      exact hapos
    · exact positive_of_nonincreasing_tail s hf hL hlim hright x (le_of_not_ge hxb)

 theorem probe_max_of_two_plateaus {f : ℝ → ℝ} (s : Finset ℝ) (hf : Continuous f)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hprobe : ∀ x∈Icc a b,f x=f a)
    (hleft : ∀ x,x∈Ioo (0 : ℝ) a → x∉s → ∃ v,0≤v ∧ HasDerivAt f v x)
    (hright : ∀ x,x∈Ioo b 1 → x∉s → ∃ v,v≤0 ∧ HasDerivAt f v x) :
    ∀ x∈Icc (0 : ℝ) 1,f x≤f a := by
  intro x hx
  by_cases hxa : x<a
  · exact Band.le_of_hasDerivAt_nonneg_off_finset s hf hxa.le
      (fun y hy hys => hleft y ⟨hx.1.trans_lt hy.1,hy.2⟩ hys)
  by_cases hxb : x≤b
  · exact (hprobe x ⟨le_of_not_gt hxa,hxb⟩).le
  · have hh := ge_of_hasDerivAt_nonpos_off_finset s hf (le_of_not_ge hxb)
      (fun y hy hys => hright y ⟨hy.1,hy.2.trans_le hx.2⟩ hys)
    rw [hprobe b (right_mem_Icc.mpr hab)] at hh
    exact hh
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.signs_of_two_plateaus
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.probe_max_of_two_plateaus
