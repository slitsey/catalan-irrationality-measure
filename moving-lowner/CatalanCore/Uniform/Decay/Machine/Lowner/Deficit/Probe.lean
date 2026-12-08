module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Riemann
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Field

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter

/-- The step-aware Riemann estimate also allows any bounded indicator with finitely
many prescribed breakpoints. The breakpoints contribute only the error already
controlled by riemann_upper. -/
theorem lattice_probe_sum_upper (a b offset d : ℝ) (hab : a ≤ b) (hd : 0 < d)
    (u ind : ℝ → ℝ) (ρ : ℝ) (P : Finset ℝ) (haP : a ∈ P) (hbP : b ∈ P)
    (hu : ContinuousOn u (Icc a b)) (hi : Measurable ind) (hi01 : ∀ t, 0 ≤ ind t ∧ ind t ≤ 1)
    (hiP : ∀ a b : ℝ, (∀ p ∈ P, p ∉ Icc a b) → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ind s = ind t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ,
      (∀ q ∈ S, a ≤ q ∧ q ≤ b ∧ ∃ j : ℤ, q = (offset+d*j)/n) →
        ∑ q ∈ S, max (u q-ρ*ind q) 0 ≤
          n * (d⁻¹ * (∫ t in a..b, max (u t-ρ*ind t) 0) + δ) := by
  classical
  let L : List (ℝ × ℝ) := [(a/d,b/d)]
  let Ps := P.image (fun p => p/d)
  have hU : (⋃ iv ∈ L, Icc iv.1 iv.2) = Icc (a/d) (b/d) := by simp [L]
  have hP : ∀ iv ∈ L, iv.1 ∈ Ps ∧ iv.2 ∈ Ps := by
    intro iv hiv
    have he : iv = (a/d,b/d) := by simpa [L] using hiv
    subst iv
    exact ⟨Finset.mem_image.mpr ⟨a,haP,rfl⟩,Finset.mem_image.mpr ⟨b,hbP,rfl⟩⟩
  have huc : ContinuousOn (fun t => u (d*t)) (⋃ iv ∈ L, Icc iv.1 iv.2) := by
    rw [hU]
    apply hu.comp (continuous_const.mul continuous_id).continuousOn
    intro t ht
    change a ≤ d*t ∧ d*t ≤ b
    constructor
    · nlinarith [(div_le_iff₀ hd).mp ht.1]
    · nlinarith [(le_div_iff₀ hd).mp ht.2]
  have hind : ∀ a' b' : ℝ, (∀ p ∈ Ps, p ∉ Icc a' b') →
      ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', ind (d*s) = ind (d*t) := by
    intro a' b' hno s hs t ht
    apply hiP (d*a') (d*b')
    · intro p hp hpin
      apply hno (p/d) (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
      exact ⟨(le_div_iff₀ hd).2 (by nlinarith [hpin.1]),
        (div_le_iff₀ hd).2 (by nlinarith [hpin.2])⟩
    · constructor <;> nlinarith [hs.1,hs.2]
    · constructor <;> nlinarith [ht.1,ht.2]
  have hvd (q : ℝ) : d*(q/d) = q := by field_simp
  have hInt : (∫ t in ⋃ iv ∈ L, Icc iv.1 iv.2, max (u (d*t)-ρ*ind (d*t)) 0) =
      d⁻¹ * (∫ t in a..b, max (u t-ρ*ind t) 0) := by
    rw [hU,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
      (div_le_div_of_nonneg_right hab hd.le),intervalIntegral.integral_comp_mul_left (fun t : ℝ => max (u t-ρ*ind t) 0) hd.ne',hvd,hvd,smul_eq_mul]
  have hbound := riemann_upper L Ps hP (fun t => u (d*t)) (fun t => ind (d*t)) ρ
    (fun n => offset/(d*n)) huc (hi.comp (continuous_const.mul continuous_id).measurable)
    (fun t => hi01 (d*t)) hind hδ
  filter_upwards [hbound,eventually_gt_atTop (0 : ℕ)] with n hn hn0 S hS
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn0
  have hh := hn (S.image fun q => q/d) (by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hqa,hqb,j,hj⟩ := hS q hq
    refine ⟨?_,j,?_⟩
    · rw [hU]
      exact ⟨div_le_div_of_nonneg_right hqa hd.le,div_le_div_of_nonneg_right hqb hd.le⟩
    · rw [hj]
      field_simp)
  rw [hInt,Finset.sum_image] at hh
  · simpa only [hvd] using hh
  · intro q hq q' hq' he
    have h := congrArg (fun t : ℝ => d*t) he
    simpa only [hvd] using h

#print axioms lattice_probe_sum_upper
open CatalanCore.Uniform.Decay.Class

def probeIntervals (D : ClassDRationalDesign) : List (ℚ × ℚ) :=
  List.ofFn fun j : Fin D.blocks.common.n => ((D.blocks.common.block j).u,(D.blocks.common.block j).v)
open scoped Classical in
noncomputable def probeIndicator (D : ClassDRationalDesign) (t : ℝ) : ℝ :=
  if ∃ iv ∈ probeIntervals D, (iv.1 : ℝ) ≤ t ∧ t ≤ iv.2 then 1 else 0
open scoped Classical in
noncomputable def probePoints (D : ClassDRationalDesign) : Finset ℝ :=
  ((probeIntervals D).flatMap fun iv => [(iv.1 : ℝ),(iv.2 : ℝ)]).toFinset

theorem probeIndicator_eq (D : ClassDRationalDesign) (t : ℝ) (i j : ℕ) :
    (ep D).probeInd 0 ((t : ℂ),i,j) = probeIndicator D t := by
  unfold EP.probeInd probeIndicator probeIntervals
  change (if (t : ℂ).im = 0 ∧ ∃ iv ∈ List.ofFn (fun j : Fin D.blocks.common.n =>
      ((D.blocks.common.block j).u,(D.blocks.common.block j).v)),
      (iv.1 : ℝ) ≤ (t : ℂ).re ∧ (t : ℂ).re ≤ iv.2 then 1 else 0) = _
  simp

theorem probeIndicator_measurable (D : ClassDRationalDesign) : Measurable (probeIndicator D) := by
  classical
  have he : {t : ℝ | ∃ iv ∈ probeIntervals D, (iv.1 : ℝ) ≤ t ∧ t ≤ iv.2} =
      ⋃ iv ∈ probeIntervals D, Icc (iv.1 : ℝ) iv.2 := by
    ext t
    simp only [mem_setOf_eq,mem_iUnion,mem_Icc,exists_prop]
  have hm : MeasurableSet {t : ℝ | ∃ iv ∈ probeIntervals D, (iv.1 : ℝ) ≤ t ∧ t ≤ iv.2} := by
    rw [he]
    exact (List.finite_toSet _).measurableSet_biUnion fun _ _ => measurableSet_Icc
  exact Measurable.ite hm measurable_const measurable_const

theorem probeIndicator_range (D : ClassDRationalDesign) (t : ℝ) :
    0 ≤ probeIndicator D t ∧ probeIndicator D t ≤ 1 := by
  unfold probeIndicator
  split_ifs <;> norm_num

private theorem indicator_constant (D : ClassDRationalDesign) (a b : ℝ)
    (hno : ∀ p ∈ probePoints D, p ∉ Icc a b) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, probeIndicator D s = probeIndicator D t := by
  have hmem : ∀ iv ∈ probeIntervals D, (iv.1 : ℝ) ∈ probePoints D ∧ (iv.2 : ℝ) ∈ probePoints D := by
    intro iv hiv
    simp only [probePoints,List.mem_toFinset,List.mem_flatMap]
    exact ⟨⟨iv,hiv,by simp⟩,⟨iv,hiv,by simp⟩⟩
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (∃ iv ∈ probeIntervals D, (iv.1 : ℝ) ≤ s ∧ s ≤ iv.2) →
        ∃ iv ∈ probeIntervals D, (iv.1 : ℝ) ≤ t ∧ t ≤ iv.2 := by
    rintro s hs t ht ⟨iv,hiv,h1,h2⟩
    have hm := hmem iv hiv
    refine ⟨iv,hiv,?_,?_⟩
    · by_contra h
      push_neg at h
      exact hno _ hm.1 ⟨by linarith [ht.1],by linarith [hs.2]⟩
    · by_contra h
      push_neg at h
      exact hno _ hm.2 ⟨by linarith [hs.1],by linarith [ht.2]⟩
  intro s hs t ht
  unfold probeIndicator
  exact if_congr ⟨key s hs t ht,key t ht s hs⟩ rfl rfl

theorem siteField_probe_split (D : ClassDRationalDesign) (C : Curve (ep D)) (ρ t : ℝ) :
    siteField D C ρ t = siteField D C 0 t + ρ * probeIndicator D t := by
  simp only [siteField,probeIndicator_eq,zero_mul,add_zero]
  ring

theorem site_deficit_eq (D : ClassDRationalDesign) (C : Curve (ep D)) (ρ ℓ t : ℝ) :
    max (ℓ-siteField D C ρ t) 0 = max ((ℓ-siteField D C 0 t)-ρ*probeIndicator D t) 0 := by
  rw [siteField_probe_split]
  congr 1
  ring

/-- Deficit sums remain valid with the actual probe jumps at every endpoint. -/
theorem coset_deficit_sum_upper (D : ClassDRationalDesign) (C : Curve (ep D)) (ρ ℓ : ℝ)
    (cs : Coset) (a b : Endpoint) (hsupport : cs.support = [(a,b)]) (hstep : 0 < cs.step)
    (hab : a.val C.pt ≤ b.val C.pt)
    (hbase : ContinuousOn (siteField D C 0) (Icc (a.val C.pt) (b.val C.pt)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∑ q ∈ cs.sites C.pt n, max (ℓ-siteField D C ρ q) 0 ≤
      n * ((cs.step : ℝ)⁻¹ * (∫ t in a.val C.pt..b.val C.pt, max (ℓ-siteField D C ρ t) 0) + δ) := by
  classical
  let P : Finset ℝ := {a.val C.pt,b.val C.pt} ∪ probePoints D
  let u : ℝ → ℝ := fun t => ℓ-siteField D C 0 t
  have hd : (0 : ℝ) < cs.step := by exact_mod_cast hstep
  have hconst : ∀ a' b' : ℝ, (∀ p ∈ P, p ∉ Icc a' b') →
      ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', probeIndicator D s = probeIndicator D t := by
    intro a' b' hno
    apply indicator_constant
    exact fun p hp => hno p (Finset.mem_union_right _ hp)
  filter_upwards [lattice_probe_sum_upper (a.val C.pt) (b.val C.pt) cs.offset cs.step hab hd
    u (probeIndicator D) ρ P (by simp [P]) (by simp [P])
    (continuousOn_const.sub hbase) (probeIndicator_measurable D) (probeIndicator_range D) hconst hδ]
    with n hn
  have hh := hn ((cs.sites C.pt n).image fun q : ℚ => (q : ℝ)) (by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    unfold Coset.sites at hq
    split at hq
    · simp at hq
    · obtain ⟨himage,hfilter⟩ := Finset.mem_filter.mp hq
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp himage
      obtain ⟨iv,hiv,hlo,hhi⟩ := hfilter
      have hiv' : iv = (a,b) := by simpa [hsupport] using hiv
      subst iv
      refine ⟨hlo,hhi,j,?_⟩
      push_cast
      rfl)
  rw [Finset.sum_image (fun q _ q' _ he => Rat.cast_injective he)] at hh
  simpa only [site_deficit_eq,u] using hh

#print axioms coset_deficit_sum_upper

end CatalanCore.Uniform.Decay.Machine.Lowner



