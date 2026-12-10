module

public import CatalanCore.Uniform.Decay.Machine.Period
public import CatalanCore.Uniform.Decay.Machine.Period.LiftAux

@[expose] public section

/-!# DF05 proof wave, group D (pw-assemble-4): the lift of a leg from a continuous root

A leg `l` (not a ray, so `l.interior = (0, 1)`) with a continuous root `y` on `[0, 1)` of the curve, with
`lead ≠ 0`, separable `y`-polynomial and `den F'' ≠ 0` along it, carries the sheet lift `liftOf`: the root
`y`, `F'` as the primitive from `t = 0` of `F''(z, y) dz` with start constant `c1`, and `F` as the primitive of
`F' dz` with start constant `c0`. This is `LiftAdmissible` (all fields) with the prescribed start limits; if
`y` is continuous on the closed leg, the end limits exist too.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open Filter Topology MeasureTheory

/-- The primitive from `0` of `g` with start constant `c`. -/
noncomputable def prim0 (g : ℝ → ℂ) (c : ℂ) : ℝ → ℂ := fun s => c + ∫ u in (0 : ℝ)..s, g u

theorem prim0_zero (g : ℝ → ℂ) (c : ℂ) : prim0 g c 0 = c := by simp [prim0]

theorem prim0_hasDerivAt {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Ico 0 1)) (c : ℂ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt (prim0 g c) (g t) t := by
  have hI : IntervalIntegrable g MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    refine hg.mono ?_
    rw [Set.uIcc_of_le ht.1.le]
    exact fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  have hm : StronglyMeasurableAtFilter g (𝓝 t) :=
    (hg.mono Set.Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hc : ContinuousAt g t := hg.continuousAt (Ico_mem_nhds ht.1 ht.2)
  exact (intervalIntegral.integral_hasDerivAt_right hI hm hc).const_add c

theorem prim0_continuousOn_Icc {g : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s) (hg : ContinuousOn g (Set.Icc 0 s))
    (c : ℂ) : ContinuousOn (prim0 g c) (Set.Icc 0 s) := by
  have hI : IntervalIntegrable g MeasureTheory.volume 0 s := hg.intervalIntegrable_of_Icc hs
  have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) s := Set.left_mem_uIcc
  have := intervalIntegral.continuousOn_primitive_interval' hI h0
  rw [Set.uIcc_of_le hs] at this
  exact continuousOn_const.add this

theorem prim0_continuousOn_Ico {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Ico 0 1)) (c : ℂ) :
    ContinuousOn (prim0 g c) (Set.Ico 0 1) := by
  intro t ht
  obtain ⟨s, hts, hs1⟩ := exists_between ht.2
  have hs0 : 0 ≤ s := ht.1.trans hts.le
  have hmono : Set.Icc (0 : ℝ) s ⊆ Set.Ico 0 1 := fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hs1⟩
  have h1 := prim0_continuousOn_Icc hs0 (hg.mono hmono) c t ⟨ht.1, hts.le⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Set.Iio s, isOpen_Iio, hts, fun u hu => ⟨hu.2.1, hu.1.le⟩⟩

theorem prim0_tendsto_zero {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Ico 0 1)) (c : ℂ) :
    Tendsto (prim0 g c) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have h := prim0_continuousOn_Ico hg c 0 ⟨le_rfl, zero_lt_one⟩
  have h2 : Set.Ico (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Ico_self
  have h3 := h.tendsto.mono_left (nhdsWithin_le_iff.2 h2)
  rwa [prim0_zero] at h3

/-- The same in the closed case: `g` continuous on `[0, 1]` gives the end limit. -/
theorem prim0_tendsto_one {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc 0 1)) (c : ℂ) :
    Tendsto (prim0 g c) (nhdsWithin 1 (Set.Iio 1)) (nhds (prim0 g c 1)) := by
  have h := prim0_continuousOn_Icc zero_le_one hg c 1 ⟨zero_le_one, le_rfl⟩
  have h2 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self
  exact h.tendsto.mono_left (nhdsWithin_le_iff.2 h2)

theorem Leg.interior_of_ne_ray {l : Leg} (h : l.shape ≠ LegShape.ray) : l.interior = Set.Ioo 0 1 := by
  unfold Leg.interior
  rcases hs : l.shape with _ | _ | _
  · rfl
  · exact absurd hs h
  · rfl

/-- The integrand of `F'` along a leg. -/
noncomputable def legG {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) (y : ℝ → ℂ) : ℝ → ℂ :=
  fun t => f.secondDerivative.value x (l.point t) (y t) * l.velocity

/-- The lift of a leg from a root `y`, with start constants `c1 = F'(0)`, `c0 = F(0)`. -/
noncomputable def liftOf {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) (y : ℝ → ℂ) (c1 c0 : ℂ) :
    SheetLift :=
  ⟨y, prim0 (legG f x l y) c1, prim0 (fun t => prim0 (legG f x l y) c1 t * l.velocity) c0⟩

theorem legPoly_eval_continuousOn {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (l : Leg) {y : ℝ → ℂ}
    {J : Set ℝ} (hyc : ContinuousOn y J) :
    ContinuousOn (fun t => P.eval x (l.point t) (y t)) J := by
  have hpt : ContinuousOn (fun t => (l.point t, y t)) J := l.continuous_point.continuousOn.prodMk hyc
  have h := (P.continuous_eval x).comp_continuousOn hpt
  simpa only [Function.comp_def] using h

theorem curveFun_legG_continuousOn {n : ℕ} (R : CurveFun n) (x : Fin n → ℝ) (l : Leg) {y : ℝ → ℂ}
    {J : Set ℝ} (hyc : ContinuousOn y J) (hden : ∀ t ∈ J, R.den.eval x (l.point t) (y t) ≠ 0) :
    ContinuousOn (fun t => R.value x (l.point t) (y t) * l.velocity) J := by
  have hn := legPoly_eval_continuousOn R.num x l hyc
  have hd := legPoly_eval_continuousOn R.den x l hyc
  have hq := ContinuousOn.div hn hd hden
  exact ContinuousOn.mul hq (continuousOn_const (c := l.velocity))

theorem legG_continuousOn {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {y : ℝ → ℂ} {J : Set ℝ}
    (hyc : ContinuousOn y J)
    (hden : ∀ t ∈ J, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0) :
    ContinuousOn (legG f x l y) J :=
  curveFun_legG_continuousOn f.secondDerivative x l hyc hden


/-! ### The span of a leg: the parameters before its end

A chord/bank leg is regular on `[0, 1)`; a ray on `[0, ∞)`. The lift theory is stated for `l.span`; the chord
statements are its instances (`Leg.span_of_ne_ray`). -/

/-- the half-open parameter set of a leg on which the integrand is regular (before the end). -/
def Leg.span (l : Leg) : Set ℝ :=
  match l.shape with
  | .ray => Set.Ici 0
  | _ => Set.Ico 0 1

theorem Leg.span_of_ne_ray {l : Leg} (h : l.shape ≠ LegShape.ray) : l.span = Set.Ico 0 1 := by
  unfold Leg.span
  rcases hs : l.shape with _ | _ | _
  · rfl
  · exact absurd hs h
  · rfl

theorem Leg.span_of_ray {l : Leg} (h : l.shape = LegShape.ray) : l.span = Set.Ici 0 := by
  simp [Leg.span, h]

theorem Leg.interior_subset_span (l : Leg) : l.interior ⊆ l.span := by
  unfold Leg.interior Leg.span
  rcases hs : l.shape with _ | _ | _
  · exact Set.Ioo_subset_Ico_self
  · exact Set.Ioi_subset_Ici_self
  · exact Set.Ioo_subset_Ico_self

theorem Leg.zero_mem_span (l : Leg) : (0 : ℝ) ∈ l.span := by
  unfold Leg.span
  rcases hs : l.shape with _ | _ | _
  · exact ⟨le_rfl, zero_lt_one⟩
  · exact le_rfl
  · exact ⟨le_rfl, zero_lt_one⟩

/-- an interior point has `[0, t]` and a neighbourhood inside the span. -/
theorem Leg.span_nhds {l : Leg} {t : ℝ} (ht : t ∈ l.interior) :
    l.span ∈ 𝓝 t ∧ Set.Icc 0 t ⊆ l.span := by
  unfold Leg.interior Leg.span at *
  rcases hs : l.shape with _ | _ | _ <;> rw [hs] at ht <;> simp only [] at ht ⊢
  · exact ⟨Ico_mem_nhds ht.1 ht.2, fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩⟩
  · exact ⟨Ici_mem_nhds ht, fun u hu => hu.1⟩
  · exact ⟨Ico_mem_nhds ht.1 ht.2, fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩⟩

theorem Leg.span_nonneg {l : Leg} {t : ℝ} (ht : t ∈ l.span) : 0 ≤ t := by
  unfold Leg.span at ht
  rcases hs : l.shape with _ | _ | _ <;> rw [hs] at ht <;> simp only [] at ht
  · exact ht.1
  · exact ht
  · exact ht.1

/-- every point of the span has a larger parameter whose `[0, s]` is still in the span. -/
theorem Leg.span_room {l : Leg} {t : ℝ} (ht : t ∈ l.span) : ∃ s, t < s ∧ Set.Icc 0 s ⊆ l.span := by
  unfold Leg.span at *
  rcases hs : l.shape with _ | _ | _ <;> rw [hs] at ht <;> simp only [] at ht ⊢
  · obtain ⟨s, h1, h2⟩ := exists_between ht.2
    exact ⟨s, h1, fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 h2⟩⟩
  · exact ⟨t + 1, by linarith, fun u hu => hu.1⟩
  · obtain ⟨s, h1, h2⟩ := exists_between ht.2
    exact ⟨s, h1, fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 h2⟩⟩

theorem prim0_hasDerivAt_of {g : ℝ → ℂ} {J : Set ℝ} (hg : ContinuousOn g J) {t : ℝ} (ht0 : 0 ≤ t)
    (hJ : J ∈ 𝓝 t) (hsub : Set.Icc 0 t ⊆ J) (c : ℂ) : HasDerivAt (prim0 g c) (g t) t := by
  have hI : IntervalIntegrable g MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht0]
    exact hg.mono hsub
  have hint : interior J ∈ 𝓝 t := interior_mem_nhds.2 hJ
  have hm : StronglyMeasurableAtFilter g (𝓝 t) :=
    (hg.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t (mem_interior_iff_mem_nhds.2 hJ)
  have hc : ContinuousAt g t := hg.continuousAt hJ
  exact (intervalIntegral.integral_hasDerivAt_right hI hm hc).const_add c

theorem prim0_continuousOn_span (l : Leg) {g : ℝ → ℂ} (hg : ContinuousOn g l.span) (c : ℂ) :
    ContinuousOn (prim0 g c) l.span := by
  intro t ht
  obtain ⟨s, hts, hsub⟩ := l.span_room ht
  have hs0 : 0 ≤ s := (l.span_nonneg ht).trans hts.le
  have h1 := prim0_continuousOn_Icc hs0 (hg.mono hsub) c t ⟨l.span_nonneg ht, hts.le⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Set.Iio s, isOpen_Iio, hts, fun u hu => ⟨l.span_nonneg hu.2, hu.1.le⟩⟩

theorem prim0_tendsto_zero_span (l : Leg) {g : ℝ → ℂ} (hg : ContinuousOn g l.span) (c : ℂ) :
    Tendsto (prim0 g c) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have h := prim0_continuousOn_span l hg c 0 l.zero_mem_span
  have h2 : l.span ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    obtain ⟨s, hs0, hsub⟩ := l.span_room l.zero_mem_span
    exact mem_of_superset (Ioo_mem_nhdsGT hs0) fun u hu => hsub ⟨hu.1.le, hu.2.le⟩
  have h3 := h.tendsto.mono_left (nhdsWithin_le_iff.2 h2)
  rwa [prim0_zero] at h3

theorem liftOf_admissible_span {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {y : ℝ → ℂ}
    (hyc : ContinuousOn y l.span)
    (hlead : ∀ t ∈ l.span, cpolyAt f.poly.lead x (l.point t) ≠ 0)
    (hPy : ∀ t ∈ l.span, (f.poly.pder .y).eval x (l.point t) (y t) ≠ 0)
    (hroot : ∀ t ∈ l.span, f.poly.eval x (l.point t) (y t) = 0)
    (hden : ∀ t ∈ l.span, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0) (c1 c0 : ℂ) :
    f.LiftAdmissible x l (liftOf f x l y c1 c0) := by
  have hg := legG_continuousOn f x l hyc hden
  have hv := prim0_continuousOn_span l hg c1
  have hg2 : ContinuousOn (fun t => prim0 (legG f x l y) c1 t * l.velocity) l.span :=
    hv.mul continuousOn_const
  have hsub := l.interior_subset_span
  refine ⟨hyc.mono hsub, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨hroot t (hsub ht), hPy t (hsub ht), hlead t (hsub ht), hden t (hsub ht)⟩
  · intro t ht
    exact prim0_hasDerivAt_of hg (l.span_nonneg (hsub ht)) (l.span_nhds ht).1 (l.span_nhds ht).2 c1
  · intro t ht
    exact prim0_hasDerivAt_of hg2 (l.span_nonneg (hsub ht)) (l.span_nhds ht).1 (l.span_nhds ht).2 c0

theorem liftOf_startLim_span {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {y : ℝ → ℂ}
    (hyc : ContinuousOn y l.span)
    (hden : ∀ t ∈ l.span, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0) (c1 c0 : ℂ) :
    (liftOf f x l y c1 c0).StartLim (y 0) c1 c0 := by
  have hg := legG_continuousOn f x l hyc hden
  have hv := prim0_continuousOn_span l hg c1
  have hg2 : ContinuousOn (fun t => prim0 (legG f x l y) c1 t * l.velocity) l.span :=
    hv.mul continuousOn_const
  have h2 : l.span ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    obtain ⟨s, hs0, hsub⟩ := l.span_room l.zero_mem_span
    exact mem_of_superset (Ioo_mem_nhdsGT hs0) fun u hu => hsub ⟨hu.1.le, hu.2.le⟩
  exact ⟨(hyc 0 l.zero_mem_span).tendsto.mono_left (nhdsWithin_le_iff.2 h2),
    prim0_tendsto_zero_span l hg c1, prim0_tendsto_zero_span l hg2 c0⟩

theorem liftOf_admissible {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg)
    (hshape : l.shape ≠ LegShape.ray) {y : ℝ → ℂ} (hyc : ContinuousOn y (Set.Ico 0 1))
    (hlead : ∀ t ∈ Set.Ico (0 : ℝ) 1, cpolyAt f.poly.lead x (l.point t) ≠ 0)
    (hPy : ∀ t ∈ Set.Ico (0 : ℝ) 1, (f.poly.pder .y).eval x (l.point t) (y t) ≠ 0)
    (hroot : ∀ t ∈ Set.Ico (0 : ℝ) 1, f.poly.eval x (l.point t) (y t) = 0)
    (hden : ∀ t ∈ Set.Ico (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0) (c1 c0 : ℂ) :
    f.LiftAdmissible x l (liftOf f x l y c1 c0) := by
  have hsp := Leg.span_of_ne_ray hshape
  rw [← hsp] at hyc hlead hPy hroot hden
  exact liftOf_admissible_span f x l hyc hlead hPy hroot hden c1 c0

theorem liftOf_startLim {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {y : ℝ → ℂ}
    (hshape : l.shape ≠ LegShape.ray) (hyc : ContinuousOn y (Set.Ico 0 1))
    (hden : ∀ t ∈ Set.Ico (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0) (c1 c0 : ℂ) :
    (liftOf f x l y c1 c0).StartLim (y 0) c1 c0 := by
  have hsp := Leg.span_of_ne_ray hshape
  rw [← hsp] at hyc hden
  exact liftOf_startLim_span f x l hyc hden c1 c0

/-- On a leg whose root is continuous on the closed leg, `F'` and `F` are continuous there. -/
theorem liftOf_continuousOn_Icc {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {y : ℝ → ℂ}
    (hyc : ContinuousOn y (Set.Icc 0 1))
    (hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0) (c1 c0 : ℂ) :
    ContinuousOn (liftOf f x l y c1 c0).value (Set.Icc 0 1) ∧
      ContinuousOn (liftOf f x l y c1 c0).phase (Set.Icc 0 1) := by
  have hg := legG_continuousOn f x l hyc hden
  have hv := prim0_continuousOn_Icc zero_le_one hg c1
  exact ⟨hv, prim0_continuousOn_Icc zero_le_one (hv.mul continuousOn_const) c0⟩

theorem liftOf_endLim {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {y : ℝ → ℂ}
    (hyc : ContinuousOn y (Set.Icc 0 1))
    (hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (y t) ≠ 0) (c1 c0 : ℂ) :
    Tendsto (liftOf f x l y c1 c0).y (nhdsWithin 1 (Set.Iio 1)) (nhds (y 1)) ∧
      Tendsto (liftOf f x l y c1 c0).value (nhdsWithin 1 (Set.Iio 1))
        (nhds ((liftOf f x l y c1 c0).value 1)) ∧
      Tendsto (liftOf f x l y c1 c0).phase (nhdsWithin 1 (Set.Iio 1))
        (nhds ((liftOf f x l y c1 c0).phase 1)) := by
  have hg := legG_continuousOn f x l hyc hden
  have hv := prim0_continuousOn_Icc zero_le_one hg c1
  have h2 : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self
  refine ⟨(hyc 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.2 h2),
    prim0_tendsto_one hg c1, prim0_tendsto_one (hv.mul continuousOn_const) c0⟩

end CatalanCore.Uniform.Decay.Machine
