module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedTerms
public import CatalanCore.Uniform.Content.Generic.UR.UmbralLambdaClosedGauss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open MeasureTheory Set Filter
open scoped Interval BigOperators

/-- The reciprocal germ on the open intersection of a tail term's affine guards. -/
structure GuardedTailInterval where
  lower : ℚ
  upper : ℚ
  coeff : TailCoefficients

def GuardedTailInterval.endPoint (t : GuardedTailInterval) (right : Bool) : ℚ :=
  if right then t.upper else t.lower

def GuardedTailInterval.residues (t : GuardedTailInterval) (P : ℚ) (right : Bool) :
    ℚ × ℚ × ℚ :=
  let v := t.endPoint right
  let term : RootTailTerm := ⟨[], t.coeff⟩
  let sign : ℚ := if right then 1 else -1
  (v / P, sign * term.c1 v / P, sign * term.c2 v / P ^ 2)

noncomputable def GuardedTailInterval.phase (t : GuardedTailInterval) (q u : ℝ) : ℝ :=
  (Ioo (q + (t.lower : ℝ)) (q + (t.upper : ℝ))).indicator
    (fun z => t.coeff.eval q (z - q) / z ^ 2) u

noncomputable def GuardedTailInterval.pole (t : GuardedTailInterval) (P : ℚ)
    (right : Bool) (m : ℕ) : ℝ :=
  let r := t.residues P right
  (r.2.1 : ℝ) / ((m : ℝ) + (r.1 : ℝ)) +
    (r.2.2 : ℝ) / ((m : ℝ) + (r.1 : ℝ)) ^ 2

private theorem guardedTail_phase_eval (t : GuardedTailInterval) (P : ℚ)
    (m : ℕ) (hP : 0 < P) (hl : 0 < t.lower) (hlr : t.lower < t.upper) :
    Integrable (t.phase ((P : ℝ) * m)) ∧
      (∫ u : ℝ, t.phase ((P : ℝ) * m) u) = t.pole P false m + t.pole P true m := by
  let q : ℝ := (P : ℝ) * m
  let a : ℝ := q + (t.lower : ℝ)
  let b : ℝ := q + (t.upper : ℝ)
  let A : ℝ := (t.coeff.aConst : ℝ) + (t.coeff.aLin : ℝ) * q
  let B : ℝ := (t.coeff.bConst : ℝ) + (t.coeff.bLin : ℝ) * q + (t.coeff.bQuad : ℝ) * q ^ 2
  have hP' : (0 : ℝ) < P := Rat.cast_pos.mpr hP
  have hl' : 0 < (t.lower : ℝ) := Rat.cast_pos.mpr hl
  have hab' : (t.lower : ℝ) < (t.upper : ℝ) := Rat.cast_lt.mpr hlr
  have ha : 0 < a := by dsimp [a, q]; positivity
  have hab : a < b := by
    dsimp [a, b]
    linarith only [hab']
  let g (u : ℝ) := (A + B / u) / u ^ 2
  have hg (u : ℝ) : t.coeff.eval q (u - q) / u ^ 2 = g u := by
    simp only [g, TailCoefficients.eval, A, B, add_sub_cancel]
  have hne (u : ℝ) (hu : u ∈ Icc a b) : u ≠ 0 := (ha.trans_le hu.1).ne'
  have hc : ContinuousOn g (Icc a b) := by
    unfold g
    exact (continuousOn_const.add (continuousOn_const.div continuousOn_id hne)).div
      (continuousOn_id.pow 2) (fun u hu => pow_ne_zero _ (hne u hu))
  have hi : IntegrableOn g (Ioo a b) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he : t.phase q = (Ioo a b).indicator g := by
    funext u
    simp only [GuardedTailInterval.phase, a, b]
    congr 1
    exact funext hg
  change Integrable (t.phase q) ∧ _
  rw [he]
  refine ⟨hi.integrable_indicator measurableSet_Ioo, ?_⟩
  rw [integral_indicator measurableSet_Ioo]
  have hpiece := piece_integral (φ := fun u => A + B / u) ha hab (fun _ _ => rfl)
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hpiece
  change (∫ u in Ioo a b, g u) = _
  rw [hpiece]
  have hp := piece_pf (P : ℝ) 0 (m : ℝ) hP' (t.lower : ℝ) (t.upper : ℝ)
    (t.coeff.aConst : ℝ) (t.coeff.aLin : ℝ) (t.coeff.bConst : ℝ) (t.coeff.bLin : ℝ)
    (t.coeff.bQuad : ℝ) (by simpa [a, q] using ha)
    (by simpa [b, q] using ha.trans hab)
  simp only [zero_add] at hp
  rw [show A * (1 / a - 1 / b) + B / 2 * (1 / a ^ 2 - 1 / b ^ 2) = _ from hp]
  simp only [GuardedTailInterval.pole, GuardedTailInterval.residues,
    GuardedTailInterval.endPoint, Bool.false_eq_true, ↓reduceIte,
    ite_false, ite_true, RootTailTerm.c1, RootTailTerm.c2, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Rat.cast_neg]
  ring

#print axioms guardedTail_phase_eval

noncomputable def guardedTailIntegrand (U P : ℚ) (ts : List GuardedTailInterval)
    (u : ℝ) : ℝ :=
  let q := (P : ℝ) * ((⌊(u - (U : ℝ)) / (P : ℝ)⌋ : ℤ) : ℝ)
  (ts.map fun t => t.phase q u).sum

private theorem guardedTailIntegrand_measurable (U P : ℚ) (ts : List GuardedTailInterval) :
    Measurable (guardedTailIntegrand U P ts) := by
  let q (u : ℝ) : ℝ := (P : ℝ) * ((⌊(u - (U : ℝ)) / (P : ℝ)⌋ : ℤ) : ℝ)
  have hq : Measurable q :=
    measurable_const.mul ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
      ((measurable_id.sub measurable_const).div_const (P : ℝ)).floor)
  have hphase (t : GuardedTailInterval) : Measurable (fun u => t.phase (q u) u) := by
    have hlo : MeasurableSet {u : ℝ | q u + (t.lower : ℝ) < u} :=
      measurableSet_lt (hq.add measurable_const) measurable_id
    have hhi : MeasurableSet {u : ℝ | u < q u + (t.upper : ℝ)} :=
      measurableSet_lt measurable_id (hq.add measurable_const)
    unfold GuardedTailInterval.phase
    simp only [indicator_apply, mem_Ioo, TailCoefficients.eval, add_sub_cancel]
    have hA : Measurable (fun u => (t.coeff.aConst : ℝ) + (t.coeff.aLin : ℝ) * q u) :=
      measurable_const.add (measurable_const.mul hq)
    have hB : Measurable (fun u => (t.coeff.bConst : ℝ) + (t.coeff.bLin : ℝ) * q u +
        (t.coeff.bQuad : ℝ) * q u ^ (2 : ℕ)) :=
      (measurable_const.add (measurable_const.mul hq)).add
        (measurable_const.mul (hq.pow_const (2 : ℕ)))
    exact Measurable.ite (hlo.inter hhi)
      ((hA.add (hB.div measurable_id)).div (measurable_id.pow_const (2 : ℕ))) measurable_const
  change Measurable (fun u => (ts.map fun t => t.phase (q u) u).sum)
  induction ts with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact measurable_const
  | cons t rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hphase t).add ih

/-- Once the leading terms cancel away from the translated guard endpoints,
the weighted reciprocal tail decays quadratically. -/
theorem guardedTail_integrable_of_balance (U P : ℚ) (ts : List GuardedTailInterval)
    (hU : 0 < U) (hP : 0 < P)
    (hts : ∀ t ∈ ts, U ≤ t.lower ∧ t.upper ≤ U + P)
    (hBal : ∀ᵐ u ∂volume.restrict (Ioi (U : ℝ)),
      let q := (P : ℝ) * ((⌊(u - (U : ℝ)) / (P : ℝ)⌋ : ℤ) : ℝ)
      (ts.map fun t => if q + (t.lower : ℝ) < u ∧ u < q + (t.upper : ℝ)
        then (t.coeff.aLin : ℝ) + (t.coeff.bQuad : ℝ) else 0).sum = 0) :
    IntegrableOn (guardedTailIntegrand U P ts) (Ioi (U : ℝ)) := by
  classical
  have hU' : (0 : ℝ) < U := Rat.cast_pos.mpr hU
  have hP' : (0 : ℝ) < P := Rat.cast_pos.mpr hP
  let C (t : GuardedTailInterval) : ℝ :=
    |(t.coeff.aConst : ℝ)| + |(t.coeff.bConst : ℝ)| / (U : ℝ) +
      (|(t.coeff.bLin : ℝ)| + |(t.coeff.bQuad : ℝ)| * ((U : ℝ) + (P : ℝ)))
  have hInv : IntegrableOn (fun u : ℝ => (u ^ (2 : ℕ))⁻¹) (Ioi (U : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hU').congr_fun
      (fun u hu => ?_) measurableSet_Ioi
    have hu' : 0 ≤ u := (hU'.trans hu).le
    change u ^ (-2 : ℝ) = (u ^ (2 : ℕ))⁻¹
    rw [Real.rpow_neg hu', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (hInv.const_mul (ts.map C).sum).mono
    (guardedTailIntegrand_measurable U P ts).aestronglyMeasurable ?_
  filter_upwards [hBal, ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hcancel hu
  change (U : ℝ) < u at hu
  have hu0 := hU'.trans hu
  let q : ℝ := (P : ℝ) * ((⌊(u - (U : ℝ)) / (P : ℝ)⌋ : ℤ) : ℝ)
  have hq : 0 ≤ q := by
    apply mul_nonneg hP'.le
    exact_mod_cast (Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hu.le) hP'.le))
  let active (t : GuardedTailInterval) : Prop :=
    q + (t.lower : ℝ) < u ∧ u < q + (t.upper : ℝ)
  let lead (t : GuardedTailInterval) : ℝ :=
    if active t then (t.coeff.aLin : ℝ) + (t.coeff.bQuad : ℝ) else 0
  let rest (t : GuardedTailInterval) := t.phase q u - lead t * q / u ^ 2
  have hC (t : GuardedTailInterval) : 0 ≤ C t := by
    unfold C
    positivity
  have hrest (t : GuardedTailInterval) (ht : t ∈ ts) :
      |rest t| ≤ C t * (u ^ (2 : ℕ))⁻¹ := by
    by_cases ha : active t
    · have hL : (U : ℝ) ≤ (t.lower : ℝ) := Rat.cast_le.mpr (hts t ht).1
      have hR : (t.upper : ℝ) ≤ (U : ℝ) + (P : ℝ) := by exact_mod_cast (hts t ht).2
      have hv0 : 0 ≤ u - q := by
        change q + (t.lower : ℝ) < u ∧ u < q + (t.upper : ℝ) at ha
        linarith only [hU', hL, ha.1]
      have hv1 : u - q ≤ (U : ℝ) + (P : ℝ) := by
        change q + (t.lower : ℝ) < u ∧ u < q + (t.upper : ℝ) at ha
        linarith only [hR, ha.2]
      have hqu : |q / u| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hq hu0.le)]
        apply (div_le_iff₀ hu0).mpr
        linarith only [hv0]
      let n₀ : ℝ := (t.coeff.aConst : ℝ) + (t.coeff.bConst : ℝ) / u
      let n₁ : ℝ := (t.coeff.bLin : ℝ) - (t.coeff.bQuad : ℝ) * (u - q)
      have he : rest t = (n₀ + n₁ * (q / u)) * (u ^ (2 : ℕ))⁻¹ := by
        change t.phase q u - lead t * q / u ^ 2 = _
        rw [GuardedTailInterval.phase, indicator_of_mem ha]
        simp only [lead, ite_eq_left ha, TailCoefficients.eval, add_sub_cancel]
        dsimp [n₀, n₁]
        field_simp [hu0.ne'] <;> ring
      have h₀ : |n₀| ≤ |(t.coeff.aConst : ℝ)| + |(t.coeff.bConst : ℝ)| / (U : ℝ) := by
        dsimp [n₀]
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        rw [abs_div, abs_of_pos hu0]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hU' hu.le
      have h₁ : |n₁| ≤ |(t.coeff.bLin : ℝ)| + |(t.coeff.bQuad : ℝ)| * ((U : ℝ) + (P : ℝ)) := by
        dsimp [n₁]
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        rw [abs_neg, abs_mul, abs_of_nonneg hv0]
        exact mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
      have hm : |n₁ * (q / u)| ≤
          |(t.coeff.bLin : ℝ)| + |(t.coeff.bQuad : ℝ)| * ((U : ℝ) + (P : ℝ)) := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hqu).trans h₁
      rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u ^ (2 : ℕ))⁻¹)]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h₀ hm))
        (by positivity)
    · have he : rest t = 0 := by
        change t.phase q u - lead t * q / u ^ 2 = _
        rw [GuardedTailInterval.phase, indicator_of_notMem ha]
        simp [lead, ha]
      rw [he, abs_zero]
      exact mul_nonneg (hC t) (by positivity)
  have hsum (ys : List GuardedTailInterval) (hy : ∀ t ∈ ys, t ∈ ts) :
      |(ys.map rest).sum| ≤ (ys.map C).sum * (u ^ (2 : ℕ))⁻¹ := by
    induction ys with
    | nil => simp
    | cons t rest' ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hrest t (hy t (by simp)))
        (ih (fun y hy' => hy y (by simp [hy']))))
  have hSplit (ys : List GuardedTailInterval) :
      (ys.map fun t => t.phase q u).sum =
        (ys.map rest).sum + (ys.map lead).sum * q / u ^ 2 := by
    induction ys with
    | nil => simp
    | cons t rest' ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      dsimp only [rest]
      ring
  have hc : (ts.map lead).sum = 0 := hcancel
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  change |(ts.map fun t => t.phase q u).sum| ≤ _
  rw [hSplit, hc, zero_mul, zero_div, add_zero]
  exact (hsum ts (fun _ ht => ht)).trans (le_abs_self _)

#print axioms guardedTail_integrable_of_balance

def GuardedTailInterval.value (t : GuardedTailInterval) (P : ℚ) : ClosedExpr :=
  let a := t.residues P false
  let b := t.residues P true
  ⟨0, [], [(a.1, -a.2.1), (b.1, -b.2.1)], [(a.1, a.2.2), (b.1, b.2.2)], []⟩

def guardedTailValue (P : ℚ) (ts : List GuardedTailInterval) : ClosedExpr :=
  ts.foldr (fun t rest => (t.value P).add rest) ⟨0, [], [], [], []⟩

theorem guardedTail_integral_eval (U P : ℚ) (ts : List GuardedTailInterval)
    (hU : 0 < U) (hP : 0 < P)
    (hts : ∀ t ∈ ts, U ≤ t.lower ∧ t.lower < t.upper ∧ t.upper ≤ U + P)
    (hInt : IntegrableOn (guardedTailIntegrand U P ts) (Ioi (U : ℝ))) :
    (∫ u in Ioi (U : ℝ), guardedTailIntegrand U P ts u) = (guardedTailValue P ts).eval := by
  classical
  let G := guardedTailIntegrand U P ts
  let p : ℝ := P
  let start : ℝ := U
  have hp : 0 < p := Rat.cast_pos.mpr hP
  let l (m : ℕ) : ℝ := start + p * m
  let band (m : ℕ) := Ioc (l m) (l (m + 1))
  have hUnion : (⋃ m : ℕ, band m) = Ioi start := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_Ioi]
    constructor
    · rintro ⟨m, hm⟩
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      exact (le_add_of_nonneg_right (mul_nonneg hp.le hm0)).trans_lt hm.1
    · intro hu
      have hx : (u - start) / p ∈ Ioi (0 : ℝ) := div_pos (sub_pos.mpr hu) hp
      rw [show Ioi (0 : ℝ) =
        ⋃ m : ℕ, Ioc (((0 + m : ℕ) : ℝ)) (((0 + m : ℕ) : ℝ) + 1) by
          simpa only [Nat.cast_zero] using (iUnion_Ioc_nat 0).symm] at hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
      have h₁ := (lt_div_iff₀ hp).mp hm.1
      have h₂ := (div_le_iff₀ hp).mp hm.2
      refine ⟨m, ?_, ?_⟩
      · dsimp [l]
        push_cast at h₁
        linarith
      · dsimp [l]
        push_cast at h₂ ⊢
        linarith
  have hDisjoint : Pairwise (Function.onFun Disjoint band) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (l (i + 1)) ≤ l j := by
        unfold l
        gcongr
        omega
      exact (hxj.1.not_ge (hxi.2.trans h'))
    · have h' : (l (j + 1)) ≤ l i := by
        unfold l
        gcongr
        omega
      exact (hxi.1.not_ge (hxj.2.trans h'))
  let f (m : ℕ) := ∫ u in band m, G u
  have hHS : HasSum f (∫ u in Ioi start, G u) := by
    have hs : HasSum f (∫ u in ⋃ m : ℕ, band m, G u) :=
      hasSum_integral_iUnion (μ := volume) (f := G)
      (fun _ => measurableSet_Ioc) hDisjoint
      (by rw [hUnion]; exact hInt)
    rw [hUnion] at hs
    exact hs
  have hPeriod (m : ℕ) :
      f m = (ts.map fun t => t.pole P false m + t.pole P true m).sum := by
    let W := Ioo (l m) (l (m + 1))
    let q : ℝ := p * m
    have hG : EqOn G (fun u => (ts.map fun t => t.phase q u).sum) W := by
      intro u hu
      change l m < u ∧ u < l (m + 1) at hu
      have hFloor : ⌊(u - start) / p⌋ = (m : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor
        · apply (le_div_iff₀ hp).mpr
          dsimp [l] at hu
          linarith only [hu.1]
        · apply (div_lt_iff₀ hp).mpr
          dsimp [l] at hu
          push_cast at hu
          linarith only [hu.2]
      simp [G, guardedTailIntegrand, start, p, q, hFloor]
    have hEach (t : GuardedTailInterval) (ht : t ∈ ts) :
        IntegrableOn (t.phase q) W ∧
          (∫ u in W, t.phase q u) = t.pole P false m + t.pole P true m := by
      obtain ⟨hlo, hlt, hhi⟩ := hts t ht
      have h := guardedTail_phase_eval t P m hP (hU.trans_le hlo) hlt
      have hlo' : start ≤ (t.lower : ℝ) := Rat.cast_le.mpr hlo
      have hhi' : (t.upper : ℝ) ≤ start + p := by
        change (t.upper : ℝ) ≤ (U : ℝ) + (P : ℝ)
        exact_mod_cast hhi
      have hsub : Ioo (q + (t.lower : ℝ)) (q + (t.upper : ℝ)) ⊆ W := by
        intro u hu
        refine ⟨?_, ?_⟩
        · dsimp [l]
          linarith only [hlo', hu.1]
        · dsimp [l, q] at *
          push_cast
          linarith only [hhi', hu.2]
      have he : (∫ u in W, t.phase q u) = ∫ u : ℝ, t.phase q u := by
        unfold GuardedTailInterval.phase
        rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset hsub]
      exact ⟨h.1.integrableOn, he.trans h.2⟩
    have hList (ys : List GuardedTailInterval) (hy : ∀ t ∈ ys, t ∈ ts) :
        IntegrableOn (fun u => (ys.map fun t => t.phase q u).sum) W ∧
          (∫ u in W, (ys.map fun t => t.phase q u).sum) =
            (ys.map fun t => t.pole P false m + t.pole P true m).sum := by
      induction ys with
      | nil =>
        change IntegrableOn (fun _ : ℝ => (0 : ℝ)) W ∧ _
        simp [List.map_nil, List.sum_nil, integrableOn_zero]
      | cons t ys ih =>
        have h := hEach t (hy t (by simp))
        have hr := ih (fun a ha => hy a (by simp [ha]))
        simp only [List.map_cons, List.sum_cons]
        exact ⟨h.1.add hr.1, by rw [integral_add h.1 hr.1, h.2, hr.2]⟩
    change (∫ u in Ioc (l m) (l (m + 1)), G u) = _
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hG]
    exact (hList ts (fun _ ht => ht)).2
  let r (i : Fin ts.length × Fin 2) :=
    ts[i.1].residues P (decide (i.2 = 1))
  have hY (i : Fin ts.length × Fin 2) : 0 < (r i).1 := by
    have h := hts ts[i.1] (List.getElem_mem i.1.isLt)
    change 0 < ts[i.1].endPoint (decide (i.2 = 1)) / P
    apply div_pos _ hP
    unfold GuardedTailInterval.endPoint
    split
    · exact (hU.trans_le h.1).trans h.2.1
    · exact hU.trans_le h.1
  have mapSum (g : GuardedTailInterval → ℝ) :
      (ts.map g).sum = ∑ i : Fin ts.length, g ts[i] := by
    calc
      (ts.map g).sum = ((List.ofFn (fun i : Fin ts.length => ts[i])).map g).sum := by
        exact (congrArg (fun xs : List GuardedTailInterval => (xs.map g).sum)
          (List.ofFn_getElem (xs := ts))).symm
      _ = (List.ofFn (fun i : Fin ts.length => g ts[i])).sum := by
        rw [List.map_ofFn]
        rfl
      _ = _ := List.sum_ofFn
  have hPF (m : ℕ) :
      f m = ∑ i : Fin ts.length × Fin 2, (
        ((r i).2.1 : ℝ) / ((m : ℝ) + ((r i).1 : ℝ)) +
          ((r i).2.2 : ℝ) / ((m : ℝ) + ((r i).1 : ℝ)) ^ 2) := by
    rw [hPeriod, mapSum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fin.sum_univ_two, r, GuardedTailInterval.pole]
  have hSpec := hasSum_psi_combo Finset.univ
    (fun i => ((r i).2.1 : ℝ)) (fun i => ((r i).2.2 : ℝ)) (fun i => ((r i).1 : ℝ))
    (fun i _ => Rat.cast_pos.mpr (hY i)) f hPF hHS.summable
  have hVal (ys : List GuardedTailInterval) : (guardedTailValue P ys).eval =
      (ys.map fun t =>
        let a := t.residues P false
        let b := t.residues P true
        (-((a.2.1 : ℚ) : ℝ) * Eval.psiR (a.1 : ℝ) +
          (a.2.2 : ℝ) * psi1R (a.1 : ℝ)) +
        (-((b.2.1 : ℚ) : ℝ) * Eval.psiR (b.1 : ℝ) +
          (b.2.2 : ℝ) * psi1R (b.1 : ℝ))).sum := by
    have he (t : GuardedTailInterval) :
        (t.value P).eval =
          let a := t.residues P false
          let b := t.residues P true
          (-((a.2.1 : ℚ) : ℝ) * Eval.psiR (a.1 : ℝ) +
            (a.2.2 : ℝ) * psi1R (a.1 : ℝ)) +
          (-((b.2.1 : ℚ) : ℝ) * Eval.psiR (b.1 : ℝ) +
            (b.2.2 : ℝ) * psi1R (b.1 : ℝ)) := by
      simp [GuardedTailInterval.value, ClosedExpr.eval, ClosedExpr.evalTerms, Rat.cast_neg]
      ring
    induction ys with
    | nil => simp [guardedTailValue, ClosedExpr.eval, ClosedExpr.evalTerms]
    | cons t ts ih =>
      change ((t.value P).add (guardedTailValue P ts)).eval = _
      rw [ClosedExpr.eval_add, he, ih]
      rfl
  rw [hVal ts, mapSum]
  have hOut := hHS.unique hSpec.2
  rw [hOut, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.sum_univ_two, r]

#print axioms guardedTail_integral_eval

theorem guardedTail_integral_eval_gauss (U P : ℚ) (ts : List GuardedTailInterval)
    (hU : 0 < U) (hP : 0 < P)
    (hts : ∀ t ∈ ts, U ≤ t.lower ∧ t.lower < t.upper ∧ t.upper ≤ U + P)
    (hInt : IntegrableOn (guardedTailIntegrand U P ts) (Ioi (U : ℝ))) :
    (∫ u in Ioi (U : ℝ), guardedTailIntegrand U P ts u) =
      ((guardedTailValue P ts).norm.collapseDigammaGrids).eval := by
  rw [ClosedExpr.eval_collapseDigammaGrids, ClosedExpr.eval_norm]
  exact guardedTail_integral_eval U P ts hU hP hts hInt

noncomputable def guardedTailPhysicalDensity (U P : ℚ) (ts : List GuardedTailInterval)
    (x : ℝ) : ℝ :=
  (Ioo 0 (U : ℝ)⁻¹).indicator
    (fun w => (w⁻¹) ^ 2 * guardedTailIntegrand U P ts w⁻¹) x

private theorem guardedTailPhysical_integrable_eval (U P : ℚ) (ts : List GuardedTailInterval)
    (hU : 0 < U) (hP : 0 < P)
    (hts : ∀ t ∈ ts, U ≤ t.lower ∧ t.lower < t.upper ∧ t.upper ≤ U + P)
    (hInt : IntegrableOn (guardedTailIntegrand U P ts) (Ioi (U : ℝ))) :
    Integrable (guardedTailPhysicalDensity U P ts) ∧
      (∫ x : ℝ, guardedTailPhysicalDensity U P ts x) = (guardedTailValue P ts).eval := by
  let F (x : ℝ) := (x⁻¹) ^ 2 * guardedTailIntegrand U P ts x⁻¹
  let a : ℝ := U
  have ha : 0 < a := Rat.cast_pos.mpr hU
  have himg : (fun x : ℝ => x⁻¹) '' Ioi a = Ioo 0 a⁻¹ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨inv_pos.mpr (ha.trans hx), inv_strictAnti₀ ha hx⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨y⁻¹, (lt_inv_comm₀ ha hy).mpr hy', inv_inv y⟩
  have hDeriv (x : ℝ) (hx : x ∈ Ioi a) :
      HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(x ^ 2)⁻¹) (Ioi a) x :=
    (hasDerivAt_inv (ha.trans hx).ne').hasDerivWithinAt
  have hInj : InjOn (fun x : ℝ => x⁻¹) (Ioi a) := by
    intro x hx y hy hxy
    simpa using congrArg Inv.inv hxy
  have hJac (u : ℝ) (hu : u ∈ Ioi a) :
      |-(u ^ 2)⁻¹| • F u⁻¹ = guardedTailIntegrand U P ts u := by
    have hu0 : 0 < u := ha.trans hu
    rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hu0 2)), smul_eq_mul]
    dsimp only [F]
    rw [inv_inv]
    field_simp [hu0.ne']
  have hTransport := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hDeriv hInj F
  rw [himg] at hTransport
  have hf : IntegrableOn F (Ioo 0 a⁻¹) :=
    hTransport.mpr (hInt.congr_fun (fun u hu => (hJac u hu).symm) measurableSet_Ioi)
  refine ⟨hf.integrable_indicator measurableSet_Ioo, ?_⟩
  unfold guardedTailPhysicalDensity
  rw [integral_indicator measurableSet_Ioo]
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj F
  rw [himg] at hv
  have hI : (∫ x in Ioo 0 a⁻¹, F x) =
      ∫ u in Ioi a, guardedTailIntegrand U P ts u := by
    rw [hv]
    exact setIntegral_congr_fun measurableSet_Ioi hJac
  exact hI.trans (guardedTail_integral_eval U P ts hU hP hts hInt)

def guardedIntegralValue (coord : GuardedCoordinate) (head : List GuardedAffineInterval)
    (P : ℚ) (tail : List GuardedTailInterval) : ClosedExpr :=
  ((⟨guardedAffineValue coord head, [], [], [], []⟩ : ClosedExpr).add
    (guardedTailValue P tail)).norm.collapseDigammaGrids

theorem guardedIntegral_eval (coord : GuardedCoordinate) (head : List GuardedAffineInterval)
    (U P : ℚ) (tail : List GuardedTailInterval)
    (hHead : ∀ t ∈ head, coord = .reciprocal → 0 < t.lower)
    (hU : 0 < U) (hP : 0 < P)
    (hts : ∀ t ∈ tail, U ≤ t.lower ∧ t.lower < t.upper ∧ t.upper ≤ U + P)
    (hInt : IntegrableOn (guardedTailIntegrand U P tail) (Ioi (U : ℝ))) :
    (∫ x : ℝ, guardedAffineDensity coord head x + guardedTailPhysicalDensity U P tail x) =
      (guardedIntegralValue coord head P tail).eval := by
  have hh := guardedAffine_integrable_eval coord head hHead
  have ht := guardedTailPhysical_integrable_eval U P tail hU hP hts hInt
  rw [integral_add hh.1 ht.1, hh.2, ht.2, guardedIntegralValue,
    ClosedExpr.eval_collapseDigammaGrids, ClosedExpr.eval_norm, ClosedExpr.eval_add]
  simp [ClosedExpr.eval, ClosedExpr.evalTerms]

#print axioms guardedIntegral_eval

def guardedTailEmit (U P : ℚ) (ts : List RootTailTerm) : List GuardedTailInterval :=
  ts.filterMap fun t =>
    let i := guardedClip U (U + P) t.guards
    if i.live then some ⟨i.lower.toRat, i.upper.toRat, t.coeff⟩ else none

theorem guardedTailEmit_bounds (U P : ℚ) (ts : List RootTailTerm)
    {t : GuardedTailInterval} (ht : t ∈ guardedTailEmit U P ts) :
    U ≤ t.lower ∧ t.lower < t.upper ∧ t.upper ≤ U + P := by
  obtain ⟨a, _, he⟩ := List.mem_filterMap.mp ht
  let i := guardedClip U (U + P) a.guards
  have hb := guardedClip_bounds U (U + P) a.guards
  change (if i.live then some ⟨i.lower.toRat, i.upper.toRat, a.coeff⟩ else none) =
    some t at he
  split at he
  · rename_i hLive
    injection he with h
    subst t
    exact ⟨(hb.2.2 hLive).1, (RootFraction.toRat_lt _ _ hb.1 hb.2.1).mp hLive,
      (hb.2.2 hLive).2⟩
  · contradiction

theorem guardedIntegral_guards_eval (coord : GuardedCoordinate) (lo hi : ℚ)
    (head : List GuardedAffineTerm) (U P : ℚ) (tail : List RootTailTerm)
    (hLo : coord = .reciprocal → 0 < lo) (hU : 0 < U) (hP : 0 < P)
    (hInt : IntegrableOn (guardedTailIntegrand U P (guardedTailEmit U P tail)) (Ioi (U : ℝ))) :
    (∫ x : ℝ, guardedAffineDensity coord (guardedAffineEmit lo hi head) x +
        guardedTailPhysicalDensity U P (guardedTailEmit U P tail) x) =
      (guardedIntegralValue coord (guardedAffineEmit lo hi head) P (guardedTailEmit U P tail)).eval :=
  guardedIntegral_eval coord _ U P _
    (fun t ht hc => (hLo hc).trans_le (guardedAffineEmit_bounds lo hi head ht).1)
    hU hP (fun _ ht => guardedTailEmit_bounds U P tail ht) hInt

#print axioms guardedIntegral_guards_eval

end CatalanCore.Uniform.Content.Generic.UR
