module

public import CatalanCore.Uniform.Decay.Machine.EPClear

@[expose] public section

/-!# DF08 (trial): the tail check (C7), for contours with bounded arcs and rays

`EP.tailCheck` certifies, species by species: (a) the bounded part of the contour (vertices and segments, read
through the enclosures of the place ends) and the supports are covered by balls on which every map `φ_pk` is
evaluable, so the images of the bounded part are bounded; (b) every contour RAY `(v, d)` carries H3 because the
field grows linearly along it (DESIGN-TS4B-FEET A7): `Re(Φ_k^β − ℓ_k)(v + t d) ≥ a t − C` with
`a = EP.speciesRayRate k β d > 0`. The logarithmic part of `fieldPhi` and the factor `∏(1 + ‖φ_pk‖)^defect` are
`O(log t)` and polynomial, so the integrand of H3 is `O(e^{−θ a t})`. The computed form of the rate is
`(stripRate_k + stripInc_β) π |Im d| + Re(linear_k · d)`, the net coefficient of the `z log z` term of `V_k`
(the sum of the residues of `V''`) being `0` because `V''` has degree `≤ −2` (`EPField.degTwo`, a rational
degree test); each map `φ_pk` has no pole on the ray (`rayOK` from the lower corner of the vertex box, with the
Cauchy bound of its denominator). The continuum measure of a contour with rays is σ-finite
(`EP.contMeasure_sigmaFinite`); its bounded part is finite (`EP.finContMeasure_finite`) and `EP.contMeasure_eq` splits
it into the bounded part and the rays.
Clearance (C) on a ray: vacuous for a one-sign species (`EP.clearCheckAt` short-circuits); an opposite-sign pair
with a ray keeps abstaining (outside the design space: no record has one).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.Eval
open MeasureTheory

/-- `V''` has degree at most `−2` (or is zero): the sum of its residues vanishes, so the double primitive has no
`z log z` term (the net real coefficient of `z log z` in `V` is `0`). A rational degree test. -/
def EPField.degTwo (f : EPField) : Prop :=
  RatFunc.num f.Vpp = 0 ∨ (RatFunc.num f.Vpp).natDegree + 2 ≤ (RatFunc.denom f.Vpp).natDegree

/-- The linear growth rate of the field of species `k` on bank `β` along the direction `d`:
`(stripRate_k + stripInc_β) π |Im d| + Re(linear_k · d)`. -/
noncomputable def EP.speciesRayRate (ep : EP) (k : Fin ep.nSp) (β : ℕ) (d : ℚ × ℚ) : ℝ :=
  ((((ep.species k).field.stripRate : ℝ) + ((ep.species k).stripInc β : ℝ)) * Real.pi * |(d.2 : ℝ)|) +
    ((ep.species k).field.linear * (⟨(d.1 : ℝ), (d.2 : ℝ)⟩ : ℂ)).re

open Classical in
/-- The ray clause of the tail check for the ray `r = (v, d)` of an arc of species `k` on bank `β`: `V''` has
degree `≤ −2`, the rate is positive, and no map `φ_pk` has a pole on the ray. -/
noncomputable def EP.rayTail (ep : EP) (enc : ℕ → Option RatInterval) (k : Fin ep.nSp) (β : ℕ)
    (r : (Endpoint × ℚ) × (ℚ × ℚ)) : Bool :=
  decide ((ep.species k).field.degTwo) && decide (0 < ep.speciesRayRate k β r.2) &&
    (List.finRange ep.nPl).all fun p =>
      match ep.maps p k with
      | none => true
      | some f => (Arc.vertQ enc r.1).any fun u => rayOK f.poleBound (u.1.1 - u.2, u.1.2) r.2

/-- Every species' contour has bounded part covered with the images bounded, and every contour ray carries the
tail clause. -/
noncomputable def EP.tailCheckAt (S N : ℕ) (ep : EP) (enc : ℕ → Option RatInterval) : Bool :=
  (List.finRange ep.nSp).all fun k =>
    (match speciesPieces S N enc ep k with
      | none => false
      | some L => (List.finRange ep.nPl).all fun p => (imageBalls S ep p k L).isSome) &&
    ((ep.species k).contour.getD []).all fun a => a.rays.all fun r => ep.rayTail enc k a.bank r

noncomputable def EP.tailCheck (ep : EP) (enc : ℕ → Option RatInterval) : Bool :=
  EP.tailCheckAt (scaleOf 128) 256 ep enc

/-- A point far from the disc of radius `B` is not a pole of a function whose poles have modulus `< B`. -/
theorem RatFun.denom_ne_of_far (f : RatFun) {z : ℂ}
    (hfar : (f.poleBound : ℝ) < z.re ∨ z.im < -(f.poleBound : ℝ) ∨ (f.poleBound : ℝ) < z.im) :
    f.denomC.eval z ≠ 0 := by
  intro h0
  have hz : z ∈ f.poles := (f.mem_poles_iff z).mpr h0
  have hb := f.norm_pole_lt hz
  have hre := Complex.abs_re_le_norm z
  have him := Complex.abs_im_le_norm z
  rcases hfar with h1 | h1 | h1
  · linarith [le_abs_self z.re]
  · linarith [neg_abs_le z.im]
  · linarith [le_abs_self z.im]

/-- **The ray-rate lemma** (replaces `EP.rays_empty_of_tailCheck`): a passed tail check gives, for every ray
`(v, d)` of every arc of species `k` (bank `β`), that `V_k''` has degree `≤ −2`, that the rate of linear growth
of the field along `d` is positive, and that at every resolver whose ends lie in their enclosures no map `φ_pk`
has a pole on the ray. -/
theorem EP.rayRate_of_tailCheckAt {S N : ℕ} {ep : EP} {enc : ℕ → Option RatInterval}
    (h : ep.tailCheckAt S N enc = true) (k : Fin ep.nSp) :
    ∀ a ∈ (ep.species k).contour.getD [], ∀ r ∈ a.rays,
      (ep.species k).field.degTwo ∧ 0 < ep.speciesRayRate k a.bank r.2 ∧
      ∀ pt : ℕ → ℝ, Endpoint.EnclSound enc pt → ∀ (p : Fin ep.nPl) (f : RatFun), ep.maps p k = some f →
        ∀ t : ℝ, 0 ≤ t →
          f.denomC.eval (qc pt r.1 + (t : ℂ) * qc pt (Endpoint.rational r.2.1, r.2.2)) ≠ 0 := by
  intro a ha r hr
  simp only [EP.tailCheckAt, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h2 := ((Bool.and_eq_true _ _).mp (h k)).2
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 a ha) r hr
  simp only [EP.rayTail, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at h3
  obtain ⟨⟨hdeg, hrate⟩, hmaps⟩ := h3
  refine ⟨hdeg, hrate, fun pt hE p f hf t ht => ?_⟩
  have h4 := hmaps p
  rw [hf] at h4
  try dsimp only at h4
  obtain ⟨u, hu⟩ : ∃ u, Arc.vertQ enc r.1 = some u := by
    cases hq : Arc.vertQ enc r.1 with
    | none => simp [hq] at h4
    | some u => exact ⟨u, rfl⟩
  rw [hu, Option.any_some] at h4
  exact RatFun.denom_ne_of_far f (Arc.far_of_rayOK hE hu h4 ht)

instance segMeasure_finite (pt : ℕ → ℝ) (p q : Endpoint × ℚ) : IsFiniteMeasure (segMeasure pt p q) := by
  refine ⟨?_⟩
  unfold segMeasure
  rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable]
  · simp only [smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  · exact (by fun_prop : Measurable fun t : ℝ => qc pt p + (t : ℂ) * (qc pt q - qc pt p)).aemeasurable
  · exact MeasurableSet.univ

instance Arc.finMeasure_finite (a : Arc) (pt : ℕ → ℝ) : IsFiniteMeasure (a.finMeasure pt) := by
  unfold Arc.finMeasure
  have : ∀ L : List ((Endpoint × ℚ) × (Endpoint × ℚ)),
      IsFiniteMeasure ((L.map fun s => segMeasure pt s.1 s.2).sum) := by
    intro L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; infer_instance
    | cons s L ih => simp only [List.map_cons, List.sum_cons]; have := ih; infer_instance
  exact this _

/-- The bounded part of the continuum measure of every species is finite. -/
instance EP.finContMeasure_finite (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) :
    IsFiniteMeasure (ep.finContMeasure pt k) := by
  unfold EP.finContMeasure
  have : ∀ L : List Arc,
      IsFiniteMeasure ((L.map fun a => Measure.map (fun z : ℂ => ((z, 0, a.bank) : Site)) (a.finMeasure pt)).sum) := by
    intro L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; infer_instance
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      have := ih
      have : IsFiniteMeasure (Measure.map (fun z : ℂ => ((z, 0, a.bank) : Site)) (a.finMeasure pt)) :=
        Measure.isFiniteMeasure_map _ _
      infer_instance
  exact this _

/-- Every arc measure is σ-finite (the ray measure is the pushforward of Lebesgue measure on `[0, ∞)` under an
injective affine map, or `0`). -/
instance rayMeasure_sigmaFinite (pt : ℕ → ℝ) (v : Endpoint × ℚ) (d : ℚ × ℚ) :
    SigmaFinite (rayMeasure pt v d) := by
  unfold rayMeasure
  set w : ℂ := qc pt (Endpoint.rational d.1, d.2) with hw
  by_cases h0 : w = 0
  · rw [h0]
    simp only [norm_zero, ENNReal.ofReal_zero, zero_smul]
    infer_instance
  · set g : ℝ → ℂ := fun t => qc pt v + (t : ℂ) * w with hg
    have hgm : Measurable g := by rw [hg]; fun_prop
    have hinj : Function.Injective g := by
      intro a b hab
      have : ((a : ℂ) - b) * w = 0 := by simp only [hg] at hab; linear_combination hab
      rcases mul_eq_zero.1 this with h1 | h1
      · exact_mod_cast sub_eq_zero.1 h1
      · exact absurd h1 h0
    have hemb : MeasurableEmbedding g := hgm.measurableEmbedding hinj
    have : SigmaFinite (Measure.map g (volume.restrict (Set.Ici (0 : ℝ)))) := hemb.sigmaFinite_map
    have e : ENNReal.ofReal ‖w‖ = ((‖w‖₊ : NNReal) : ENNReal) :=
      ENNReal.ofReal_eq_coe_nnreal (norm_nonneg w)
    have hc : ENNReal.ofReal ‖w‖ • Measure.map g (volume.restrict (Set.Ici (0 : ℝ))) =
        (‖w‖₊ : NNReal) • Measure.map g (volume.restrict (Set.Ici (0 : ℝ))) := by
      rw [e]
      exact Measure.coe_nnreal_smul _ _
    rw [hc]
    infer_instance

theorem list_sum_sigmaFinite {α ι : Type*} [MeasurableSpace α] (L : List ι) (μ : ι → Measure α)
    (h : ∀ i ∈ L, SigmaFinite (μ i)) : SigmaFinite ((L.map μ).sum) := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; infer_instance
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    infer_instance

instance Arc.measure_sigmaFinite (a : Arc) (pt : ℕ → ℝ) : SigmaFinite (a.measure pt) := by
  unfold Arc.measure Arc.finMeasure Arc.rayPart
  have : SigmaFinite ((a.segs.map fun s => segMeasure pt s.1 s.2).sum) :=
    list_sum_sigmaFinite _ _ fun s _ => by have := segMeasure_finite pt s.1 s.2; infer_instance
  have : SigmaFinite ((a.rays.map fun r => rayMeasure pt r.1 r.2).sum) :=
    list_sum_sigmaFinite _ _ fun r _ => rayMeasure_sigmaFinite pt r.1 r.2
  infer_instance

/-- The continuum measure of every species is σ-finite, with or without contour rays. -/
instance EP.contMeasure_sigmaFinite (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) :
    SigmaFinite (ep.contMeasure pt k) := by
  unfold EP.contMeasure
  refine list_sum_sigmaFinite _ _ fun a _ => ?_
  have hemb : MeasurableEmbedding (fun z : ℂ => ((z, 0, a.bank) : Site)) :=
    (by fun_prop : Measurable fun z : ℂ => ((z, 0, a.bank) : Site)).measurableEmbedding
      (fun x y hxy => by simpa using congrArg Prod.fst hxy)
  have := Arc.measure_sigmaFinite a pt
  exact hemb.sigmaFinite_map

/-- The images of the bounded part of the contour are bounded (the rays carry the tail clause,
`EP.rayRate_of_tailCheckAt`). -/
theorem EP.image_bdd_of_tailCheck {S N : ℕ} (hS : 0 < S) (hN : 0 < N) {ep : EP} {enc : ℕ → Option RatInterval}
    (h : ep.tailCheckAt S N enc = true) (pt : ℕ → ℝ) (hE : Endpoint.EnclSound enc pt) :
    ∃ R : ℝ, ∀ (p : Fin ep.nPl) (k : Fin ep.nSp) (x : Site), x.2.1 = 0 →
      x.1 ∈ (⋃ a ∈ (ep.species k).contour.getD [], a.finPts pt) → ‖ep.image p k x‖ ≤ R := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  simp only [EP.tailCheckAt, List.all_eq_true, List.mem_finRange, true_implies] at h
  have key : ∀ (p : Fin ep.nPl) (k : Fin ep.nSp), ∃ R : ℝ, 0 ≤ R ∧
      ∀ x : Site, x.2.1 = 0 → x.1 ∈ (⋃ a ∈ (ep.species k).contour.getD [], a.finPts pt) →
        ‖ep.image p k x‖ ≤ R := by
    intro p k
    have hk := ((Bool.and_eq_true _ _).mp (h k)).1
    obtain ⟨L, hL⟩ : ∃ L, speciesPieces S N enc ep k = some L := by
      cases hq : speciesPieces S N enc ep k with
      | none => simp [hq] at hk
      | some L => exact ⟨L, rfl⟩
    rw [hL] at hk
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hk
    have hp := hk p
    obtain ⟨I, hI⟩ : ∃ I, imageBalls S ep p k L = some I := by
      cases hq : imageBalls S ep p k L with
      | none => simp [hq] at hp
      | some I => exact ⟨I, rfl⟩
    refine ⟨(I.map fun b => ((b.l1 : ℝ) + b.rad) / S).sum,
      List.sum_nonneg (fun r hr => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
        positivity), fun x hx0 hx => ?_⟩
    obtain ⟨b, hb, hbc⟩ := (speciesPieces_cover hS hN hL pt hE).1 x hx0 hx
    obtain ⟨b', hb', hb'c⟩ := imageBalls_sound hS hI hb x hbc
    have h1 : ‖ep.image p k x‖ ≤ ‖b'.cen S‖ + (b'.rad : ℝ) / S := by
      have := norm_add_le (ep.image p k x - b'.cen S) (b'.cen S)
      have h2 : ‖ep.image p k x - b'.cen S‖ ≤ (b'.rad : ℝ) / S := hb'c
      calc ‖ep.image p k x‖ = ‖(ep.image p k x - b'.cen S) + b'.cen S‖ := by rw [sub_add_cancel]
        _ ≤ ‖ep.image p k x - b'.cen S‖ + ‖b'.cen S‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h3 : ‖b'.cen S‖ ≤ (b'.l1 : ℝ) / S := FBall.norm_cen_le hS b'
    have h4 : ((b'.l1 : ℝ) + b'.rad) / S ≤ (I.map fun b => ((b.l1 : ℝ) + b.rad) / S).sum :=
      List.single_le_sum (fun r hr => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
        positivity) _ (List.mem_map.mpr ⟨b', hb', rfl⟩)
    calc ‖ep.image p k x‖ ≤ _ := h1
      _ ≤ ((b'.l1 : ℝ) + b'.rad) / S := by rw [add_div]; linarith
      _ ≤ _ := h4
  choose R hR0 hR using key
  refine ⟨∑ p, ∑ k, R p k, fun p k x hx0 hx => ?_⟩
  calc ‖ep.image p k x‖ ≤ R p k := hR p k x hx0 hx
    _ ≤ ∑ k', R p k' := Finset.single_le_sum (f := fun k' => R p k') (fun k' _ => hR0 p k')
        (Finset.mem_univ k)
    _ ≤ ∑ p', ∑ k', R p' k' := Finset.single_le_sum (f := fun p' => ∑ k', R p' k')
        (fun p' _ => Finset.sum_nonneg fun k' _ => hR0 p' k') (Finset.mem_univ p)

end CatalanCore.Uniform.Decay.Machine
