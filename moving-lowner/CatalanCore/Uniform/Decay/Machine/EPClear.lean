module

public import CatalanCore.Uniform.Decay.Machine.EPChecks

@[expose] public section

/-!# DF08 (trial): clearance of the images of the supports (`EP.clearCheck`), part 1: balls over segments

A segment `P → Q` of rational Gaussian points is covered by `N` balls (`segPieces`); every point of the segment
lies in one of them (`segPieces_cover`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.Eval

/-- `N` balls (scale `S`) covering the segment `P → Q`, whose ends may move within `r` of `P` and `Q` in the real
direction (a vertex whose real end is a place, read through the box of its enclosure, `Arc.vertQ`; `r = 0` for
rational ends): the `j`-th is centred at the point `t = j/N` of the rational segment, with radius enlarged by
`r`. -/
def segPieces (S N : ℕ) (P Q : ℚ × ℚ) (r : ℚ) : List FBall :=
  (List.range N).map fun (j : ℕ) =>
    let t : ℚ := (j : ℚ) / N
    ⟨⌊(P.1 + t * (Q.1 - P.1)) * S⌋, ⌊(P.2 + t * (Q.2 - P.2)) * S⌋,
      ⌈((|Q.1 - P.1| + |Q.2 - P.2|) * S) / N⌉₊ + ⌈r * S⌉₊ + 2⟩

theorem floor_gap (q : ℚ) (S : ℕ) :
    0 ≤ (q : ℝ) * S - (⌊q * S⌋ : ℝ) ∧ (q : ℝ) * S - (⌊q * S⌋ : ℝ) < 1 := by
  have h1 := Int.floor_le (q * S)
  have h2 := Int.lt_floor_add_one (q * S)
  have e : ((q * S : ℚ) : ℝ) = (q : ℝ) * S := by push_cast; ring
  have h1' : ((⌊q * S⌋ : ℚ) : ℝ) ≤ ((q * S : ℚ) : ℝ) := Rat.cast_le.mpr h1
  have h2' : ((q * S : ℚ) : ℝ) < ((⌊q * S⌋ : ℚ) : ℝ) + 1 := by
    have := Rat.cast_lt (K := ℝ) |>.mpr h2
    simpa using this
  simp only [e, Rat.cast_intCast] at h1' h2'
  constructor <;> linarith

/-- A segment with one end in a box around `P` and the other in a box around `Q` (real radius `r`, exact
imaginary part) lies in the balls of `segPieces S N P Q r`. -/
theorem segPieces_cover {S N : ℕ} (hS : 0 < S) (hN : 0 < N) (P Q : ℚ × ℚ) {r : ℚ} {p' q' : ℂ}
    (hp : |p'.re - (P.1 : ℝ)| ≤ (r : ℝ)) (hp2 : p'.im = (P.2 : ℝ))
    (hq : |q'.re - (Q.1 : ℝ)| ≤ (r : ℝ)) (hq2 : q'.im = (Q.2 : ℝ)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ b ∈ segPieces S N P Q r, b.Contains S (p' + (t : ℂ) * (q' - p')) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨j, hjN, hj1, hj2⟩ : ∃ j : ℕ, j < N ∧ (j : ℝ) ≤ t * N ∧ t * N ≤ (j : ℝ) + 1 := by
    refine ⟨min ⌊t * N⌋₊ (N - 1), by omega, ?_, ?_⟩
    · rcases min_choice ⌊t * N⌋₊ (N - 1) with h | h
      · rw [h]; exact Nat.floor_le (by positivity)
      · rw [h]
        have h3 : N - 1 ≤ ⌊t * N⌋₊ := by
          have := min_le_left ⌊t * N⌋₊ (N - 1)
          have h4 : min ⌊t * N⌋₊ (N - 1) = N - 1 := h
          omega
        have h5 : ((N - 1 : ℕ) : ℝ) ≤ ((⌊t * N⌋₊ : ℕ) : ℝ) := by exact_mod_cast h3
        have := Nat.floor_le (show 0 ≤ t * N by positivity)
        linarith
    · rcases min_choice ⌊t * N⌋₊ (N - 1) with h | h
      · rw [h]; exact (Nat.lt_floor_add_one _).le
      · rw [h]
        have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
          have h1N : 1 ≤ N := hN
          push_cast [Nat.cast_sub h1N]; ring
        rw [this]
        nlinarith
  refine ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hjN, rfl⟩, ?_⟩
  unfold FBall.Contains
  set a : ℚ := P.1 + (j : ℚ) / N * (Q.1 - P.1) with ha
  set b : ℚ := P.2 + (j : ℚ) / N * (Q.2 - P.2) with hb
  have ha' : (a : ℝ) = (P.1 : ℝ) + (j : ℝ) / N * ((Q.1 : ℝ) - P.1) := by rw [ha]; push_cast; ring
  have hb' : (b : ℝ) = (P.2 : ℝ) + (j : ℝ) / N * ((Q.2 : ℝ) - P.2) := by rw [hb]; push_cast; ring
  obtain ⟨ga0, ga1⟩ := floor_gap a S
  obtain ⟨gb0, gb1⟩ := floor_gap b S
  have htj : |t - (j : ℝ) / N| ≤ 1 / N := by
    rw [abs_le]
    constructor
    · have : (j : ℝ) / N - 1 / N ≤ t := by
        rw [← sub_div, div_le_iff₀ hN']; linarith
      linarith [one_div_pos.mpr hN']
    · have : t ≤ (j : ℝ) / N + 1 / N := by
        rw [← add_div, le_div_iff₀ hN']; linarith
      linarith
  have hre_eq : (p' + (t : ℂ) * (q' - p')).re = p'.re + t * (q'.re - p'.re) := by simp
  have him_eq : (p' + (t : ℂ) * (q' - p')).im = (P.2 : ℝ) + t * ((Q.2 : ℝ) - P.2) := by
    simp [hp2, hq2]
  have hB : |(1 - t) * (p'.re - (P.1 : ℝ)) + t * (q'.re - (Q.1 : ℝ))| ≤ (r : ℝ) := by
    rw [abs_le] at hp hq ⊢
    have e1 := mul_nonneg (sub_nonneg.2 ht1) (by linarith [hp.1] : (0 : ℝ) ≤ p'.re - (P.1 : ℝ) + r)
    have e2 := mul_nonneg ht0 (by linarith [hq.1] : (0 : ℝ) ≤ q'.re - (Q.1 : ℝ) + r)
    have e3 := mul_nonneg (sub_nonneg.2 ht1) (by linarith [hp.2] : (0 : ℝ) ≤ (r : ℝ) - (p'.re - (P.1 : ℝ)))
    have e4 := mul_nonneg ht0 (by linarith [hq.2] : (0 : ℝ) ≤ (r : ℝ) - (q'.re - (Q.1 : ℝ)))
    constructor <;> nlinarith
  have hre : |p'.re + t * (q'.re - p'.re) - (⌊a * S⌋ : ℝ) / S| ≤
      |(Q.1 : ℝ) - P.1| / N + r + 1 / S := by
    have e : p'.re + t * (q'.re - p'.re) - (⌊a * S⌋ : ℝ) / S =
        ((t - (j : ℝ) / N) * ((Q.1 : ℝ) - P.1) +
          ((1 - t) * (p'.re - (P.1 : ℝ)) + t * (q'.re - (Q.1 : ℝ)))) +
          ((a : ℝ) * S - (⌊a * S⌋ : ℝ)) / S := by
      rw [ha']; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hB)) ?_)
    · rw [abs_mul]
      calc |t - (j : ℝ) / N| * |(Q.1 : ℝ) - P.1| ≤ 1 / N * |(Q.1 : ℝ) - P.1| :=
            mul_le_mul_of_nonneg_right htj (abs_nonneg _)
        _ = _ := by ring
    · rw [abs_of_nonneg (div_nonneg ga0 hS'.le)]
      exact (div_le_div_of_nonneg_right ga1.le hS'.le)
  have him : |(P.2 : ℝ) + t * ((Q.2 : ℝ) - P.2) - (⌊b * S⌋ : ℝ) / S| ≤
      |(Q.2 : ℝ) - P.2| / N + 1 / S := by
    have e : (P.2 : ℝ) + t * ((Q.2 : ℝ) - P.2) - (⌊b * S⌋ : ℝ) / S =
        (t - (j : ℝ) / N) * ((Q.2 : ℝ) - P.2) + ((b : ℝ) * S - (⌊b * S⌋ : ℝ)) / S := by
      rw [hb']; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      calc |t - (j : ℝ) / N| * |(Q.2 : ℝ) - P.2| ≤ 1 / N * |(Q.2 : ℝ) - P.2| :=
            mul_le_mul_of_nonneg_right htj (abs_nonneg _)
        _ = _ := by ring
    · rw [abs_of_nonneg (div_nonneg gb0 hS'.le)]
      exact (div_le_div_of_nonneg_right gb1.le hS'.le)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, FBall.cen_re, FBall.cen_im]
  rw [hre_eq, him_eq]
  have hrad : (((|Q.1 - P.1| + |Q.2 - P.2|) * S / N : ℚ) : ℝ) ≤
      ((⌈((|Q.1 - P.1| + |Q.2 - P.2|) * S) / N⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_ceil _
  have hrad' : ((|Q.1 - P.1| + |Q.2 - P.2| : ℚ) : ℝ) * S / N ≤
      ((⌈((|Q.1 - P.1| + |Q.2 - P.2|) * S) / N⌉₊ : ℕ) : ℝ) := by
    simpa using hrad
  have hrr : ((r * S : ℚ) : ℝ) ≤ ((⌈r * S⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_ceil _
  have hrr' : (r : ℝ) * S ≤ ((⌈r * S⌉₊ : ℕ) : ℝ) := by
    simpa using hrr
  have hab : (((|Q.1 - P.1| + |Q.2 - P.2| : ℚ)) : ℝ) = |(Q.1 : ℝ) - P.1| + |(Q.2 : ℝ) - P.2| := by
    push_cast; rfl
  rw [hab] at hrad'
  push_cast
  have key : (|(Q.1 : ℝ) - P.1| + |(Q.2 : ℝ) - P.2|) / N + 2 / S + r ≤
      (((⌈((|Q.1 - P.1| + |Q.2 - P.2|) * S) / N⌉₊ : ℕ) : ℝ) + ((⌈r * S⌉₊ : ℕ) : ℝ) + 2) / S := by
    rw [← sub_nonneg]
    have : (((⌈((|Q.1 - P.1| + |Q.2 - P.2|) * S) / N⌉₊ : ℕ) : ℝ) + ((⌈r * S⌉₊ : ℕ) : ℝ) + 2) / S -
        ((|(Q.1 : ℝ) - P.1| + |(Q.2 : ℝ) - P.2|) / N + 2 / S + r) =
        ((((⌈((|Q.1 - P.1| + |Q.2 - P.2|) * S) / N⌉₊ : ℕ) : ℝ) -
          (|(Q.1 : ℝ) - P.1| + |(Q.2 : ℝ) - P.2|) * S / N) + (((⌈r * S⌉₊ : ℕ) : ℝ) - r * S)) / S := by
      field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) hS'.le
  calc _ ≤ (|(Q.1 : ℝ) - P.1| / N + r + 1 / S) + (|(Q.2 : ℝ) - P.2| / N + 1 / S) := add_le_add hre him
    _ = (|(Q.1 : ℝ) - P.1| + |(Q.2 : ℝ) - P.2|) / N + 2 / S + r := by ring
    _ ≤ _ := key

/-! ## Rational maps on balls -/

theorem list_range_sum' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem cpolyAt_ratCFP (p : Polynomial ℚ) (x : Fin 0 → ℝ) (z : ℂ) :
    cpolyAt (ratCFP p) x z = (p.map (algebraMap ℚ ℂ)).eval z := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  unfold cpolyAt ratCFP
  simp only [CandidatePolynomial.eval, List.map_map, List.map_nil, List.sum_nil, mul_zero, add_zero]
  rw [list_range_sum']
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Function.comp_def, CandidatePolynomial.evalMonomial, Fintype.prod_option]
  exact fun h => absurd rfl h

/-- A rational function as a `CurveFun` (coefficients of `y⁰`), so that `CurveFun.evalBall?` evaluates it. -/
noncomputable def ratCurveFun (f : RatFun) : CurveFun 0 :=
  ⟨⟨0, fun _ => ratCFP (RatFunc.num f)⟩, ⟨0, fun _ => ratCFP (RatFunc.denom f)⟩⟩

theorem ratCurveFun_value (f : RatFun) (x : Fin 0 → ℝ) (z y : ℂ) :
    (ratCurveFun f).value x z y = f.evalC z := by
  unfold CurveFun.value
  have e1 : (ratCurveFun f).num.eval x z y = f.numC.eval z := by
    show (∑ k : Fin (0 + 1), cpolyAt (ratCFP (RatFunc.num f)) x z * y ^ (k : ℕ)) = _
    simp [cpolyAt_ratCFP, RatFun.numC]
  have e2 : (ratCurveFun f).den.eval x z y = f.denomC.eval z := by
    show (∑ k : Fin (0 + 1), cpolyAt (ratCFP (RatFunc.denom f)) x z * y ^ (k : ℕ)) = _
    simp [cpolyAt_ratCFP, RatFun.denomC]
  rw [e1, e2, RatFun.evalC_eq]

def mapBalls (g : FBall → Option FBall) : List FBall → Option (List FBall)
  | [] => some []
  | b :: bs => (g b).bind fun b' => (mapBalls g bs).map (b' :: ·)

theorem mapBalls_mem {g : FBall → Option FBall} : ∀ {L L' : List FBall}, mapBalls g L = some L' →
    ∀ {b}, b ∈ L → ∃ b', b' ∈ L' ∧ g b = some b'
  | [], L', h, b, hb => by simp at hb
  | c :: cs, L', h, b, hb => by
    simp only [mapBalls] at h
    cases hg : g c with
    | none => simp [hg] at h
    | some c' =>
      cases hm : mapBalls g cs with
      | none => simp [hg, hm] at h
      | some cs' =>
        simp only [hg, hm, Option.bind_some, Option.map_some] at h
        obtain rfl := Option.some.inj h
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨c', List.mem_cons_self .., hg⟩
        · obtain ⟨b', hb'', hgb⟩ := mapBalls_mem hm hb'
          exact ⟨b', List.mem_cons_of_mem _ hb'', hgb⟩

/-- Image balls of a list of balls under the map `φ_pk`. -/
noncomputable def imageBalls (S : ℕ) (ep : EP) (p : Fin ep.nPl) (k : Fin ep.nSp) (L : List FBall) :
    Option (List FBall) :=
  match ep.maps p k with
  | none => some L
  | some f => mapBalls (fun b => (ratCurveFun f).evalBall? S (fun j => j.elim0) b FBall.zero) L

theorem imageBalls_sound {S : ℕ} (hS : 0 < S) {ep : EP} {p : Fin ep.nPl} {k : Fin ep.nSp}
    {L L' : List FBall} (h : imageBalls S ep p k L = some L') {b : FBall} (hb : b ∈ L) (w : Site)
    (hw : b.Contains S w.1) : ∃ b' ∈ L', b'.Contains S (ep.image p k w) := by
  unfold imageBalls at h
  unfold EP.image
  cases hm : ep.maps p k with
  | none => rw [hm] at h; simp at h; subst h; exact ⟨b, hb, hw⟩
  | some f =>
    rw [hm] at h
    obtain ⟨b', hb', hg⟩ := mapBalls_mem h hb
    have := CurveFun.evalBall?_sound hS (ratCurveFun f) (xs := fun j : Fin 0 => j.elim0)
      (x := fun j : Fin 0 => (0 : ℝ)) (fun j => j.elim0) hw (FBall.zero_sound S) hg
    refine ⟨b', hb', ?_⟩
    have e := ratCurveFun_value f (fun j : Fin 0 => (0 : ℝ)) w.1 0
    simpa [e] using this.2

/-! ## Distance of separated balls -/

/-- The gap between two separated balls. -/
noncomputable def ballGap (S : ℕ) (a b : FBall) : ℝ :=
  (((max (a.re - b.re).natAbs (a.im - b.im).natAbs : ℕ) : ℝ) - a.rad - b.rad) / S

theorem ballGap_le {S : ℕ} (hS : 0 < S) {a b : FBall} {z w : ℂ} (hz : a.Contains S z)
    (hw : b.Contains S w) : ballGap S a b ≤ ‖z - w‖ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold FBall.Contains at hz hw
  have hd : ‖a.cen S - b.cen S‖ ≤ ‖z - w‖ + (a.rad : ℝ) / S + (b.rad : ℝ) / S := by
    have e : a.cen S - b.cen S = ((z - w) - (z - a.cen S)) + (w - b.cen S) := by ring
    have h1 := norm_add_le ((z - w) - (z - a.cen S)) (w - b.cen S)
    have h2 := norm_sub_le (z - w) (z - a.cen S)
    rw [e]; linarith
  have hre := Complex.abs_re_le_norm (a.cen S - b.cen S)
  have him := Complex.abs_im_le_norm (a.cen S - b.cen S)
  simp only [Complex.sub_re, Complex.sub_im, FBall.cen_re, FBall.cen_im] at hre him
  rw [← sub_div, abs_div, abs_of_pos hS'] at hre him
  have n1 : ((a.re - b.re).natAbs : ℝ) = |(a.re : ℝ) - b.re| := by
    rw [natAbs_cast]; push_cast; rfl
  have n2 : ((a.im - b.im).natAbs : ℝ) = |(a.im : ℝ) - b.im| := by
    rw [natAbs_cast]; push_cast; rfl
  have hmax : (((max (a.re - b.re).natAbs (a.im - b.im).natAbs : ℕ) : ℝ)) ≤ ‖a.cen S - b.cen S‖ * S := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · rw [n1, ← div_le_iff₀ hS']; exact hre
    · rw [n2, ← div_le_iff₀ hS']; exact him
  unfold ballGap
  rw [div_le_iff₀ hS']
  have : ‖a.cen S - b.cen S‖ * S ≤ ‖z - w‖ * S + a.rad + b.rad := by
    have := mul_le_mul_of_nonneg_right hd hS'.le
    rw [add_mul, add_mul, div_mul_cancel₀ _ hS'.ne', div_mul_cancel₀ _ hS'.ne'] at this
    linarith
  linarith

theorem ballGap_pos {S : ℕ} (hS : 0 < S) {a b : FBall} (h : fballSep a b = true) : 0 < ballGap S a b := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold fballSep at h
  have h1 := of_decide_eq_true h
  unfold ballGap
  apply div_pos _ hS'
  have : (a.rad : ℝ) + b.rad < ((max (a.re - b.re).natAbs (a.im - b.im).natAbs : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

theorem exists_lb {α : Type*} (T : Finset α) (g : α → ℝ) (h : ∀ a ∈ T, 0 < g a) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ T, d ≤ g a := by
  by_cases hT : T.Nonempty
  · obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image T g hT
    exact ⟨g a0, h a0 ha0, hmin⟩
  · exact ⟨1, one_pos, fun a ha => absurd ⟨a, ha⟩ hT⟩

/-! ## The supports as balls, and the clearance check -/

/-- The contour of species `k` as a set of sites (`x.2.1 = 0`, any bank): the point set of its arcs. -/
def EP.supportSet (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) : Set Site :=
  {s | s.2.1 = 0 ∧ s.1 ∈ ⋃ a ∈ (ep.species k).contour.getD [], a.pts pt}

/-- The contour of the species has no ray (every arc is bounded). -/
def Species.rayFree (sp : Species) : Bool := (sp.contour.getD []).all fun a => a.rays.isEmpty

/-- Balls over the vertices and segments of a contour (its bounded part, `Arc.finPts`; the rays carry the tail
clause of `EP.tailCheckAt`, DESIGN-TS4B-FEET A7). A vertex is read through the box of its enclosure
(`Arc.vertQ enc`, A6): its ball has the box's centre and the box's radius added; `none` if some vertex has an end
with no enclosure. -/
def contourPieces (S N : ℕ) (enc : ℕ → Option RatInterval) (cn : ContourClass) : Option (List FBall) :=
  if cn.all (fun a => a.verts.all fun v => (Arc.vertQ enc v).isSome) then
    some (cn.flatMap fun a =>
      (a.verts.flatMap fun v => match Arc.vertQ enc v with | some u => segPieces S 1 u.1 u.1 u.2 | none => []) ++
      (a.segs.flatMap fun sg => match Arc.vertQ enc sg.1, Arc.vertQ enc sg.2 with
        | some p, some q => segPieces S N p.1 q.1 (max p.2 q.2)
        | _, _ => []))
  else none

/-- Balls over the contour and over the real support intervals of the cosets of species `k` (the supports are
read through their hull, `Endpoint.hull enc`; `none` if an end has no enclosure). -/
def speciesPieces (S N : ℕ) (enc : ℕ → Option RatInterval) (ep : EP) (k : Fin ep.nSp) : Option (List FBall) :=
  if (ep.species k).cosets.all (fun c => c.support.all fun iv => (Endpoint.hull enc iv).isSome) then
    (contourPieces S N enc ((ep.species k).contour.getD [])).map fun L =>
      L ++ (ep.species k).cosets.flatMap fun c =>
        (c.support.filterMap (Endpoint.hull enc)).flatMap fun hh =>
          segPieces S N (hh.1, 0) (hh.2, 0) 0
  else none

theorem contourPieces_cover {S N : ℕ} (hS : 0 < S) (hN : 0 < N) {enc : ℕ → Option RatInterval}
    {cn : ContourClass} {L : List FBall}
    (h : contourPieces S N enc cn = some L) (pt : ℕ → ℝ) (hE : Endpoint.EnclSound enc pt) {z : ℂ}
    (hz : z ∈ ⋃ a ∈ cn, a.finPts pt) : ∃ b ∈ L, b.Contains S z := by
  unfold contourPieces at h
  split at h
  · rename_i hall
    obtain rfl := Option.some.inj h
    obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp hz
    have hall' := List.all_eq_true.mp hall a ha
    rcases hza with ⟨v, hv, rfl⟩ | ⟨sg, hsg, t, ht0, ht1, rfl⟩
    · obtain ⟨u, hu⟩ : ∃ u, Arc.vertQ enc v = some u := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall' v hv)
      obtain ⟨h1, h2⟩ := Arc.vertQ_sound hE hu
      obtain ⟨b, hb, hbc⟩ := segPieces_cover hS Nat.one_pos u.1 u.1 h1 h2 h1 h2 (t := 0) le_rfl zero_le_one
      refine ⟨b, List.mem_flatMap.mpr ⟨a, ha, List.mem_append.mpr
        (Or.inl (List.mem_flatMap.mpr ⟨v, hv, by rw [hu]; exact hb⟩))⟩, ?_⟩
      have e : qc pt v + ((0 : ℝ) : ℂ) * (qc pt v - qc pt v) = qc pt v := by simp
      rw [e] at hbc; exact hbc
    · have h1 : sg.1 ∈ a.verts := (List.of_mem_zip hsg).1
      have h2 : sg.2 ∈ a.verts := List.mem_of_mem_tail (List.of_mem_zip hsg).2
      obtain ⟨p, hp⟩ : ∃ p, Arc.vertQ enc sg.1 = some p :=
        Option.isSome_iff_exists.mp (List.all_eq_true.mp hall' _ h1)
      obtain ⟨q, hq⟩ : ∃ q, Arc.vertQ enc sg.2 = some q :=
        Option.isSome_iff_exists.mp (List.all_eq_true.mp hall' _ h2)
      obtain ⟨hp1, hp2⟩ := Arc.vertQ_sound hE hp
      obtain ⟨hq1, hq2⟩ := Arc.vertQ_sound hE hq
      have hpm : |(qc pt sg.1).re - (p.1.1 : ℝ)| ≤ ((max p.2 q.2 : ℚ) : ℝ) :=
        hp1.trans (by exact_mod_cast le_max_left _ _)
      have hqm : |(qc pt sg.2).re - (q.1.1 : ℝ)| ≤ ((max p.2 q.2 : ℚ) : ℝ) :=
        hq1.trans (by exact_mod_cast le_max_right _ _)
      obtain ⟨b, hb, hbc⟩ := segPieces_cover hS hN p.1 q.1 hpm hp2 hqm hq2 ht0 ht1
      exact ⟨b, List.mem_flatMap.mpr ⟨a, ha, List.mem_append.mpr
        (Or.inr (List.mem_flatMap.mpr ⟨sg, hsg, by rw [hp, hq]; exact hb⟩))⟩, hbc⟩
  · simp at h

theorem speciesPieces_cover {S N : ℕ} (hS : 0 < S) (hN : 0 < N) {enc : ℕ → Option RatInterval} {ep : EP}
    {k : Fin ep.nSp} {L : List FBall} (h : speciesPieces S N enc ep k = some L) (pt : ℕ → ℝ)
    (hE : Endpoint.EnclSound enc pt) :
    (∀ x : Site, x.2.1 = 0 → x.1 ∈ (⋃ a ∈ (ep.species k).contour.getD [], a.finPts pt) →
      ∃ b ∈ L, b.Contains S x.1) ∧
    (∀ (m : ℕ) (s : Site), s ∈ ep.sites pt m k → ∃ b ∈ L, b.Contains S s.1) := by
  unfold speciesPieces at h
  split at h
  · rename_i hsome
    cases hc : contourPieces S N enc ((ep.species k).contour.getD []) with
    | none => simp [hc] at h
    | some Lc =>
      simp only [hc, Option.map_some] at h
      obtain rfl := Option.some.inj h
      constructor
      · intro x _ hx
        obtain ⟨b, hb, hbc⟩ := contourPieces_cover hS hN hc pt hE hx
        exact ⟨b, List.mem_append.mpr (Or.inl hb), hbc⟩
      · intro m s hs
        obtain ⟨c, q, iv, hiv, rfl, h1, h2⟩ := EP.mem_sites hs
        have hsome' := List.all_eq_true.mp (List.all_eq_true.mp hsome _ (List.get_mem _ _)) iv hiv
        obtain ⟨hh, hhe⟩ : ∃ hh, Endpoint.hull enc iv = some hh :=
          Option.isSome_iff_exists.mp hsome'
        obtain ⟨hl, hr⟩ := Endpoint.hull_sound hE hhe
        have h1' : (hh.1 : ℝ) ≤ q := hl.trans h1
        have h2' : (q : ℝ) ≤ hh.2 := h2.trans hr
        obtain ⟨t, ht0, ht1, hte⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
            (hh.1 : ℝ) + t * ((hh.2 : ℝ) - hh.1) = q := by
          by_cases hlt : (hh.1 : ℝ) < hh.2
          · refine ⟨((q : ℝ) - hh.1) / ((hh.2 : ℝ) - hh.1), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), ?_⟩
            field_simp; ring
          · have : (hh.1 : ℝ) = q := le_antisymm h1' (by linarith)
            exact ⟨0, le_rfl, zero_le_one, by simp [this]⟩
        obtain ⟨b, hb, hbc⟩ := segPieces_cover hS hN (hh.1, 0) (hh.2, 0)
          (p' := ⟨(hh.1 : ℝ), 0⟩) (q' := ⟨(hh.2 : ℝ), 0⟩) (r := 0) (by simp) (by simp) (by simp) (by simp)
          ht0 ht1
        refine ⟨b, List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨_, List.get_mem _ _, List.mem_flatMap.mpr ⟨hh, List.mem_filterMap.mpr ⟨iv, hiv, hhe⟩, hb⟩⟩)), ?_⟩
        have e : (⟨(hh.1 : ℝ), 0⟩ : ℂ) + (t : ℂ) * ((⟨(hh.2 : ℝ), 0⟩ : ℂ) - ⟨(hh.1 : ℝ), 0⟩) =
            (((q : ℝ) : ℂ), c.val, 0).1 := by
          apply Complex.ext
          · simpa using hte
          · simp
        rw [← e]; exact hbc
  · simp at h

/-- The clearance check: for every plane and every opposite-sign pair of species, the image balls of the
supports under the two maps are separated. A pair with a contour ray makes the check `false`: no clearance
statement is made about an unbounded contour of an opposite-sign pair (the check abstains; no record has one;
for a one-sign pair the check is vacuous, as before). -/
noncomputable def EP.clearCheckAt (S N : ℕ) (ep : EP) (enc : ℕ → Option RatInterval) : Bool :=
  (List.finRange ep.nPl).all fun p => (List.finRange ep.nSp).all fun k => (List.finRange ep.nSp).all fun l =>
    decide (0 ≤ ep.charges p k * ep.charges p l) ||
    ((ep.species k).rayFree && (ep.species l).rayFree &&
    (match speciesPieces S N enc ep k, speciesPieces S N enc ep l with
      | some Lk, some Ll =>
        match imageBalls S ep p k Lk, imageBalls S ep p l Ll with
        | some Ik, some Il => Ik.all fun a => Il.all fun b => fballSep a b
        | _, _ => false
      | _, _ => false))

noncomputable def EP.clearCheck (ep : EP) (enc : ℕ → Option RatInterval) : Bool :=
  EP.clearCheckAt (scaleOf 128) 256 ep enc

/-- A ray-free species has only the bounded part of its contour. -/
theorem EP.supportSet_finPts {ep : EP} {k : Fin ep.nSp} (hr : (ep.species k).rayFree = true) {pt : ℕ → ℝ}
    {x : Site} (hx : x ∈ ep.supportSet pt k) :
    x.2.1 = 0 ∧ x.1 ∈ (⋃ a ∈ (ep.species k).contour.getD [], a.finPts pt) := by
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp hx.2
  have hr' : a.rays = [] := List.isEmpty_iff.mp (List.all_eq_true.mp hr a ha)
  rw [Arc.pts_eq_finPts hr'] at hza
  exact ⟨hx.1, Set.mem_iUnion₂.mpr ⟨a, ha, hza⟩⟩

theorem EP.clear_of_clearCheckAt {S N : ℕ} (hS : 0 < S) (hN : 0 < N) (ep : EP) (enc : ℕ → Option RatInterval)
    (h : ep.clearCheckAt S N enc = true) (pt : ℕ → ℝ) (hE : Endpoint.EnclSound enc pt) :
    ∃ d0 : ℝ, 0 < d0 ∧ ∀ (m : ℕ) p k l (x y : Site), ep.chargeR p k * ep.chargeR p l < 0 →
      x ∈ ep.supportSet pt k ∪ (ep.sites pt m k : Set Site) →
      y ∈ ep.supportSet pt l ∪ (ep.sites pt m l : Set Site) →
      d0 ≤ ‖ep.image p k x - ep.image p l y‖ := by
  classical
  have key : ∀ (t : Fin ep.nPl × Fin ep.nSp × Fin ep.nSp), ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) (x y : Site),
      ep.chargeR t.1 t.2.1 * ep.chargeR t.1 t.2.2 < 0 →
      x ∈ ep.supportSet pt t.2.1 ∪ (ep.sites pt m t.2.1 : Set Site) →
      y ∈ ep.supportSet pt t.2.2 ∪ (ep.sites pt m t.2.2 : Set Site) →
      d ≤ ‖ep.image t.1 t.2.1 x - ep.image t.1 t.2.2 y‖ := by
    rintro ⟨p, k, l⟩
    by_cases hc : 0 ≤ ep.charges p k * ep.charges p l
    · refine ⟨1, one_pos, fun m x y hneg _ _ => ?_⟩
      exfalso
      have : (0 : ℝ) ≤ ep.chargeR p k * ep.chargeR p l := by
        unfold EP.chargeR; exact_mod_cast hc
      linarith
    · simp only [EP.clearCheckAt, List.all_eq_true, List.mem_finRange, true_implies] at h
      have h1 := h p k l
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with h1 | ⟨⟨hrk, hrl⟩, h1⟩
      · exact absurd h1 hc
      · obtain ⟨Lk, hLk⟩ : ∃ Lk, speciesPieces S N enc ep k = some Lk := by
          cases hq : speciesPieces S N enc ep k with
          | none => simp [hq] at h1
          | some Lk => exact ⟨Lk, rfl⟩
        obtain ⟨Ll, hLl⟩ : ∃ Ll, speciesPieces S N enc ep l = some Ll := by
          cases hq : speciesPieces S N enc ep l with
          | none => simp [hq, hLk] at h1
          | some Ll => exact ⟨Ll, rfl⟩
        rw [hLk, hLl] at h1
        obtain ⟨Ik, hIk⟩ : ∃ Ik, imageBalls S ep p k Lk = some Ik := by
          cases hq : imageBalls S ep p k Lk with
          | none => simp [hq] at h1
          | some Ik => exact ⟨Ik, rfl⟩
        obtain ⟨Il, hIl⟩ : ∃ Il, imageBalls S ep p l Ll = some Il := by
          cases hq : imageBalls S ep p l Ll with
          | none => simp [hq, hIk] at h1
          | some Il => exact ⟨Il, rfl⟩
        simp only [hIk, hIl, List.all_eq_true] at h1
        obtain ⟨d, hd0, hd⟩ := exists_lb (Ik.toFinset ×ˢ Il.toFinset) (fun ab => ballGap S ab.1 ab.2)
          (fun ab hab => by
            obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
            exact ballGap_pos hS (h1 _ (List.mem_toFinset.mp ha) _ (List.mem_toFinset.mp hb)))
        refine ⟨d, hd0, fun m x y _ hx hy => ?_⟩
        obtain ⟨hcx1, hcx2⟩ := speciesPieces_cover hS hN hLk pt hE
        obtain ⟨hcy1, hcy2⟩ := speciesPieces_cover hS hN hLl pt hE
        obtain ⟨bx, hbx, hbxc⟩ : ∃ b ∈ Lk, b.Contains S x.1 := by
          rcases hx with hx | hx
          · have := EP.supportSet_finPts hrk hx
            exact hcx1 x this.1 this.2
          · exact hcx2 m x (Finset.mem_coe.mp hx)
        obtain ⟨bz, hbz, hbzc⟩ : ∃ b ∈ Ll, b.Contains S y.1 := by
          rcases hy with hy | hy
          · have := EP.supportSet_finPts hrl hy
            exact hcy1 y this.1 this.2
          · exact hcy2 m y (Finset.mem_coe.mp hy)
        obtain ⟨ax, hax, haxc⟩ := imageBalls_sound hS hIk hbx x hbxc
        obtain ⟨ay, hay, hayc⟩ := imageBalls_sound hS hIl hbz y hbzc
        calc d ≤ ballGap S ax ay := hd (ax, ay) (Finset.mem_product.mpr
              ⟨List.mem_toFinset.mpr hax, List.mem_toFinset.mpr hay⟩)
          _ ≤ ‖ep.image p k x - ep.image p l y‖ := ballGap_le hS haxc hayc
  choose d hdpos hd using key
  obtain ⟨d0, hd0, hmin⟩ := exists_lb (Finset.univ : Finset (Fin ep.nPl × Fin ep.nSp × Fin ep.nSp))
    (fun t => d t) (fun t _ => hdpos t)
  exact ⟨d0, hd0, fun m p k l x y hneg hx hy =>
    (hmin (p, k, l) (Finset.mem_univ _)).trans (hd (p, k, l) m x y hneg hx hy)⟩

theorem EP.clear_of_clearCheck (ep : EP) (enc : ℕ → Option RatInterval) (h : ep.clearCheck enc = true)
    (pt : ℕ → ℝ) (hE : Endpoint.EnclSound enc pt) :
    ∃ d0 : ℝ, 0 < d0 ∧ ∀ (m : ℕ) p k l (x y : Site), ep.chargeR p k * ep.chargeR p l < 0 →
      x ∈ ep.supportSet pt k ∪ (ep.sites pt m k : Set Site) →
      y ∈ ep.supportSet pt l ∪ (ep.sites pt m l : Set Site) →
      d0 ≤ ‖ep.image p k x - ep.image p l y‖ :=
  EP.clear_of_clearCheckAt (scaleOf_pos 128) (by norm_num) ep enc h pt hE

end CatalanCore.Uniform.Decay.Machine
