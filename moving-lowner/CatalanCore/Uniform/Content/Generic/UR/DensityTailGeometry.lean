module

public import CatalanCore.Uniform.Content.Generic.UR.DensityLen

@[expose] public section

/-! Translation covariance of the class label weights in reciprocal coordinates. -/

set_option autoImplicit false

open Finset Classical

namespace CatalanCore.Uniform.Content.Generic.UR

/-- Translation by (P) in reciprocal coordinates changes a potentially active form
by subtracting (P) times its intercept from its slope. -/
def reciprocalFormShift (P : ℚ) (f : Form) : Form := ⟨f.u, f.v - P * f.u⟩

private lemma reciprocalFormShift_eval (P : ℚ) (f : Form) {u : ℝ} (hu : 0 < u)
    (huP : 0 < u + (P : ℝ)) :
    (u + (P : ℝ)) * (reciprocalFormShift P f).evalR (1 / (u + (P : ℝ))) =
      u * f.evalR (1 / u) := by
  unfold reciprocalFormShift Form.evalR
  push_cast
  field_simp
  <;> ring

private lemma floorPos_period (G : NodeFamily) (P : ℚ) (z : QVec G)
    (hz : ∀ T : G.thresholdSet, (T.1 : ℚ) * P = z T)
    {u : ℝ} (hu : 0 < u) (huP : 0 < u + (P : ℝ)) (T : G.thresholdSet) :
    qvecR G (1 / (u + (P : ℝ))) T = qvecR G (1 / u) T + z T := by
  have hcast : (T.1 : ℝ) * (P : ℝ) = (z T : ℝ) := by exact_mod_cast hz T
  unfold qvecR
  simp only [one_div, div_inv_eq_mul, mul_add, hcast, Int.floor_add_intCast]

/-- The floor vector shifts by the integer threshold increments at every phase,
including phases at which a floor changes. -/
theorem qvec_reciprocal_period (G : NodeFamily) (P : ℚ) (z : QVec G)
    (hz : ∀ T : G.thresholdSet, (T.1 : ℚ) * P = z T) (u : ℚ) :
    qvec G (1 / (u + P)) = fun T => qvec G (1 / u) T + z T := by
  funext T
  simp only [qvec, qT, one_div, div_inv_eq_mul, mul_add, hz T, Int.floor_add_intCast]

/-- A generic label in reciprocal coordinates is specified by its normalized phase. -/
theorem gen_reciprocal_iff (refl : Bool) {u θ : ℚ} (hu : 0 < u) :
    Gen refl (1 / u) (θ / u) ↔
      (refl = false → 0 ≤ θ ∧ θ < 1) ∧ (refl = true → 0 < θ ∧ 2 * θ < 1) := by
  unfold Gen
  simp only [← mul_div_assoc, div_lt_div_iff_of_pos_right hu,
    le_div_iff₀ hu, zero_mul, div_pos_iff_of_pos_right hu]

/-- The normalized type of each generic label is periodic under an integral
threshold shift, with the same strict and non-strict comparisons at boundaries. -/
theorem tyOf_reciprocal_period (G : NodeFamily) (P : ℚ) (z : QVec G)
    (hz : ∀ T : G.thresholdSet, (T.1 : ℚ) * P = z T)
    {u θ : ℚ} (hu : 0 < u) (huP : 0 < u + P) :
    tyOf G (1 / (u + P)) (θ / (u + P)) = tyOf G (1 / u) (θ / u) := by
  have hq (T : G.thresholdSet) : qT T.1 (1 / (u + P)) = qT T.1 (1 / u) + z T :=
    congrFun (qvec_reciprocal_period G P z hz u) T
  have hphi (T : G.thresholdSet) :
      (u + P) * phi T.1 (1 / (u + P)) = u * phi T.1 (1 / u) := by
    unfold phi
    rw [hq, Int.cast_add]
    have e (a b : ℚ) (ha : a ≠ 0) : a * (T.1 - b * (1 / a)) = a * T.1 - b := by
      field_simp
    rw [e _ _ huP.ne', e _ _ hu.ne']
    linarith [hz T]
  have hpsi (T : G.thresholdSet) :
      (u + P) * psi T.1 (1 / (u + P)) = u * psi T.1 (1 / u) := by
    simp only [psi, mul_sub, mul_one_div_cancel huP.ne', mul_one_div_cancel hu.ne', hphi]
  unfold tyOf
  refine Prod.ext (funext fun T => Prod.ext ?_ ?_) ?_
  · rw [decide_eq_decide, div_le_iff₀ huP, div_le_iff₀ hu, mul_comm _ (u + P), hphi T, mul_comm u]
  · rw [decide_eq_decide, div_lt_iff₀ huP, div_lt_iff₀ hu, mul_comm _ (u + P), hpsi T, mul_comm u]
  · simp only [decide_eq_decide, mul_one_div, div_lt_div_iff_of_pos_right huP,
      div_lt_div_iff_of_pos_right hu]

/-- A positive continuum weight supplies an actual rational generic label of that key. -/
theorem exists_gen_tyOf_of_lenR_pos (G : NodeFamily) {x : ℚ} (s : TyBits G)
    (hs : (0 : ℝ) < IntervalSpec.lenR (spec G (qvec G x) s) (x : ℝ)) :
    ∃ β : ℚ, Gen G.reflection x β ∧ tyOf G x β = s := by
  let σ := spec G (qvec G x) s
  have hs' : 0 < σ.len x := by
    change 0 < σ.lenR (x : ℝ) at hs
    rw [IntervalSpec.lenR_cast σ x] at hs
    exact Rat.cast_pos.mp hs
  have hlr : σ.lo x < σ.hi x := by
    unfold IntervalSpec.len at hs'
    exact sub_pos.mp ((lt_max_iff.mp hs').resolve_left (lt_irrefl _))
  obtain ⟨β, hl, hr⟩ := exists_between hlr
  have hlow (f : Form) (hf : f ∈ lowF G (qvec G x) s) : f.eval x < β :=
    (Finset.le_sup' (fun t : Form => t.eval x) (show f ∈ σ.Ls from hf)).trans_lt hl
  have hup (f : Form) (hf : f ∈ upF G (qvec G x) s) : β < f.eval x :=
    hr.trans_le (Finset.inf'_le (fun t : Form => t.eval x) (show f ∈ σ.Us from hf))
  have h₀ : 0 < β := by
    simpa only [Form.eval, zero_mul, add_zero] using
      hlow _ (lowF_zero (G := G) (q := qvec G x) (s := s))
  have h₁ : β < (rangeF G).eval x := hup (rangeF G) upF_range
  rw [rangeF_eval] at h₁
  have hty := tyOf_of_forms (G := G) (x := x) (β := β) (s := s) hlow hup
  refine ⟨β, ⟨fun h => ⟨h₀.le, ?_⟩, fun h => ⟨h₀, ?_⟩⟩, hty⟩
  · have h' : G.reflection ≠ true := by rw [h]; decide
    rwa [if_neg h'] at h₁
  · rw [if_pos h] at h₁
    linarith

private lemma reciprocalFormShift_phi (G : NodeFamily) (P : ℚ) (q z : QVec G)
    (hz : ∀ T : G.thresholdSet, (T.1 : ℚ) * P = z T) (T : G.thresholdSet) :
    reciprocalFormShift P (phiF T.1 (q T)) = phiF T.1 (q T + z T) := by
  unfold reciprocalFormShift phiF
  congr 1
  push_cast
  rw [mul_comm P, hz T]
  ring

private lemma reciprocalFormShift_psi (G : NodeFamily) (P : ℚ) (q z : QVec G)
    (hz : ∀ T : G.thresholdSet, (T.1 : ℚ) * P = z T) (T : G.thresholdSet) :
    reciprocalFormShift P (psiF T.1 (q T)) = psiF T.1 (q T + z T) := by
  unfold reciprocalFormShift psiF
  congr 1
  push_cast
  rw [mul_comm P, neg_mul, hz T]
  ring

private lemma reciprocalFormShift_lo (G : NodeFamily) (P : ℚ) (q z : QVec G)
    (hz : ∀ T : G.thresholdSet, (T.1 : ℚ) * P = z T) (s : TyBits G) :
    (lowF G q s).image (reciprocalFormShift P) = lowF G (fun T => q T + z T) s := by
  classical
  have eφ : reciprocalFormShift P ∘ (fun T : G.thresholdSet => phiF T.1 (q T)) =
      (fun T => phiF T.1 (q T + z T)) := funext (reciprocalFormShift_phi G P q z hz)
  have eψ : reciprocalFormShift P ∘ (fun T : G.thresholdSet => psiF T.1 (q T)) =
      (fun T => psiF T.1 (q T + z T)) := funext (reciprocalFormShift_psi G P q z hz)
  unfold lowF
  simp only [Finset.image_insert, Finset.image_union, Finset.image_image, eφ, eψ]
  split <;> simp [reciprocalFormShift]

private lemma reciprocalFormShift_hi (G : NodeFamily) (P : ℚ) (q z : QVec G)
    (hz : ∀ T : G.thresholdSet, (T.1 : ℚ) * P = z T) (s : TyBits G) :
    (upF G q s).image (reciprocalFormShift P) = upF G (fun T => q T + z T) s := by
  classical
  have eφ : reciprocalFormShift P ∘ (fun T : G.thresholdSet => phiF T.1 (q T)) =
      (fun T => phiF T.1 (q T + z T)) := funext (reciprocalFormShift_phi G P q z hz)
  have eψ : reciprocalFormShift P ∘ (fun T : G.thresholdSet => psiF T.1 (q T)) =
      (fun T => psiF T.1 (q T + z T)) := funext (reciprocalFormShift_psi G P q z hz)
  have hr : reciprocalFormShift P (rangeF G) = rangeF G := by
    unfold rangeF
    split <;> simp [reciprocalFormShift]
  unfold upF
  simp only [Finset.image_insert, Finset.image_union, Finset.image_image, hr, eφ, eψ]
  split <;> simp [reciprocalFormShift]

private lemma sup'_mul_left {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    a * S.sup' hS f = S.sup' hS (fun i => a * f i) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hS f
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j hj => ?_)
  · rw [he]
    exact Finset.le_sup' (fun i => a * f i) hi
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hj) ha

private lemma inf'_mul_left {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    a * S.inf' hS f = S.inf' hS (fun i => a * f i) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hS f
  refine le_antisymm (Finset.le_inf' _ _ fun j hj => ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Finset.inf'_le f hj) ha
  · rw [he]
    exact Finset.inf'_le (fun i => a * f i) hi

/-- The weight of a label type, divided by the modulus, is periodic in (1/x)
under any period integral on all thresholds. -/
theorem keyWeight_reciprocal_period (G : NodeFamily) (P : ℚ) (z : QVec G)
    (hz : ∀ T : G.thresholdSet, (T.1 : ℚ) * P = z T) {u : ℝ} (hu : 0 < u)
    (huP : 0 < u + (P : ℝ)) (s : TyBits G) :
    (u + (P : ℝ)) * (spec G (qvecR G (1 / (u + (P : ℝ)))) s).lenR (1 / (u + (P : ℝ))) =
      u * (spec G (qvecR G (1 / u)) s).lenR (1 / u) := by
  classical
  let q := qvecR G (1 / u)
  let q' := qvecR G (1 / (u + (P : ℝ)))
  have hq : q' = fun T => q T + z T := funext (floorPos_period G P z hz hu huP)
  have hlo : (u + (P : ℝ)) * (spec G q' s).loR (1 / (u + (P : ℝ))) =
      u * (spec G q s).loR (1 / u) := by
    simp only [IntervalSpec.loR, spec]
    rw [sup'_mul_left _ _ _ huP.le, sup'_mul_left _ _ _ hu.le]
    have hs : lowF G q' s = (lowF G q s).image (reciprocalFormShift P) := by
      rw [hq, reciprocalFormShift_lo G P q z hz]
    simp only [hs, Finset.sup'_image, Function.comp_apply, reciprocalFormShift_eval P _ hu huP]
  have hhi : (u + (P : ℝ)) * (spec G q' s).hiR (1 / (u + (P : ℝ))) =
      u * (spec G q s).hiR (1 / u) := by
    simp only [IntervalSpec.hiR, spec]
    rw [inf'_mul_left _ _ _ huP.le, inf'_mul_left _ _ _ hu.le]
    have hs : upF G q' s = (upF G q s).image (reciprocalFormShift P) := by
      rw [hq, reciprocalFormShift_hi G P q z hz]
    simp only [hs, Finset.inf'_image, Function.comp_apply, reciprocalFormShift_eval P _ hu huP]
  unfold IntervalSpec.lenR
  rw [mul_max_of_nonneg _ _ huP.le, mul_max_of_nonneg _ _ hu.le, mul_zero, mul_zero, mul_sub,
    mul_sub, hlo, hhi]

private lemma reciprocalFormShift_neg (P : ℚ) (f : Form) :
    reciprocalFormShift (-P) (reciprocalFormShift P f) = f := by
  cases f
  simp only [reciprocalFormShift, neg_mul, sub_neg_eq_add, sub_add_cancel]

private lemma reciprocalFormShift_formFam (G : NodeFamily) (P : ℚ)
    (hP : ∀ T ∈ G.thresholdSet, ∃ z : ℤ, T * P = z) {f : Form} (hf : f ∈ G.formFam) :
    reciprocalFormShift P f ∈ G.formFam := by
  rcases hf with rfl | rfl | rfl | rfl | ⟨T, hT, q, rfl | rfl⟩
  · exact Or.inl (by simp [reciprocalFormShift])
  · exact Or.inr (Or.inl (by simp [reciprocalFormShift]))
  · exact Or.inr (Or.inr (Or.inl (by simp [reciprocalFormShift])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [reciprocalFormShift]))))
  · obtain ⟨z, hz⟩ := hP T hT
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, q + z, Or.inl ?_⟩)))
    simp only [reciprocalFormShift, Form.mk.injEq, true_and, Int.cast_add]
    rw [mul_comm P, hz]
    ring
  · obtain ⟨z, hz⟩ := hP T hT
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, q + z, Or.inr ?_⟩)))
    simp only [reciprocalFormShift, Form.mk.injEq, true_and, Int.cast_add, mul_neg]
    rw [mul_comm P, hz]
    ring

private lemma reciprocal_breaks_shift (G : NodeFamily) (P : ℚ)
    (hP : ∀ T ∈ G.thresholdSet, ∃ z : ℤ, T * P = z)
    {u : ℚ} (hu : 0 < u) (huP : 0 < u + P) (h : 1 / u ∈ G.breaks) :
    1 / (u + P) ∈ G.breaks := by
  obtain ⟨_, f, hf, g, hg, hne, he⟩ := h
  refine ⟨one_div_pos.mpr huP, reciprocalFormShift P f, reciprocalFormShift_formFam G P hP hf,
    reciprocalFormShift P g, reciprocalFormShift_formFam G P hP hg, ?_, ?_⟩
  · intro hs
    apply hne
    simpa only [reciprocalFormShift_neg] using congrArg (reciprocalFormShift (-P)) hs
  · have key (f : Form) : (u + P) * (reciprocalFormShift P f).eval (1 / (u + P)) =
        u * f.eval (1 / u) := by
      unfold reciprocalFormShift Form.eval
      field_simp
      <;> ring
    apply mul_left_cancel₀ huP.ne'
    rw [key f, key g, he]

/-- The complete structural break set is periodic in the reciprocal coordinate
for every shift integral on all thresholds. -/
theorem reciprocal_breaks_period (G : NodeFamily) (P : ℚ)
    (hP : ∀ T ∈ G.thresholdSet, ∃ z : ℤ, T * P = z)
    {u : ℚ} (hu : 0 < u) (huP : 0 < u + P) :
    1 / (u + P) ∈ G.breaks ↔ 1 / u ∈ G.breaks := by
  refine ⟨?_, reciprocal_breaks_shift G P hP hu huP⟩
  intro h
  have hP' (T : ℚ) (hT : T ∈ G.thresholdSet) : ∃ z : ℤ, T * (-P) = z := by
    obtain ⟨z, hz⟩ := hP T hT
    exact ⟨-z, by rw [mul_neg, hz, Int.cast_neg]⟩
  have he : u + P + -P = u := by ring
  have hu' : 0 < u + P + -P := by rwa [he]
  simpa only [he] using reciprocal_breaks_shift G (-P) hP' huP hu' h

end CatalanCore.Uniform.Content.Generic.UR
