module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Defs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Interval
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.NamedPoints

open Set Filter Topology Polynomial Band
open Row2.Value
open scoped BigOperators

/-- Ascending coefficient lists; exact identities to this expression are
finite polynomial coefficient checks. -/
noncomputable def coefficientPolynomial : List ℝ → Polynomial ℝ
  | [] => 0
  | c::cs => C c+X*coefficientPolynomial cs

def negativeRayCheck : List Ball → Bool
  | [] => false
  | b::bs => decide (b.c+b.r < 0 ∧ ∀ q ∈ bs, q.c+q.r ≤ 0)

theorem ball_upper {b : Ball} {x : ℝ} (hx : b.Holds x) : x ≤ (b.c+b.r : ℚ) := by
  have hh := (abs_le.mp hx).2
  push_cast
  linarith

theorem ball_lower {b : Ball} {x : ℝ} (hx : b.Holds x) : ((b.c-b.r : ℚ) : ℝ) ≤ x := by
  have hh := (abs_le.mp hx).1
  push_cast
  linarith

theorem coefficients_nonpos_of_boxes {bs : List Ball} {cs : List ℝ}
    (hb : List.Forall₂ (fun b c => b.Holds c) bs cs)
    (hc : ∀ b ∈ bs, b.c+b.r ≤ 0) : ∀ c ∈ cs, c ≤ 0 := by
  induction hb with
  | nil => simp
  | @cons b c bs cs hbc hbcs ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (ball_upper hbc).trans (by exact_mod_cast hc b (by simp))
    · exact ih (fun b hb => hc b (by simp [hb])) q hq

theorem coefficientPolynomial_nonpos {cs : List ℝ}
    (hc : ∀ c ∈ cs, c ≤ 0) {x : ℝ} (hx : 0 ≤ x) :
    (coefficientPolynomial cs).eval x ≤ 0 := by
  induction cs with
  | nil => simp [coefficientPolynomial]
  | cons c cs ih =>
    simp only [coefficientPolynomial,eval_add,eval_C,eval_mul,eval_X]
    exact add_nonpos (hc c (by simp)) (mul_nonpos_of_nonneg_of_nonpos hx
      (ih (fun q hq => hc q (by simp [hq]))))

/-- One finite rational test proves negativity on an entire unbounded ray.
Apply it to the Taylor coefficients at 1 to remove every N root in (1,e). -/
theorem negativeRayCheck_sound {bs : List Ball} {cs : List ℝ}
    (hb : List.Forall₂ (fun b c => b.Holds c) bs cs)
    (hc : negativeRayCheck bs = true) {x : ℝ} (hx : 0 ≤ x) :
    (coefficientPolynomial cs).eval x < 0 := by
  cases hb with
  | nil => simp [negativeRayCheck] at hc
  | @cons b c bs cs hbc hbcs =>
    have hcheck : b.c+b.r < 0 ∧ ∀ q ∈ bs, q.c+q.r ≤ 0 := by simpa [negativeRayCheck] using hc
    have hc0 : c < 0 := (ball_upper hbc).trans_lt (by exact_mod_cast hcheck.1)
    have htail := coefficients_nonpos_of_boxes hbcs hcheck.2
    have hh := coefficientPolynomial_nonpos htail hx
    simp only [coefficientPolynomial,eval_add,eval_C,eval_mul,eval_X]
    exact add_neg_of_neg_of_nonpos hc0 (mul_nonpos_of_nonneg_of_nonpos hx hh)

theorem negative_shifted_ray {p : Polynomial ℝ} {a : ℝ} {bs : List Ball} {cs : List ℝ}
    (hp : p.comp (X+C a) = coefficientPolynomial cs)
    (hb : List.Forall₂ (fun b c => b.Holds c) bs cs) (hc : negativeRayCheck bs = true) :
    ∀ x : ℝ, a ≤ x → p.eval x < 0 := by
  intro x hx
  have hh := negativeRayCheck_sound hb hc (sub_nonneg.mpr hx)
  rw [← hp,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel] at hh
  exact hh

theorem no_real_roots_right_of_negative {p : Polynomial ℝ} {a : ℝ}
    (hp : ∀ x : ℝ, a ≤ x → p.eval x < 0) :
    ∀ x ∈ p.roots, x < a := by
  have hp0 : p ≠ 0 := by intro hh; have hn := hp a le_rfl; simpa [hh] using hn
  intro x hx
  by_contra hn
  have hh := hp x (le_of_not_gt hn)
  rw [(mem_roots hp0).mp hx] at hh
  exact lt_irrefl _ hh


#print axioms negative_shifted_ray
#print axioms no_real_roots_right_of_negative

/-- The only N-root contribution in realTracePoints is empty after the Taylor
test. The coefficient identity is enough; no root isolation is needed. -/
theorem N_negative_E_roots_empty (d : CoverAux.Data) (he : 1 ≤ d.e)
    (hN : ∀ x : ℝ, 1 ≤ x → d.N.eval x < 0) :
    d.N.roots.toFinset.filter (fun x => d.E.eval x < 0) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxN,hxE⟩ := Finset.mem_filter.mp hx
  have hroot : x ∈ d.N.roots := Multiset.mem_toFinset.mp hxN
  have hxlt : x < 1 := no_real_roots_right_of_negative hN x hroot
  have hnonneg : 0 ≤ d.E.eval x := by
    simp only [CoverAux.Data.E,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (by linarith)
  exact (not_lt_of_ge hnonneg) hxE

#print axioms N_negative_E_roots_empty

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.NamedPoints
