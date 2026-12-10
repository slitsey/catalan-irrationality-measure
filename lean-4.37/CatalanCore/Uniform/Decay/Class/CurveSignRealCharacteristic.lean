module

public import CatalanCore.Uniform.Decay.Class.CurveSignReal
public import CatalanCore.Uniform.Decay.Class.CurveSignRealCandidate
public import CatalanCore.Uniform.Decay.Class.CurveSignRealPhase
public import CatalanCore.Uniform.Decay.Class.CurveSignRealRootCheck

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Polynomial Set
open scoped BigOperators

private theorem eval_nonzero_of_empty_roots {p : Polynomial ℝ} {s : Set ℝ}
    (hp : p ≠ 0) (exhausted : realRootsIn p s = ∅) :
    ∀ x ∈ s, p.eval x ≠ 0 := by
  intro x hx hz
  have hmem := (mem_realRootsIn hp).2 ⟨hx, hz⟩
  rw [exhausted] at hmem
  exact Finset.notMem_empty x hmem


/-- Apply a checked algebraic eliminant on the actual marked real branch. -/
theorem realTrace_of_candidate_identity {n m : ℕ} {S : CandidateSystem n m}
    {cert : CandidateIdentityCert S} (checked : candidateCheck S cert = true)
    (θ : Fin n → ℝ) {u g : ℝ → ℝ} {a b left right : EReal} (hab : a < b)
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt u (g x) x)
    (hg : ContinuousOn g (realOpenInterval a b))
    (hleft : realTraceLimit u a b a left) (hright : realTraceLimit u a b b right)
    (nonzero : cert.eliminantAt θ ≠ 0)
    (branch : ∀ x ∈ realOpenInterval a b, g x = 0 → ∃ y, S.Holds θ x y)
    (reject : ∀ x ∈ realRootsIn (cert.eliminantAt θ) (realOpenInterval a b), g x ≠ 0) :
    RealTraceReading u a b left right := by
  obtain ⟨c, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hab
  exact realTrace_of_isolated_candidates hab hd hg hleft hright nonzero
    (fun x hx hz ↦ let ⟨_, hy⟩ := branch x hx hz; candidateCheck_sound checked hy)
    reject (c := c) hc

/-- Removing the roots of the real characteristic discriminant gives the
constant-level bands and the monotone cells between them. -/
theorem realTrace_of_real_cosh_characteristic {F : ℝ → ℂ} {u : ℝ → ℝ} {N P : Polynomial ℝ}
    {a b left right : EReal} (hab : a < b)
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt u (F x).re x)
    (hg : ContinuousOn (fun x ↦ (F x).re) (realOpenInterval a b))
    (hleft : realTraceLimit u a b a left) (hright : realTraceLimit u a b b right)
    (hP : P ≠ 0) (poles : realRootsIn P (realOpenInterval a b) = ∅)
    (characteristic : ∀ x ∈ realOpenInterval a b,
      Complex.cosh (F x) * ((P.eval x : ℝ) : ℂ) = ((N.eval x : ℝ) : ℂ))
    (exhausted : realRootsIn (N ^ 2 - P ^ 2) (realOpenInterval a b) = ∅) :
    RealTraceReading u a b left right := by
  let Δ := N ^ 2 - P ^ 2
  obtain ⟨c, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hab
  have hc' : c ∈ realOpenInterval a b := hc
  have htest : ∀ x ∈ realOpenInterval a b, (F x).re = 0 ↔ Δ.eval x ≤ 0 := by
    intro x hx
    simpa [Δ] using phase_re_eq_zero_iff_real_discriminant
      (eval_nonzero_of_empty_roots hP poles x hx) (characteristic x hx)
  by_cases hΔ : Δ = 0
  · exact realTrace_from_identity hd (fun x hx ↦ (htest x hx).mpr (by simp [hΔ])) hc'
  have hzeroFree : ∀ x ∈ realOpenInterval a b, Δ.eval x ≠ 0 :=
    eval_nonzero_of_empty_roots hΔ exhausted
  have hcont : ContinuousOn (fun x ↦ Δ.eval x) (realOpenInterval a b) := Δ.continuousOn
  rcases lt_or_gt_of_ne (hzeroFree c hc') with hneg | hpos
  · have hband := realTrace_negative_of_nonzero hcont hzeroFree hc' hneg
    exact realTrace_from_identity hd
      (fun x hx ↦ (htest x hx).mpr (hband x hx).le) hc'
  · have hgap := realTrace_positive_of_nonzero hcont hzeroFree hc' hpos
    exact realTrace_of_isolated_candidates hab hd hg hleft hright (p := Δ) hΔ
      (fun x hx hz ↦ False.elim (not_le_of_gt (hgap x hx) ((htest x hx).mp hz)))
      (by rw [exhausted]; simp) hc'

/-- On an imaginary-denominator bank, the numerator supplies the candidate
equation without comparing phases at interior points of the bank. -/
theorem realTrace_of_imaginary_cosh_characteristic {F : ℝ → ℂ} {u : ℝ → ℝ} {N P : Polynomial ℝ}
    {a b left right : EReal} (hab : a < b)
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt u (F x).re x)
    (hg : ContinuousOn (fun x ↦ (F x).re) (realOpenInterval a b))
    (hleft : realTraceLimit u a b a left) (hright : realTraceLimit u a b b right)
    (hP : P ≠ 0) (poles : realRootsIn P (realOpenInterval a b) = ∅)
    (characteristic : ∀ x ∈ realOpenInterval a b,
      Complex.cosh (F x) * (((P.eval x : ℝ) : ℂ) * Complex.I) = ((N.eval x : ℝ) : ℂ))
    (reject : ∀ x ∈ realRootsIn N (realOpenInterval a b), (F x).re ≠ 0) :
    RealTraceReading u a b left right := by
  obtain ⟨c, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hab
  have htest : ∀ x ∈ realOpenInterval a b, (F x).re = 0 ↔ N.eval x = 0 :=
    fun x hx ↦ phase_re_eq_zero_iff_imaginary_denominator
      (eval_nonzero_of_empty_roots hP poles x hx) (characteristic x hx)
  by_cases hN : N = 0
  · exact realTrace_from_identity hd (fun x hx ↦ (htest x hx).mpr (by simp [hN])) (c := c) hc
  exact realTrace_of_isolated_candidates hab hd hg hleft hright hN
    (fun x hx ↦ (htest x hx).mp) reject (c := c) hc


/-- Combinatorial degree bound for the exact candidate polynomial. -/
def candidateAbscissaDegree {n : ℕ} : CandidatePolynomial (CandidateKept n) → ℕ
  | [] => 0
  | term :: rest => max (term.powers none) (candidateAbscissaDegree rest)

/-- Specialization of the exact parameters cannot increase the abscissa degree. -/
theorem CandidateIdentityCert.natDegree_eliminantAt_le {n m : ℕ} {S : CandidateSystem n m}
    (cert : CandidateIdentityCert S) (θ : Fin n → ℝ) :
    (cert.eliminantAt θ).natDegree ≤ candidateAbscissaDegree cert.eliminant := by
  let vals : CandidateKept n → Polynomial ℝ :=
    fun i ↦ i.elim Polynomial.X (fun j ↦ Polynomial.C (θ j))
  let coeff := Polynomial.C.comp (Rat.castHom ℝ)
  have hterm (term : CandidateMonomial (CandidateKept n)) :
      (CandidatePolynomial.evalMonomial coeff vals term).natDegree ≤ term.powers none := by
    have hprod : (∏ i, (Polynomial.C (θ i)) ^ term.powers (some i)) =
        Polynomial.C (∏ i, (θ i) ^ term.powers (some i)) := by
      simp only [map_prod, map_pow]
    rw [CandidatePolynomial.evalMonomial, Fintype.prod_option]
    change (Polynomial.C (term.coeff : ℝ) *
      (Polynomial.X ^ term.powers none * ∏ i, (Polynomial.C (θ i)) ^ term.powers (some i))).natDegree ≤ _
    rw [hprod, mul_comm (Polynomial.X ^ term.powers none), ← mul_assoc, ← map_mul]
    exact Polynomial.natDegree_C_mul_X_pow_le _ _
  have hlist (p : CandidatePolynomial (CandidateKept n)) :
      (CandidatePolynomial.eval coeff vals p).natDegree ≤ candidateAbscissaDegree p := by
    induction p with
    | nil => simp [CandidatePolynomial.eval, candidateAbscissaDegree]
    | cons t p ih =>
        change (CandidatePolynomial.evalMonomial coeff vals t +
          CandidatePolynomial.eval coeff vals p).natDegree ≤
            max (t.powers none) (candidateAbscissaDegree p)
        exact Polynomial.natDegree_add_le_of_degree_le
          ((hterm t).trans (le_max_left _ _)) (ih.trans (le_max_right _ _))
  exact hlist cert.eliminant



/-- Join algebraic elimination, an exact root enumeration and the finite
candidate-point checks to read the whole complementary bank. -/
theorem realTrace_of_checked_candidate_points {n m k : ℕ} {S : CandidateSystem n m}
    {cert : CandidateIdentityCert S} (checked : candidateCheck S cert = true)
    (θ : Fin n → ℝ) {u g : ℝ → ℝ} {a b left right : EReal} (hab : a < b)
    (hd : ∀ x ∈ realOpenInterval a b, HasDerivAt u (g x) x)
    (hg : ContinuousOn g (realOpenInterval a b))
    (hleft : realTraceLimit u a b a left) (hright : realTraceLimit u a b b right)
    (nonzero : cert.eliminantAt θ ≠ 0)
    (branch : ∀ x ∈ realOpenInterval a b, g x = 0 → ∃ y, S.Holds θ x y)
    (root : Fin k → ℝ)
    (enumeration : ∀ x : ℝ, (cert.eliminantAt θ).eval x = 0 → ∃ i, x = root i)
    {enclosures : Fin k → Option RatInterval}
    (pointCheck : candidatePointCheck enclosures = true)
    (binding : ∀ i, match enclosures i with
      | none => root i ∉ realOpenInterval a b
      | some I => I.Contains (g (root i))) :
    RealTraceReading u a b left right := by
  apply realTrace_of_candidate_identity checked θ hab hd hg hleft hright nonzero branch
  intro x hx
  have hx' := (mem_realRootsIn nonzero).mp hx
  obtain ⟨i, rfl⟩ := enumeration x hx'.2
  exact candidatePointCheck_sound pointCheck root g (realOpenInterval a b) binding i hx'.1


end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_of_candidate_identity
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_of_real_cosh_characteristic
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_of_imaginary_cosh_characteristic
#print axioms CatalanCore.Uniform.Decay.CurveSign.CandidateIdentityCert.natDegree_eliminantAt_le
#print axioms CatalanCore.Uniform.Decay.CurveSign.realTrace_of_checked_candidate_points
