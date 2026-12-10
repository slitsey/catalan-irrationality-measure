module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Pairing

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Set Filter Topology Complex Matrix

theorem entry_n_identity (p : Tuple) (t k : ℂ) (r c : ℕ) :
    entry (Move.n.step p) t k r c = entry p t k r c := rfl

theorem entry_ng_identity (p : Tuple) (t k : ℂ) (r c : ℕ) :
    entry (Move.ng.step p) t k (r + 1) c = entry p t k r c := by
  simp only [entry, integrand, Move.step, Nat.cast_add, Nat.cast_one]
  congr 1
  funext z
  rw [show (r : ℤ) + 1 - (p.g + 1) = (r : ℤ) - p.g by ring]

theorem entry_b_identity (p : Tuple) (t k : ℂ) (r c : ℕ) :
    entry (Move.b.step p) t k r (c + 1) = entry p t k r c := by
  simp only [entry, integrand, Move.step, Nat.cast_add, Nat.cast_one]
  congr 1
  funext z
  rw [show p.b - 1 + ((c : ℤ) + 1) = p.b + (c : ℤ) by ring]

theorem moment_q_identity {p : Tuple} (hp : p.Adm) (hm : (Move.q.step p).Adm)
    (t k : ℂ) (e : ℤ) (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) (c : ℕ) :
    moment (Move.q.step p) t k e c = moment p t k e c - moment p t k e (c + 1) := by
  have hq : 0 ≤ p.q := by have hh := hp.2.2.2.2.1; omega
  have hqN := Int.toNat_of_nonneg hq
  have hqN' := Int.toNat_of_nonneg (show 0 ≤ p.q + 1 by omega)
  have hsucc : (p.q + 1).toNat = p.q.toNat + 1 := by omega
  have hβ (s : ℝ) : betaMonomial (Move.q.step p) c s =
      betaMonomial p c s - betaMonomial p (c + 1) s := by
    unfold betaMonomial
    simp only [Move.step, hsucc, pow_succ, show p.b.toNat + (c + 1) = p.b.toNat + c + 1 by omega]
    push_cast
    ring
  have hfun : (fun s : ℝ => rowCauchy (Move.q.step p) t k e s * betaMonomial (Move.q.step p) c s) =
      (fun s : ℝ => rowCauchy p t k e s * betaMonomial p c s - rowCauchy p t k e s * betaMonomial p (c + 1) s) := by
    funext s
    rw [hβ]
    have hC : rowCauchy (Move.q.step p) t k e s = rowCauchy p t k e s := rfl
    rw [hC, mul_sub]
  rw [← rowCauchy_moment hm t k e (by simpa only [Move.step] using he)
      (by simpa only [Move.step] using he') c,
    ← rowCauchy_moment hp t k e he he' c,
    ← rowCauchy_moment hp t k e he he' (c + 1)]
  change (∫ s in Icc (0 : ℝ) 1, rowCauchy (Move.q.step p) t k e s * betaMonomial (Move.q.step p) c s) = _
  rw [hfun, integral_sub (integrable_rowCauchy_pairing hp t k e he he' c)
    (integrable_rowCauchy_pairing hp t k e he he' (c + 1))]
  rfl

theorem entry_q_identity {p : Tuple} (hp : p.Adm) (hm : (Move.q.step p).Adm)
    (t k : ℂ) (r c : ℕ) (hr : r ≤ p.n) :
    entry (Move.q.step p) t k r c = entry p t k r c - entry p t k r (c + 1) := by
  simpa only [entry_eq_moment, Move.step] using
    moment_q_identity hp hm t k ((r : ℤ) - p.g) (by omega) (by omega) c

#print axioms entry_q_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step

