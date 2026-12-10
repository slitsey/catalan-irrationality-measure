module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Transform
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PairingIdentity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Set Filter Topology Complex Matrix

noncomputable def betaMonomial (p : Tuple) (c : ℕ) (s : ℝ) : ℂ :=
  (s ^ (p.b.toNat + c) * (1 - s) ^ p.q.toNat : ℝ)
noncomputable def betaMoment (p : Tuple) (c : ℕ) : ℂ :=
  ∫ s in Icc (0 : ℝ) 1, betaMonomial p c s

theorem integrable_betaMonomial (p : Tuple) (c : ℕ) :
    Integrable (betaMonomial p c) (volume.restrict (Icc (0 : ℝ) 1)) := by
  exact (by unfold betaMonomial; fun_prop : Continuous (betaMonomial p c)).continuousOn.integrableOn_Icc

theorem integrable_rowCauchy_pairing {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) (c : ℕ) :
    Integrable (fun s : ℝ => rowCauchy p t k e s * betaMonomial p c s)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hh := IntegrableOn.mul_continuousOn
    (g := columnDensity p t k e) (g' := fun s : ℝ => (s : ℂ) ^ c)
    (K := Icc (0 : ℝ) 1) (integrable_columnDensity hp t k e he he') (by fun_prop) isCompact_Icc
  have hfun : (fun s : ℝ => rowCauchy p t k e s * betaMonomial p c s) =
      (fun s : ℝ => columnDensity p t k e s * (s : ℂ) ^ c) := by
    ext s
    simp only [columnDensity, betaMonomial, pow_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [hfun]
  exact hh

/-- The T step changes every pairing by one separated product. -/
theorem moment_T_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T.step p).Adm)
    (t k : ℂ) (e : ℤ) (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) (c : ℕ) :
    moment (Move.T.step p) t k e c = moment p t k e c - rowCauchy p t k e 0 * betaMoment p c := by
  have hb0 : 0 ≤ p.b := by have hh := hp.2.2.2.1; omega
  have hbN : (p.b.toNat : ℤ) = p.b := Int.toNat_of_nonneg hb0
  have hbN' : (((p.b + 1).toNat : ℕ) : ℤ) = p.b + 1 := Int.toNat_of_nonneg (by omega)
  have hsucc : (p.b + 1).toNat = p.b.toNat + 1 := by omega
  have hβ (s : ℝ) : betaMonomial (Move.T.step p) c s = (s : ℂ) * betaMonomial p c s := by
    unfold betaMonomial
    simp only [Move.step, hsucc]
    rw [show p.b.toNat + 1 + c = p.b.toNat + c + 1 by omega, pow_succ]
    push_cast
    ring
  have heq : (fun s : ℝ => rowCauchy (Move.T.step p) t k e s * betaMonomial (Move.T.step p) c s) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (fun s : ℝ => rowCauchy p t k e s * betaMonomial p c s - rowCauchy p t k e 0 * betaMonomial p c s) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsid : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
    have hh := rowCauchy_T_identity hp hm t k e he he' hsid
    rw [hβ]
    linear_combination betaMonomial p c s * hh
  rw [← rowCauchy_moment hm t k e (by simpa only [Move.step] using he)
      (by simpa only [Move.step] using he') c,
    ← rowCauchy_moment hp t k e he he' c]
  change (∫ s in Icc (0 : ℝ) 1, rowCauchy (Move.T.step p) t k e s * betaMonomial (Move.T.step p) c s) =
    (∫ s in Icc (0 : ℝ) 1, rowCauchy p t k e s * betaMonomial p c s) - rowCauchy p t k e 0 * betaMoment p c
  rw [integral_congr_ae heq, integral_sub (integrable_rowCauchy_pairing hp t k e he he' c)
    ((integrable_betaMonomial p c).const_mul _), integral_const_mul]
  rfl

theorem entry_T_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T.step p).Adm)
    (t k : ℂ) (r c : ℕ) (hr : r ≤ p.n) :
    entry (Move.T.step p) t k r c = entry p t k r c -
      rowCauchy p t k ((r : ℤ) - p.g) 0 * betaMoment p c := by
  simpa only [entry_eq_moment, Move.step] using
    moment_T_identity hp hm t k ((r : ℤ) - p.g) (by omega) (by omega) c

/-- The T move is a rank-one subtraction from the common moment matrix. -/
theorem matrix_T_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T.step p).Adm) (t k : ℂ) :
    A (Move.T.step p) t k = A p t k + vecMulVec
      (fun r : Fin p.n => -rowCauchy p t k ((r : ℤ) - p.g) 0)
      (fun c : Fin p.n => betaMoment p c) := by
  ext r c
  have hh := entry_T_identity hp hm t k r c (Nat.le_of_lt r.isLt)
  change entry (Move.T.step p) t k r c = entry p t k r c +
    (-rowCauchy p t k ((r : ℤ) - p.g) 0) * betaMoment p c
  simpa only [neg_mul, sub_eq_add_neg] using hh

#print axioms matrix_T_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step


