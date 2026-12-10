module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Pairing
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.TransformOne

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Set Filter Topology Complex Matrix

noncomputable def rowMassIntegral (p : Tuple) (t k : ℂ) (e : ℤ) : ℂ :=
  ∫ z : ℝ, rowMass p t k e z

theorem moment_T₁_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T₁.step p).Adm)
    (t k : ℂ) (e : ℤ) (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) (c : ℕ) :
    moment (Move.T₁.step p) t k e c = -moment p t k e c +
      rowMassIntegral p t k e * betaMoment (Move.T₁.step p) c := by
  have hq : 1 ≤ p.q := hp.2.2.2.2.1
  have hqN := Int.toNat_of_nonneg (show 0 ≤ p.q by omega)
  have hqN' := Int.toNat_of_nonneg (show 0 ≤ p.q - 1 by omega)
  have hsucc : p.q.toNat = (p.q - 1).toNat + 1 := by omega
  have hβ (s : ℝ) : betaMonomial p c s = (1 - (s : ℂ)) * betaMonomial (Move.T₁.step p) c s := by
    unfold betaMonomial
    simp only [Move.step]
    rw [hsucc, pow_succ]
    push_cast
    ring
  have heq : (fun s : ℝ => rowCauchy (Move.T₁.step p) t k e s * betaMonomial (Move.T₁.step p) c s) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (fun s : ℝ => -(rowCauchy p t k e s * betaMonomial p c s) + rowMassIntegral p t k e * betaMonomial (Move.T₁.step p) c s) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsid : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
    rw [rowCauchy_T₁_identity hp hm t k e he he' hsid, hβ]
    unfold rowMassIntegral
    ring
  rw [← rowCauchy_moment hm t k e (by simpa only [Move.step] using he)
      (by simpa only [Move.step] using he') c,
    ← rowCauchy_moment hp t k e he he' c]
  change (∫ s in Icc (0 : ℝ) 1, rowCauchy (Move.T₁.step p) t k e s * betaMonomial (Move.T₁.step p) c s) =
    -(∫ s in Icc (0 : ℝ) 1, rowCauchy p t k e s * betaMonomial p c s) + rowMassIntegral p t k e * betaMoment (Move.T₁.step p) c
  have hneg : Integrable (fun s : ℝ => -(rowCauchy p t k e s * betaMonomial p c s))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hf : -(fun s : ℝ => rowCauchy p t k e s * betaMonomial p c s) =
        (fun s : ℝ => -(rowCauchy p t k e s * betaMonomial p c s)) := by
      funext s
      rfl
    have hh := (integrable_rowCauchy_pairing hp t k e he he' c).neg
    rw [hf] at hh
    exact hh
  rw [integral_congr_ae heq, integral_add hneg
    ((integrable_betaMonomial (Move.T₁.step p) c).const_mul _), integral_neg, integral_const_mul]
  rfl

theorem matrix_T₁_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T₁.step p).Adm) (t k : ℂ) :
    A (Move.T₁.step p) t k = -A p t k + vecMulVec
      (fun r : Fin p.n => rowMassIntegral p t k ((r : ℤ) - p.g))
      (fun c : Fin p.n => betaMoment (Move.T₁.step p) c) := by
  ext r c
  have hr : r.val < p.n := by simpa only [Move.step] using r.isLt
  have hh := moment_T₁_identity hp hm t k ((r : ℤ) - p.g) (by omega) (by omega) c
  change entry (Move.T₁.step p) t k r c = -entry p t k r c +
    rowMassIntegral p t k ((r : ℤ) - p.g) * betaMoment (Move.T₁.step p) c
  simpa only [entry_eq_moment, Move.step] using hh

#print axioms matrix_T₁_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step


