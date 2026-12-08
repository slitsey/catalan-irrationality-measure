module

public import CatalanCore.Uniform.Decay.Machine.Krawczyk
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Defs

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open CatalanCore.Uniform.Decay.CurveSign
open Set

/-- A rational contraction certificate on exactly the requested parameter box. -/
def boxCertificate {n : ℕ} (lo hi : Fin n → ℚ)
    (A B : Matrix (Fin n) (Fin n) ℚ) (residual : Fin n → RatInterval)
    (jacobian : Fin n → Fin n → RatInterval) (q : ℚ) : KrawczykCert n where
  centre := fun i => (lo i + hi i)/2
  radius := fun i => (hi i-lo i)/2
  preconditioner := A
  leftInverse := B
  residual := residual
  jacobian := jacobian
  contraction := q

def boxCheck {n : ℕ} (lo hi : Fin n → ℚ) (A B : Matrix (Fin n) (Fin n) ℚ)
    (residual : Fin n → RatInterval) (jacobian : Fin n → Fin n → RatInterval) (q : ℚ) : Bool :=
  krawczykCheck (boxCertificate lo hi A B residual jacobian q)

theorem boxCertificate_carrier {n : ℕ} (lo hi : Fin n → ℚ)
    (A B : Matrix (Fin n) (Fin n) ℚ) (residual : Fin n → RatInterval)
    (jacobian : Fin n → Fin n → RatInterval) (q : ℚ) :
    (boxCertificate lo hi A B residual jacobian q).carrier = {x | InBox lo hi x} := by
  ext x
  simp only [KrawczykCert.carrier, KrawczykCert.realCentre, boxCertificate, Set.mem_setOf_eq, InBox]
  constructor
  · intro h i
    have hh := abs_le.mp (h i)
    push_cast at hh
    constructor <;> linarith
  · intro h i
    have hh := h i
    apply abs_le.mpr
    push_cast
    constructor <;> linarith

/-- The design-free box theorem reused by the executable integral solver. Residual and
Jacobian containment are internal obligations discharged by its interval evaluator. -/
theorem boxCheck_sound {n : ℕ} (lo hi : Fin n → ℚ)
    (A B : Matrix (Fin n) (Fin n) ℚ) (residual : Fin n → RatInterval)
    (jacobian : Fin n → Fin n → RatInterval) (q : ℚ)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (hcheck : boxCheck lo hi A B residual jacobian q = true)
    (hderiv : ∀ x, InBox lo hi x → HasFDerivWithinAt F (D x) {y | InBox lo hi y} x)
    (hresidual : ∀ i, (residual i).Contains (F (fun j => (((lo j+hi j)/2 : ℚ) : ℝ)) i))
    (hjacobian : ∀ x, InBox lo hi x → ∀ i j, (jacobian i j).Contains (D x (Pi.single j 1) i)) :
    ∃! x : Fin n → ℝ, InBox lo hi x ∧ F x = 0 := by
  have hc := boxCertificate_carrier lo hi A B residual jacobian q
  have hd : ∀ x ∈ (boxCertificate lo hi A B residual jacobian q).carrier,
      HasFDerivWithinAt F (D x) (boxCertificate lo hi A B residual jacobian q).carrier x := by
    rw [hc]
    exact hderiv
  have hr : ∀ i, ((boxCertificate lo hi A B residual jacobian q).residual i).Contains
      (F (boxCertificate lo hi A B residual jacobian q).realCentre i) := hresidual
  have hj : ∀ x ∈ (boxCertificate lo hi A B residual jacobian q).carrier, ∀ i j,
      ((boxCertificate lo hi A B residual jacobian q).jacobian i j).Contains (D x (Pi.single j 1) i) := by
    rw [hc]
    exact hjacobian
  have hh := krawczykCheck_sound hcheck F D hd hr hj
  simpa only [hc, Set.mem_setOf_eq] using hh

#print axioms boxCheck_sound

end CatalanCore.Uniform.Decay.Machine.SolveAux
