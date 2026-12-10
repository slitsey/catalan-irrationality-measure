module

public import CatalanCore.Uniform.NV.Mech.Nearby
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

namespace CatalanCore.Uniform

open Filter Finset Polynomial

/-- Bounded Hasse derivatives at the same index scales as the original
polynomials. Hasse derivatives are the derivatives divided by the factorial. -/
noncomputable abbrev derivFamily (Fam : PolyFamily) (J : ℕ) : PolyFamily where
  const := Fam.const
  ι := Fam.ι × Fin (J + 1)
  deg := fun i => (Fam.Q i.1).natDegree - i.2.val
  Adm := fun i => Fam.Adm i.1
  Q := fun i => hasseDeriv i.2.val (Fam.Q i.1)

def derivScale (Fam : PolyFamily) (scale : Fam.ι → ℕ) (J : ℕ)
    (i : (derivFamily Fam J).ι) : ℕ := scale i.1

/-- The nearby selector may use a different derivative order at each input. -/
def HasNearbyNonzeroPolynomialForm (Fam : PolyFamily) (scale : Fam.ι → ℕ) (c : ℝ)
    (J : ℕ) : Prop :=
  ∀ ε > 0, ∃ R0 : ℕ, ∀ i, Fam.Adm i → R0 ≤ scale i → ∀ x : ℚ,
    |Fam.const - (x : ℝ)| ≤ Real.exp (-(c + ε) * (scale i : ℝ)) →
      ∃ j : Fin (J + 1), (hasseDeriv j.val (Fam.Q i)).eval x ≠ 0

/-- A common integer multiplier clears the coefficients of each admissible
polynomial, with the logarithmic growth bound at scale degree d. -/
def HasScaledCoefficientClearing (Fam : PolyFamily) (scale : Fam.ι → ℕ) (d : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ den : Fam.ι → ℕ, (∀ i, 0 < den i) ∧
    (∀ i, Fam.Adm i → ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) = C (den i : ℚ) * Fam.Q i) ∧
    (∀ ε > 0, ∃ R0 : ℕ, ∀ i, Fam.Adm i → R0 ≤ scale i →
      Real.log (den i) ≤ (Λ + ε) * (scale i : ℝ) ^ d)

/-- Uniform decay on the complex discs required for Cauchy's formula. -/
def HasComplexScaledDecay (Fam : PolyFamily) (scale : Fam.ι → ℕ) (d : ℕ)
    (D ρ : ℝ) : Prop :=
  ∀ ε > 0, ∃ R0 : ℕ, ∀ i, Fam.Adm i → R0 ≤ scale i → ∀ z : ℂ,
    ‖z - (Fam.const : ℂ)‖ ≤ Real.exp (-(ρ + ε) * (scale i : ℝ)) →
      ‖((Fam.Q i).map (algebraMap ℚ ℂ)).eval z‖ ≤ Real.exp (-(D - ε) * (scale i : ℝ) ^ d)

/-- Relative scale selection still applies when nonvanishing uses a bounded
derivative. The sum of squares represents the finite choice at each rational. -/
theorem nvWindow_of_bounded_order {Fam : PolyFamily} {scale : Fam.ι → ℕ}
    {J : ℕ} {c μ a b : ℝ} (h : HasNearbyNonzeroPolynomialForm Fam scale c J)
    (hcover : HasRelativeScaleCover Fam scale)
    (hc : 0 ≤ c) (ha : 0 < a) (hab : a < b) (hcb : c * b < μ) :
    NVWindow (derivFamily Fam J) (derivScale Fam scale J) μ a b := by
  let aux : PolyFamily :=
    { const := Fam.const
      ι := Fam.ι
      deg := fun i => 2 * (Fam.Q i).natDegree
      Adm := Fam.Adm
      Q := fun i => ∑ j : Fin (J + 1), (hasseDeriv j.val (Fam.Q i)) ^ 2 }
  have hEval (i : Fam.ι) (x : ℚ) : aux.evalQ i x =
      ∑ j : Fin (J + 1), ((hasseDeriv j.val (Fam.Q i)).eval x) ^ 2 := by
    change evalRingHom x (∑ j : Fin (J + 1), (hasseDeriv j.val (Fam.Q i)) ^ 2) = _
    simp only [map_sum, map_pow] <;> rfl
  have hAux : HasNearbyNV aux scale c := by
    intro ε hε
    obtain ⟨R0, hR0⟩ := h ε hε
    refine ⟨R0, fun i hi hlarge x hx => ?_⟩
    obtain ⟨j, hj⟩ := hR0 i hi hlarge x hx
    rw [hEval]
    exact ne_of_gt (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩)
  have hw := nvWindow_of_hasNearbyNV hAux hcover hc ha hab hcb
  filter_upwards [hw] with q hq
  intro p hp
  obtain ⟨i, hi, hlo, hhi, hne⟩ := hq p hp
  obtain ⟨j, hj⟩ : ∃ j : Fin (J + 1), (hasseDeriv j.val (Fam.Q i)).eval ((p : ℚ) / q) ≠ 0 := by
    by_contra! hall
    exact hne (by rw [hEval]; simp [hall])
  exact ⟨⟨i, j⟩, hi, hlo, hhi, hj⟩

private theorem integral_eval_div (P : ℤ[X]) {e : ℕ} (he : P.natDegree ≤ e)
    (p q : ℤ) (hq : 0 < q) :
    ∃ z : ℤ, (q : ℚ) ^ e * (P.map (Int.castRingHom ℚ)).eval ((p : ℚ) / q) = z := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have hpq : (Int.castRingHom ℚ) q * ((p : ℚ) / q) = (Int.castRingHom ℚ) p := by
    change (q : ℚ) * ((p : ℚ) / q) = (p : ℚ)
    exact mul_div_cancel₀ _ hqQ
  have hEval := Polynomial.scaleRoots_eval₂_mul (p := P) (Int.castRingHom ℚ) ((p : ℚ) / q) q
  rw [hpq, Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map] at hEval
  change (((P.scaleRoots q).eval p : ℤ) : ℚ) =
    (q : ℚ) ^ P.natDegree * (P.map (Int.castRingHom ℚ)).eval ((p : ℚ) / q) at hEval
  refine ⟨q ^ (e - P.natDegree) * (P.scaleRoots q).eval p, ?_⟩
  calc
    (q : ℚ) ^ e * (P.map (Int.castRingHom ℚ)).eval ((p : ℚ) / q) =
        (q : ℚ) ^ (e - P.natDegree) * ((q : ℚ) ^ P.natDegree *
          (P.map (Int.castRingHom ℚ)).eval ((p : ℚ) / q)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel he]
    _ = (q : ℚ) ^ (e - P.natDegree) * (((P.scaleRoots q).eval p : ℤ) : ℚ) := by
      rw [← hEval]
    _ = ((q ^ (e - P.natDegree) * (P.scaleRoots q).eval p : ℤ) : ℚ) := by push_cast; rfl

/-- Integer coefficient clearing commutes with bounded Hasse differentiation. -/
theorem hasScaledContentD_derivFamily {Fam : PolyFamily} {scale : Fam.ι → ℕ}
    {d J : ℕ} {Λ : ℝ} (h : HasScaledCoefficientClearing Fam scale d Λ) :
    HasScaledContentD (derivFamily Fam J) (derivScale Fam scale J) d Λ := by
  obtain ⟨den, hpos, hCoeff, hgrowth⟩ := h
  refine ⟨fun i => den i.1, fun i => hpos i.1, ?_, ?_⟩
  · intro i hi p q hq
    obtain ⟨P, hP⟩ := hCoeff i.1 hi
    let T := hasseDeriv i.2.val P
    have hMap : T.map (Int.castRingHom ℚ) =
        C (den i.1 : ℚ) * hasseDeriv i.2.val (Fam.Q i.1) := by
      dsimp [T]
      rw [← hasseDeriv_map, hP, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul]
    have hCast : Function.Injective (Int.castRingHom ℚ) := by
      intro p q he
      change (p : ℚ) = (q : ℚ) at he
      exact_mod_cast he
    have hDen : (den i.1 : ℚ) ≠ 0 := by exact_mod_cast (hpos i.1).ne'
    have hDegree := congrArg natDegree hMap
    rw [natDegree_map_eq_of_injective hCast, natDegree_C_mul hDen] at hDegree
    obtain ⟨z, hz⟩ := integral_eval_div T (hDegree.le.trans
      (natDegree_hasseDeriv_le (Fam.Q i.1) i.2.val)) p q hq
    rw [hMap, eval_mul, eval_C, ← mul_assoc] at hz
    exact ⟨z, hz⟩
  · intro ε hε
    obtain ⟨R0, hR0⟩ := hgrowth ε hε
    exact ⟨R0, fun i hi hr => hR0 i.1 hi hr⟩

#print axioms nvWindow_of_bounded_order
#print axioms hasScaledContentD_derivFamily

end CatalanCore.Uniform
