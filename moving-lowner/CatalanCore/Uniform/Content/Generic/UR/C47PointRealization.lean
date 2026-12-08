module

public import CatalanCore.Uniform.Content.Generic.UR.PointForm
public import CatalanCore.Uniform.Content.Generic.UR.GaussField
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset
open scoped Polynomial

/-- Prime-independent formal fractions before and after the encoded affine relations. -/
structure C47PointExpression (P : PointForm) (ι : Type) where
  dimension : ℕ
  formalNumerator : ι → MvPolynomial (Fin P.freeConstants.length) ℚ
  formalDenominator : ι → MvPolynomial (Fin P.freeConstants.length) ℚ
  relation : Fin P.freeConstants.length → MvPolynomial (Fin dimension) ℚ
  numerator : ι → MvPolynomial (Fin dimension) ℚ
  denominator : ι → MvPolynomial (Fin dimension) ℚ

namespace C47PointExpression

variable {P : PointForm} {ι : Type}

noncomputable def substitutedNumerator (E : C47PointExpression P ι) (i : ι) :
    MvPolynomial (Fin E.dimension) ℚ :=
  MvPolynomial.eval₂ MvPolynomial.C E.relation (E.formalNumerator i)

noncomputable def substitutedDenominator (E : C47PointExpression P ι) (i : ι) :
    MvPolynomial (Fin E.dimension) ℚ :=
  MvPolynomial.eval₂ MvPolynomial.C E.relation (E.formalDenominator i)

end C47PointExpression

variable {P : PointForm} {ι : Type}

noncomputable def c47Normalized (E : C47PointExpression P ι) (i : ι) : MvPolynomial (Fin E.dimension) ℚ :=
  MvPolynomial.C ((E.denominator i).constantCoeff)⁻¹ * E.numerator i

def c47GradientSpan (E : C47PointExpression P ι) (OnTail : ι → Prop) :
    Submodule ℚ (Fin E.dimension → ℚ) :=
  Submodule.span ℚ {v | ∃ i, OnTail i ∧ ∃ α : Fin E.dimension →₀ ℕ,
    v = fun j =>
      (E.denominator i * MvPolynomial.pderiv j (E.numerator i) -
        E.numerator i * MvPolynomial.pderiv j (E.denominator i)).coeff α}

noncomputable def c47Coordinate {r : ℕ} (ell : Fin r → ℤ) : MvPolynomial (Fin r) ℚ :=
  ∑ j, MvPolynomial.C (ell j : ℚ) * MvPolynomial.X j

noncomputable def c47MvGauss (p : ℕ) [Fact p.Prime] {σ : Type*} (Q : MvPolynomial σ ℚ) : WithTop ℤ :=
  GaussField.gv (MvPolynomial.map (algebraMap ℚ ℚ_[p]) Q)

noncomputable def c47Order (p : ℕ) [Fact p.Prime] (q : ℚ) : WithTop ℤ :=
  Padic.addValuation (q : ℚ_[p])

noncomputable def c47PolyGauss (p : ℕ) [Fact p.Prime] (Q : ℚ[X]) : WithTop ℤ :=
  Q.support.inf fun k => c47Order p (Q.coeff k)

/-- One primitive direction, with its integral section, for the entire admitted tail. -/
structure C47PointRealization (E : C47PointExpression P ι) (OnTail : ι → Prop) where
  direction : Fin E.dimension → ℤ
  bezout : Fin E.dimension → ℤ
  dot_one : ∑ j, direction j * bezout j = 1
  positive_first : ∀ j, direction j ≠ 0 → (∀ k < j, direction k = 0) → 0 < direction j
  follows_direction : c47GradientSpan E OnTail ≤
    Submodule.span ℚ {fun j => (direction j : ℚ)}
  relation_affine : ∀ j, (E.relation j).totalDegree ≤ 1
  source_exact : ∀ i, OnTail i →
    c47Normalized E i * E.substitutedDenominator i = E.substitutedNumerator i
  polynomial : ι → ℚ[X]
  section_formula : ∀ i, OnTail i →
    polynomial i = MvPolynomial.eval₂ Polynomial.C
      (fun j => Polynomial.C (bezout j : ℚ) * Polynomial.X) (c47Normalized E i)
  reembed : ∀ i, OnTail i →
    (polynomial i).eval₂ MvPolynomial.C (c47Coordinate direction) = c47Normalized E i
  gauss_eq : ∀ i, OnTail i → ∀ (p : ℕ) [Fact p.Prime],
    c47PolyGauss p (polynomial i) = c47MvGauss p (c47Normalized E i)

def c47RelationCheck (E : C47PointExpression P ι) : Bool :=
  decide (∀ j, (E.relation j).totalDegree ≤ 1)

noncomputable def c47ReduceCheck (E : C47PointExpression P ι) (i : ι) : Bool :=
  decide (E.substitutedDenominator i ≠ 0 ∧ E.denominator i ≠ 0 ∧
    E.substitutedNumerator i * E.denominator i = E.numerator i * E.substitutedDenominator i)

def c47PolynomialCheck (E : C47PointExpression P ι) (i : ι) : Bool :=
  decide ((E.denominator i).constantCoeff ≠ 0 ∧
    ∀ a : (E.denominator i).support, a.val = 0)

theorem c47RelationCheck_sound {E : C47PointExpression P ι} (h : c47RelationCheck E = true) :
    ∀ j, (E.relation j).totalDegree ≤ 1 :=
  of_decide_eq_true h

theorem c47ReduceCheck_sound {E : C47PointExpression P ι} {i : ι} (h : c47ReduceCheck E i = true) :
    E.substitutedDenominator i ≠ 0 ∧ E.denominator i ≠ 0 ∧
      E.substitutedNumerator i * E.denominator i = E.numerator i * E.substitutedDenominator i :=
  of_decide_eq_true h

theorem c47PolynomialCheck_sound {E : C47PointExpression P ι} {i : ι}
    (h : c47PolynomialCheck E i = true) :
    ∃ c : ℚ, c ≠ 0 ∧ E.denominator i = MvPolynomial.C c := by
  have hData : (E.denominator i).constantCoeff ≠ 0 ∧
      ∀ a : (E.denominator i).support, a.val = 0 := of_decide_eq_true h
  refine ⟨(E.denominator i).constantCoeff, hData.1, ?_⟩
  ext a
  by_cases ha : a = 0
  · subst a
    rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.constantCoeff_eq]
  · have hOutside : a ∉ (E.denominator i).support := fun hs => ha (hData.2 ⟨a, hs⟩)
    exact (MvPolynomial.notMem_support_iff.mp hOutside).trans
      (MvPolynomial.coeff_C_of_ne_zero ha _).symm

def c47LineCheck {r : ℕ} (rows : Finset (Fin r → ℚ)) (ell : Fin r → ℚ) : Bool :=
  decide (ell ≠ 0 ∧ ∀ v : rows, ∀ j k, ell j * v.val k = ell k * v.val j)

def c47RankOneCheck {r : ℕ} (rows : Finset (Fin r → ℚ)) : Bool :=
  decide (∃ ell : rows, c47LineCheck rows ell.val = true)

theorem c47LineCheck_sound {r : ℕ} {rows : Finset (Fin r → ℚ)} {ell : Fin r → ℚ}
    (h : c47LineCheck rows ell = true) :
    ell ≠ 0 ∧ Submodule.span ℚ (↑rows : Set (Fin r → ℚ)) ≤ Submodule.span ℚ {ell} := by
  have hData : ell ≠ 0 ∧ ∀ v : rows, ∀ j k, ell j * v.val k = ell k * v.val j :=
    of_decide_eq_true h
  rcases hData with ⟨hn, hMinor⟩
  refine ⟨hn, Submodule.span_le.mpr ?_⟩
  intro v hv
  have hPivot : ∃ j, ell j ≠ 0 := by
    by_contra! hAll
    exact hn (funext hAll)
  obtain ⟨j, hj⟩ := hPivot
  refine Submodule.mem_span_singleton.mpr ⟨v j / ell j, ?_⟩
  funext k
  change v j / ell j * ell k = v k
  have hMinor' : ell j * v k = ell k * v j := hMinor ⟨v, hv⟩ j k
  calc
    _ = (v j * ell k) / ell j := by ring
    _ = _ := (div_eq_iff hj).2 (by
      rw [mul_comm (v j), ← hMinor', mul_comm (ell j)])

theorem c47RankOneCheck_sound {r : ℕ} {rows : Finset (Fin r → ℚ)}
    (h : c47RankOneCheck rows = true) :
    Module.finrank ℚ (Submodule.span ℚ (↑rows : Set (Fin r → ℚ))) = 1 := by
  have hData : ∃ ell : rows, c47LineCheck rows ell.val = true := of_decide_eq_true h
  obtain ⟨ell, he⟩ := hData
  obtain ⟨hn, hLine⟩ := c47LineCheck_sound he
  have hSub : Submodule.span ℚ {ell.val} ≤ Submodule.span ℚ (↑rows : Set (Fin r → ℚ)) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ell.property)
  rw [le_antisymm hLine hSub]
  exact finrank_span_singleton hn

private theorem c47_primitive_direction {r : ℕ} (v : Fin r → ℚ) (hv : v ≠ 0) :
    ∃ ell z : Fin r → ℤ,
      (∑ j, ell j * z j) = 1 ∧
      (∀ j, ell j ≠ 0 → (∀ k < j, ell k = 0) → 0 < ell j) ∧
      v ∈ Submodule.span ℚ {fun j => (ell j : ℚ)} := by
  let d : ℕ := ∏ j, (v j).den
  let f (j : Fin r) : ℤ := (v j).num * ((d / (v j).den : ℕ) : ℤ)
  have hd : (d : ℚ) ≠ 0 := by
    have h : 0 < d := Finset.prod_pos fun j _ => (v j).den_pos
    exact_mod_cast h.ne'
  have hClear (j : Fin r) : (f j : ℚ) = (d : ℚ) * v j := by
    have hDen : ((v j).den : ℚ) ≠ 0 := by exact_mod_cast (v j).den_pos.ne'
    have hDvd : (v j).den ∣ d := Finset.dvd_prod_of_mem (fun k => (v k).den) (mem_univ j)
    have hMul : ((d / (v j).den : ℕ) : ℚ) * ((v j).den : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hDvd
    have hNum : ((v j).num : ℚ) = v j * ((v j).den : ℚ) :=
      (div_eq_iff hDen).mp (Rat.num_div_den (v j))
    change (((v j).num * ((d / (v j).den : ℕ) : ℤ) : ℤ) : ℚ) = _
    rw [Int.cast_mul, Int.cast_natCast, hNum, mul_assoc, mul_comm ((v j).den : ℚ), hMul, mul_comm]
  let g : ℤ := (univ : Finset (Fin r)).gcd f
  have hDvd (j : Fin r) : g ∣ f j := Finset.gcd_dvd (mem_univ j)
  have hg : g ≠ 0 := by
    intro hg₀
    apply hv
    funext j
    have hf : f j = 0 := zero_dvd_iff.mp (hg₀ ▸ hDvd j)
    have hj := hClear j
    rw [hf, Int.cast_zero, eq_comm] at hj
    exact (mul_eq_zero.mp hj).resolve_left hd
  let l (j : Fin r) := f j / g
  have hDiv (j : Fin r) : l j * g = f j := Int.ediv_mul_cancel (hDvd j)
  obtain ⟨z, hz⟩ := Finset.gcd_eq_sum_mul (univ : Finset (Fin r)) f
  have hFactor : (∑ j, f j * z j) = (∑ j, l j * z j) * g := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hDiv j]
    ring
  have hDot : ∑ j, l j * z j = 1 := mul_right_cancel₀ hg (by
    rw [← hFactor, one_mul]
    exact hz.symm)
  let T := (univ : Finset (Fin r)).filter fun j => l j ≠ 0
  have hT : T.Nonempty := by
    by_contra hEmpty
    have hZero (j : Fin r) : l j = 0 := by
      by_contra hj
      exact hEmpty ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    simp only [hZero, zero_mul, sum_const_zero] at hDot
    exact zero_ne_one hDot
  let j₀ := T.min' hT
  have hj₀ : l j₀ ≠ 0 := (mem_filter.mp (Finset.min'_mem T hT)).2
  let a : ℤ := if 0 < l j₀ then 1 else -1
  have hSign : a * a = 1 := by
    by_cases h : 0 < l j₀ <;> simp [a, h]
  have hPositive : 0 < a * l j₀ := by
    by_cases h : 0 < l j₀
    · simpa only [a, ite_eq_left h, one_mul] using h
    · have hl : l j₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hj₀
      simpa only [a, ite_eq_right h, neg_one_mul] using neg_pos.mpr hl
  refine ⟨fun j => a * l j, fun j => a * z j, ?_, ?_, ?_⟩
  · calc
      _ = ∑ j, (a * a) * (l j * z j) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 1 := by rw [hSign]; simpa only [one_mul] using hDot
  · intro j hj hPrev
    have hl : l j ≠ 0 := fun he => hj (by simp [he])
    have hjMem : j ∈ T := mem_filter.mpr ⟨mem_univ j, hl⟩
    have hLe : j₀ ≤ j := Finset.min'_le T j hjMem
    have hEq : j₀ = j := by
      by_contra hNe
      exact hPositive.ne' (hPrev j₀ (lt_of_le_of_ne hLe hNe))
    rwa [← hEq]
  · refine Submodule.mem_span_singleton.mpr ⟨(g : ℚ) * (a : ℚ) / (d : ℚ), ?_⟩
    funext j
    change (g : ℚ) * (a : ℚ) / (d : ℚ) * ((a * l j : ℤ) : ℚ) = v j
    have hSignQ : (a : ℚ) * (a : ℚ) = 1 := by exact_mod_cast hSign
    have hDivQ : (l j : ℚ) * (g : ℚ) = (d : ℚ) * v j := by
      calc
        _ = (f j : ℚ) := by exact_mod_cast hDiv j
        _ = _ := hClear j
    rw [Int.cast_mul]
    calc
      _ = (a : ℚ) * (a : ℚ) * ((l j : ℚ) * (g : ℚ)) / (d : ℚ) := by ring
      _ = _ := by
        rw [hSignQ, one_mul, hDivQ]
        exact (div_eq_iff hd).2 (mul_comm _ _)

private theorem c47_affine_line_derivative {r : ℕ} (P : MvPolynomial (Fin r) ℚ)
    (a b : Fin r → ℚ) :
    let g (j : Fin r) := Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X
    let ev := MvPolynomial.eval₂Hom Polynomial.C g
    Polynomial.derivative (ev P) =
      ∑ j, Polynomial.C (b j) * ev (MvPolynomial.pderiv j P) := by
  dsimp only
  let g (j : Fin r) := Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X
  let ev := MvPolynomial.eval₂Hom Polynomial.C g
  change Polynomial.derivative (ev P) = ∑ j, Polynomial.C (b j) * ev (MvPolynomial.pderiv j P)
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp only [ev, MvPolynomial.eval₂Hom_C, MvPolynomial.pderiv_C, map_zero,
      Polynomial.derivative_C, mul_zero, Finset.sum_const_zero]
  | add P Q hP hQ =>
    simp only [map_add, Polynomial.derivative_add, hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P k hP =>
    have hX : ev (MvPolynomial.X k) = g k := MvPolynomial.eval₂Hom_X' _ _ _
    have hD : Polynomial.derivative (ev (MvPolynomial.X k)) = Polynomial.C (b k) := by
      rw [hX]
      simp only [g, Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_C_mul_X, zero_add]
    rw [map_mul, Polynomial.derivative_mul, hP, hD, Finset.sum_mul]
    have hExtra : (∑ j, Polynomial.C (b j) * ev (P * MvPolynomial.pderiv j (MvPolynomial.X k))) =
        ev P * Polynomial.C (b k) := by
      rw [Finset.sum_eq_single k]
      · rw [MvPolynomial.pderiv_X_self, mul_one, mul_comm]
      · intro j _ hj
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hj), mul_zero, map_zero, mul_zero]
      · exact fun hk => (hk (mem_univ k)).elim
    rw [← hExtra, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [MvPolynomial.pderiv_mul, map_add, map_mul ev (MvPolynomial.pderiv j P)]
    ring

private theorem c47_reembed_from_gradient {r : ℕ} (P H : MvPolynomial (Fin r) ℚ)
    (ell z : Fin r → ℤ) (hDot : ∑ j, ell j * z j = 1)
    (hGrad : ∀ j, MvPolynomial.pderiv j P = MvPolynomial.C (ell j : ℚ) * H) :
    (MvPolynomial.eval₂ Polynomial.C (fun j => Polynomial.C (z j : ℚ) * Polynomial.X) P).eval₂
      MvPolynomial.C (c47Coordinate ell) = P := by
  have hDotQ : ∑ j, (ell j : ℚ) * (z j : ℚ) = 1 := by exact_mod_cast hDot
  let Q := MvPolynomial.eval₂ Polynomial.C (fun j => Polynomial.C (z j : ℚ) * Polynomial.X) P
  apply MvPolynomial.funext
  intro x
  let t : ℚ := ∑ j, (ell j : ℚ) * x j
  let a (j : Fin r) := (z j : ℚ) * t
  let b (j : Fin r) := x j - a j
  let g (j : Fin r) := Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X
  let ev := MvPolynomial.eval₂Hom Polynomial.C g
  have hPerp : ∑ j, (ell j : ℚ) * b j = 0 := by
    have hA : (∑ j, (ell j : ℚ) * a j) = t := by
      calc
        _ = (∑ j, (ell j : ℚ) * (z j : ℚ)) * t := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
        _ = _ := by rw [hDotQ, one_mul]
    simpa only [b, mul_sub, Finset.sum_sub_distrib, hA] using (sub_self t)
  have hD : Polynomial.derivative (ev P) = 0 := by
    rw [c47_affine_line_derivative P a b]
    change (∑ j, Polynomial.C (b j) * ev (MvPolynomial.pderiv j P)) = 0
    have hTerm (j : Fin r) :
        Polynomial.C (b j) * ev (MvPolynomial.pderiv j P) =
          Polynomial.C ((ell j : ℚ) * b j) * ev H := by
      have hC : ev (MvPolynomial.C (ell j : ℚ)) = Polynomial.C (ell j : ℚ) :=
        MvPolynomial.eval₂Hom_C _ _ _
      rw [hGrad j, map_mul, hC, ← mul_assoc, ← map_mul, mul_comm (b j)]
    calc
      _ = ∑ j, Polynomial.C ((ell j : ℚ) * b j) * ev H :=
        Finset.sum_congr rfl (fun j _ => hTerm j)
      _ = 0 := by rw [← Finset.sum_mul, ← map_sum, hPerp, map_zero, zero_mul]
  have hConst : ev P = Polynomial.C ((ev P).coeff 0) :=
    Polynomial.eq_C_of_derivative_eq_zero hD
  have hEval01 : (ev P).eval 0 = (ev P).eval 1 := by
    have h₀ : (ev P).eval 0 = (ev P).coeff 0 := by
      simpa only [Polynomial.eval_C] using congrArg (fun V : ℚ[X] => V.eval 0) hConst
    have h₁ : (ev P).eval 1 = (ev P).coeff 0 := by
      simpa only [Polynomial.eval_C] using congrArg (fun V : ℚ[X] => V.eval 1) hConst
    exact h₀.trans h₁.symm
  have hScalar (t : ℚ) :
      (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℚ :=
    RingHom.ext (fun _ => Polynomial.eval_C)
  have hLineEval (s : ℚ) : (ev P).eval s = MvPolynomial.eval (fun j => a j + b j * s) P := by
    change (Polynomial.evalRingHom s) (MvPolynomial.eval₂ Polynomial.C g P) = _
    rw [MvPolynomial.hom_eval₂, hScalar]
    simp only [g, map_add, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rfl
  have hA : (ev P).eval 0 = Q.eval t := by
    rw [hLineEval]
    change MvPolynomial.eval (fun j => a j + b j * 0) P =
      (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C
        (fun j => Polynomial.C (z j : ℚ) * Polynomial.X) P)
    rw [MvPolynomial.hom_eval₂, hScalar]
    simp only [a, mul_zero, add_zero, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    rfl
  have hB : (ev P).eval 1 = MvPolynomial.eval x P := by
    have hAssign : (fun j => a j + b j * 1) = x := by
      funext j
      change a j + (x j - a j) * 1 = x j
      ring
    rw [hLineEval, hAssign]
  have hCoordinate : MvPolynomial.eval x (c47Coordinate ell) = t := by
    simp only [c47Coordinate, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, t]
  have hCoe : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℚ :=
    RingHom.ext (fun q => MvPolynomial.eval_C q)
  change MvPolynomial.eval x (Q.eval₂ MvPolynomial.C (c47Coordinate ell)) = MvPolynomial.eval x P
  rw [Polynomial.hom_eval₂, hCoordinate, hCoe]
  change Q.eval t = MvPolynomial.eval x P
  exact hA.symm.trans (hEval01.trans hB)

theorem le_c47PolyGauss_iff (p : ℕ) [Fact p.Prime] (Q : ℚ[X]) (v : WithTop ℤ) :
    v ≤ c47PolyGauss p Q ↔ ∀ j, v ≤ c47Order p (Q.coeff j) := by
  unfold c47PolyGauss
  rw [Finset.le_inf_iff]
  refine ⟨fun h j => ?_, fun h j _ => h j⟩
  by_cases hj : j ∈ Q.support
  · exact h j hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    simpa only [c47Order, Rat.cast_zero, AddValuation.map_zero] using
      (le_top : v ≤ (⊤ : WithTop ℤ))

theorem le_c47MvGauss_iff (p : ℕ) [Fact p.Prime] {σ : Type*} (F : MvPolynomial σ ℚ) (v : WithTop ℤ) :
    v ≤ c47MvGauss p F ↔ ∀ a, v ≤ c47Order p (F.coeff a) := by
  simp only [c47MvGauss, GaussField.le_gv_iff, MvPolynomial.coeff_map, c47Order] <;> rfl

private theorem c47_le_of_integer_bounds {v w : WithTop ℤ}
    (h : ∀ e : ℤ, (e : WithTop ℤ) ≤ v → (e : WithTop ℤ) ≤ w) : v ≤ w := by
  cases v using WithTop.recTopCoe with
  | coe e => exact h e le_rfl
  | top =>
    cases w using WithTop.recTopCoe with
    | top => rfl
    | coe e =>
      have he : e + 1 ≤ e := WithTop.coe_le_coe.mp (h (e + 1) le_top)
      exact (not_le_of_gt (lt_add_one e) he).elim

theorem c47MvGauss_bind₁_le (p : ℕ) [Fact p.Prime] {σ τ : Type*}
    (F : MvPolynomial σ ℚ) (g : σ → MvPolynomial τ ℚ)
    (hg : ∀ i, CatalanCore.Content.GV p 0 (g i)) :
    c47MvGauss p F ≤ c47MvGauss p (MvPolynomial.bind₁ g F) := by
  apply c47_le_of_integer_bounds
  intro e he
  exact (GaussField.gv_comparison (p := p) e _).mp
    ((GaussField.gv_comparison (p := p) e F).mpr he |>.subst g hg)

private theorem c47_unique_gauss (p : ℕ) [Fact p.Prime] (Q : ℚ[X]) :
    c47MvGauss p ((MvPolynomial.uniqueAlgEquiv ℚ Unit).symm Q) = c47PolyGauss p Q := by
  apply le_antisymm
  · apply (le_c47PolyGauss_iff p Q _).2
    intro j
    have h := (le_c47MvGauss_iff p ((MvPolynomial.uniqueAlgEquiv ℚ Unit).symm Q) _).1 le_rfl
      (Finsupp.single () j)
    simpa only [MvPolynomial.coeff_uniqueAlgEquiv_symm, Finsupp.single_eq_same] using h
  · apply (le_c47MvGauss_iff p ((MvPolynomial.uniqueAlgEquiv ℚ Unit).symm Q) _).2
    intro a
    rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
    exact (le_c47PolyGauss_iff p Q _).1 le_rfl (a default)

private theorem c47_gauss_eq_of_integral_section {r : ℕ} (P : MvPolynomial (Fin r) ℚ)
    (ell z : Fin r → ℤ)
    (h : (MvPolynomial.eval₂ Polynomial.C (fun j => Polynomial.C (z j : ℚ) * Polynomial.X) P).eval₂
      MvPolynomial.C (c47Coordinate ell) = P)
    (p : ℕ) [Fact p.Prime] :
    c47PolyGauss p (MvPolynomial.eval₂ Polynomial.C
      (fun j => Polynomial.C (z j : ℚ) * Polynomial.X) P) = c47MvGauss p P := by
  let Q := MvPolynomial.eval₂ Polynomial.C (fun j => Polynomial.C (z j : ℚ) * Polynomial.X) P
  let e := MvPolynomial.uniqueAlgEquiv ℚ Unit
  let g (j : Fin r) := MvPolynomial.C (z j : ℚ) * MvPolynomial.X ()
  let u (_ : Unit) := c47Coordinate ell
  have hQ : e.symm Q = MvPolynomial.bind₁ g P := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    have hMap : (e.toRingHom.comp (MvPolynomial.bind₁ g).toRingHom) =
        MvPolynomial.eval₂Hom Polynomial.C (fun j => Polynomial.C (z j : ℚ) * Polynomial.X) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [e, MvPolynomial.bind₁_C_right, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C]
      · intro j
        simp [g, e, MvPolynomial.bind₁_X_right, MvPolynomial.uniqueAlgEquiv_apply,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] <;>
          exact map_intCast (MvPolynomial.eval₂Hom Polynomial.C (fun _ : Unit => Polynomial.X)) (z j)
    exact (congrArg (fun f : MvPolynomial (Fin r) ℚ →+* ℚ[X] => f P) hMap).symm
  have hBack : MvPolynomial.bind₁ u (e.symm Q) = P := by
    have hEval : MvPolynomial.eval₂ MvPolynomial.C (fun _ : Unit => c47Coordinate ell) (e.symm Q) =
        Q.eval₂ MvPolynomial.C (c47Coordinate ell) :=
      MvPolynomial.eval₂_const_uniqueAlgEquiv_symm
    change MvPolynomial.bind₁ u (e.symm Q) = _
    rw [MvPolynomial.bind₁, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, hEval]
    exact h
  have hG (j : Fin r) : CatalanCore.Content.GV p 0 (g j) := by
    simpa only [g, add_zero] using
      (CatalanCore.Content.GV.const_int (p := p) (σ := Unit) (z j)).mul
        (CatalanCore.Content.GV.var (p := p) ())
  have hU (j : Unit) : CatalanCore.Content.GV p 0 (u j) := by
    unfold u c47Coordinate
    exact CatalanCore.Content.GV.sum fun k _ => by
      simpa only [add_zero] using
        (CatalanCore.Content.GV.const_int (p := p) (σ := Fin r) (ell k)).mul
          (CatalanCore.Content.GV.var (p := p) k)
  change c47PolyGauss p Q = c47MvGauss p P
  rw [← c47_unique_gauss p Q]
  apply le_antisymm
  · have hBound := c47MvGauss_bind₁_le p (e.symm Q) u hU
    rwa [hBack] at hBound
  · have hBound := c47MvGauss_bind₁_le p P g hG
    rwa [← hQ] at hBound

private theorem c47_factor_gradient {r : ℕ} (F : MvPolynomial (Fin r) ℚ) (ell z : Fin r → ℤ)
    (hDot : ∑ j, ell j * z j = 1)
    (h : ∀ a : Fin r →₀ ℕ,
      (fun j => (MvPolynomial.pderiv j F).coeff a) ∈ Submodule.span ℚ {fun j => (ell j : ℚ)}) :
    ∃ H : MvPolynomial (Fin r) ℚ,
      ∀ j, MvPolynomial.pderiv j F = MvPolynomial.C (ell j : ℚ) * H := by
  have hPivot : ∃ j, ell j ≠ 0 := by
    by_contra hn
    have hAll (j : Fin r) : ell j = 0 := by
      by_contra hj
      exact hn ⟨j, hj⟩
    simp only [hAll, zero_mul, Finset.sum_const_zero] at hDot
    exact zero_ne_one hDot
  obtain ⟨k, hk⟩ := hPivot
  have hkQ : (ell k : ℚ) ≠ 0 := by exact_mod_cast hk
  refine ⟨MvPolynomial.C (ell k : ℚ)⁻¹ * MvPolynomial.pderiv k F, fun j => ?_⟩
  ext a
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (h a)
  have hCoeff (i : Fin r) : (MvPolynomial.pderiv i F).coeff a = t * (ell i : ℚ) :=
    (congrFun ht i).symm
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, hCoeff k, hCoeff j]
  field_simp [hkQ] <;> ring

/-- The common direction test returns the same exact rational member and
    Gauss value through one integral section at every prime. -/
theorem c47_point_realization (E : C47PointExpression P ι)
    (s : ι → ℕ) (Legal : ι → Prop) (N₀ : ℕ)
    (preferred : Option (Fin E.dimension → ℚ))
    (hAffine : ∀ j, (E.relation j).totalDegree ≤ 1)
    (hReduce : ∀ i, Legal i → N₀ ≤ s i →
      E.substitutedDenominator i ≠ 0 ∧ E.denominator i ≠ 0 ∧
      E.substitutedNumerator i * E.denominator i = E.numerator i * E.substitutedDenominator i)
    (hPolynomial : ∀ i, Legal i → N₀ ≤ s i →
      ∃ c : ℚ, c ≠ 0 ∧ E.denominator i = MvPolynomial.C c)
    (hRank : let S := c47GradientSpan E (fun i => Legal i ∧ N₀ ≤ s i)
      match preferred with
      | none => Module.finrank ℚ S = 1
      | some ell => ell ≠ 0 ∧ S ≤ Submodule.span ℚ {ell}) :
    Nonempty (C47PointRealization E (fun i => Legal i ∧ N₀ ≤ s i)) := by
  let OnTail := fun i => Legal i ∧ N₀ ≤ s i
  let S := c47GradientSpan E OnTail
  have hLine : ∃ v : Fin E.dimension → ℚ, v ≠ 0 ∧ S ≤ Submodule.span ℚ {v} := by
    cases preferred with
    | some v => exact ⟨v, hRank⟩
    | none =>
      have hDim : Module.finrank ℚ S = 1 := hRank
      have hNonzero : S ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hDim
        exact Nat.zero_ne_one hDim
      obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
      have hIncl : Submodule.span ℚ {v} ≤ S := (Submodule.span_singleton_le_iff_mem _ _).2 hv
      have hEq : Submodule.span ℚ {v} = S :=
        Submodule.eq_of_le_of_finrank_le hIncl (by rw [hDim, finrank_span_singleton hv₀])
      exact ⟨v, hv₀, hEq.ge⟩
  obtain ⟨v, hv, hS⟩ := hLine
  obtain ⟨ell, z, hDot, hSign, hEll⟩ := c47_primitive_direction v hv
  have hDirection : S ≤ Submodule.span ℚ {fun j => (ell j : ℚ)} :=
    hS.trans ((Submodule.span_singleton_le_iff_mem _ _).2 hEll)
  let Q (i : ι) := MvPolynomial.eval₂ Polynomial.C
    (fun j => Polynomial.C (z j : ℚ) * Polynomial.X) (c47Normalized E i)
  have hExact (i : ι) (hi : OnTail i) :
      c47Normalized E i * E.substitutedDenominator i = E.substitutedNumerator i := by
    obtain ⟨c, hc, hC⟩ := hPolynomial i hi.1 hi.2
    have hCross := (hReduce i hi.1 hi.2).2.2
    rw [hC] at hCross
    rw [c47Normalized, hC, MvPolynomial.constantCoeff_C, mul_assoc, ← hCross,
      mul_comm (E.substitutedNumerator i), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul]
  have hReembed (i : ι) (hi : OnTail i) :
      (Q i).eval₂ MvPolynomial.C (c47Coordinate ell) = c47Normalized E i := by
    obtain ⟨c, hc, hC⟩ := hPolynomial i hi.1 hi.2
    have hSpan (a : Fin E.dimension →₀ ℕ) :
        (fun j => (MvPolynomial.pderiv j (c47Normalized E i)).coeff a) ∈
          Submodule.span ℚ {fun j => (ell j : ℚ)} := by
      let w : Fin E.dimension → ℚ := fun j =>
        (E.denominator i * MvPolynomial.pderiv j (E.numerator i) -
          E.numerator i * MvPolynomial.pderiv j (E.denominator i)).coeff a
      have hw : w ∈ Submodule.span ℚ {fun j => (ell j : ℚ)} :=
        hDirection (Submodule.subset_span ⟨i, hi, a, rfl⟩)
      have hScale : (fun j => (MvPolynomial.pderiv j (c47Normalized E i)).coeff a) =
          (c⁻¹ * c⁻¹) • w := by
        funext j
        simp only [c47Normalized, hC, MvPolynomial.constantCoeff_C, MvPolynomial.pderiv_C_mul,
          MvPolynomial.coeff_C_mul, Pi.smul_apply, smul_eq_mul, w, MvPolynomial.pderiv_C,
          mul_zero, sub_zero]
        field_simp [hc] <;> ring
      rw [hScale]
      exact Submodule.smul_mem _ _ hw
    obtain ⟨H, hH⟩ := c47_factor_gradient (c47Normalized E i) ell z hDot hSpan
    exact c47_reembed_from_gradient _ H ell z hDot hH
  exact ⟨⟨ell, z, hDot, hSign, hDirection, hAffine, hExact, Q, fun _ _ => rfl, hReembed,
    fun i hi p _ => c47_gauss_eq_of_integral_section _ ell z (hReembed i hi) p⟩⟩

end CatalanCore.Uniform.Content.Generic.UR
