module

public import CatalanCore.Uniform.Decay.Class.CurveSignRealEnclosure
public import CatalanCore.Uniform.Decay.Class.CurveSignRealRoots
public import Mathlib.Data.List.SignVariations

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Polynomial Set
open scoped BigOperators Function

/-- One bracket where the endpoint signs force an interior real root. -/
structure RootSignBracket where
  lower : ℚ
  upper : ℚ
  lowerValue : RatInterval
  upperValue : RatInterval

def RootSignBracket.hasOppositeSigns (B : RootSignBracket) : Bool :=
  (B.lowerValue.strictPositive && B.upperValue.strictNegative) ||
    (B.lowerValue.strictNegative && B.upperValue.strictPositive)

theorem RootSignBracket.eval_mul_neg {p : Polynomial ℝ} {B : RootSignBracket}
    (checked : B.hasOppositeSigns = true)
    (lower : B.lowerValue.Contains (p.eval B.lower))
    (upper : B.upperValue.Contains (p.eval B.upper)) :
    p.eval (B.lower : ℝ) * p.eval (B.upper : ℝ) < 0 := by
  simp only [RootSignBracket.hasOppositeSigns, Bool.or_eq_true_iff, Bool.and_eq_true] at checked
  rcases checked with h | h
  · exact mul_neg_of_pos_of_neg (RatInterval.pos_of_strictPositive h.1 lower)
      (RatInterval.neg_of_strictNegative h.2 upper)
  · exact mul_neg_of_neg_of_pos (RatInterval.neg_of_strictNegative h.1 lower)
      (RatInterval.pos_of_strictPositive h.2 upper)

/-- The degree is bound to the actual polynomial. The bracket data contain only
rational endpoints and enclosures of its values at those points. -/
structure RealRootDegreeCert (n : ℕ) where
  upperDegree : ℕ
  nonzeroAt : ℚ
  nonzeroValue : RatInterval
  brackets : Fin n → RootSignBracket

/-- Count the forced roots and check the ordering of all named brackets. -/
def realRootDegreeCheck {n : ℕ} (C : RealRootDegreeCert n) : Bool :=
  C.nonzeroValue.excludesZero &&
    decide (C.upperDegree ≤ n) &&
    decide (∀ i, (C.brackets i).lower < (C.brackets i).upper ∧
      (C.brackets i).hasOppositeSigns = true) &&
    decide (∀ i j, i < j → (C.brackets i).upper ≤ (C.brackets j).lower)

/-- A checked degree budget gives an ordered list of exactly all the real roots.
At full degree exhaustion every listed root is simple. -/
theorem realRootDegreeCheck_sound {n : ℕ} {C : RealRootDegreeCert n} {p : Polynomial ℝ}
    (checked : realRootDegreeCheck C = true)
    (degree : p.natDegree ≤ C.upperDegree)
    (nonzero : C.nonzeroValue.Contains (p.eval C.nonzeroAt))
    (lower : ∀ i, (C.brackets i).lowerValue.Contains (p.eval (C.brackets i).lower))
    (upper : ∀ i, (C.brackets i).upperValue.Contains (p.eval (C.brackets i).upper)) :
    ∃ root : Fin n → ℝ, StrictMono root ∧
      (∀ i, (C.brackets i).lower < root i ∧ root i < (C.brackets i).upper) ∧
      (∀ x : ℝ, p.eval x = 0 ↔ ∃ i, x = root i) ∧
      (∀ i, p.rootMultiplicity (root i) = 1) := by
  classical
  simp only [realRootDegreeCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  rcases checked with ⟨⟨⟨hnz, hdegree⟩, hbrackets⟩, horder⟩
  have hp : p ≠ 0 := by
    intro he
    have hne := RatInterval.ne_zero_of_excludesZero hnz nonzero
    exact hne (by simp [he])
  let a : Fin n → ℝ := fun i ↦ (C.brackets i).lower
  let b : Fin n → ℝ := fun i ↦ (C.brackets i).upper
  have hab : ∀ i, a i < b i := fun i ↦ Rat.cast_lt.mpr (hbrackets i).1
  have hord : ∀ i j, i < j → b i ≤ a j := fun i j h ↦ Rat.cast_le.mpr (horder i j h)
  have hsep : Pairwise (Disjoint on fun i ↦ Ioo (a i) (b i)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge (hord i j h |>.trans hj.1.le)) hi.2
    · exact (not_lt_of_ge (hord j i h |>.trans hi.1.le)) hj.2
  obtain ⟨root, hloc, hinj, hroots⟩ :=
    realRootsIn_eq_of_brackets hp (s := univ) a b hab hsep
      (fun _ ↦ subset_univ _)
      (fun i ↦ RootSignBracket.eval_mul_neg (hbrackets i).2 (lower i) (upper i))
      ((realRootsIn_card_le_degree p univ).trans (degree.trans hdegree))
  have hfin : p.roots.toFinset = Finset.univ.image root := by
    simpa [realRootsIn] using hroots
  have hcard : p.roots.toFinset.card = n := by
    rw [hfin, Finset.card_image_of_injective _ hinj]
    simp
  have hupper : p.roots.card ≤ p.roots.toFinset.card := by
    rw [hcard]
    exact (Polynomial.card_roots' p).trans (degree.trans hdegree)
  have hnodup : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.1
    (le_antisymm (Multiset.toFinset_card_le _) hupper)
  refine ⟨root, fun i j hij ↦ (hloc i).2.trans_le ((hord i j hij).trans (hloc j).1.le),
    hloc, ?_, ?_⟩
  · intro x
    rw [← show x ∈ p.roots.toFinset ↔ p.eval x = 0 from
      Multiset.mem_toFinset.trans (Polynomial.mem_roots hp), hfin]
    simp [eq_comm]
  · intro i
    rw [← Polynomial.count_roots]
    apply Multiset.count_eq_one_of_mem hnodup
    apply Multiset.mem_toFinset.mp
    rw [hfin]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩


/-- Finite nonzero and positivity checks for the scale and positive residual
factors of an exact real polynomial factorization. -/
structure RealRootFactorCert (m : ℕ) where
  scale : RatInterval
  shifts : Fin m → RatInterval

def realRootFactorCheck {m : ℕ} (C : RealRootFactorCert m) : Bool :=
  C.scale.excludesZero && decide (∀ j, (C.shifts j).strictPositive = true)

/-- A certified positive residual leaves exactly the declared real roots, including
all repeated roots. This can exhaust the real roots even when complex roots remain. -/
theorem realRootFactorCheck_sound {m : ℕ} {C : RealRootFactorCert m} {p : Polynomial ℝ}
    (checked : realRootFactorCheck C = true) {c : ℝ} {roots : Multiset ℝ}
    {shift : Fin m → ℝ} {q : Fin m → Polynomial ℝ}
    (scale : C.scale.Contains c) (shifts : ∀ j, (C.shifts j).Contains (shift j))
    (factor : p = Polynomial.C c * (roots.map (fun x ↦ X - Polynomial.C x)).prod *
      ∏ j, (Polynomial.C (shift j) + (q j) ^ 2)) :
    p ≠ 0 ∧ p.roots = roots := by
  simp only [realRootFactorCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  have hc := RatInterval.ne_zero_of_excludesZero checked.1 scale
  have hshift : ∀ j, 0 < shift j :=
    fun j ↦ RatInterval.pos_of_strictPositive (checked.2 j) (shifts j)
  let linear := (roots.map (fun x ↦ X - Polynomial.C x)).prod
  let residual := ∏ j, (Polynomial.C (shift j) + (q j) ^ 2)
  have hlinear : linear ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨x, _, he⟩ := Multiset.mem_map.mp hz
    exact X_sub_C_ne_zero x he
  have hresidual (x : ℝ) : residual.eval x ≠ 0 := by
    intro hz
    have h := (eval_eq_zero_iff_of_factorization (p := residual) (c := 1) one_ne_zero
      (n := 0) Fin.elim0 shift q hshift (by simp [residual]) x).1 hz
    obtain ⟨i, _⟩ := h
    exact Fin.elim0 i
  have hnres : residual ≠ 0 := fun h ↦ hresidual 0 (by simp [h])
  have hresRoots : residual.roots = 0 :=
    (Polynomial.roots_eq_zero_iff_not_isRoot hnres).2 hresidual
  change p = Polynomial.C c * linear * residual at factor
  have hproduct : Polynomial.C c * linear * residual ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hlinear) hnres
  refine ⟨factor.symm ▸ hproduct, ?_⟩
  rw [factor, Polynomial.roots_mul hproduct, hresRoots, add_zero, Polynomial.roots_C_mul _ hc]
  exact Polynomial.roots_multiset_prod_X_sub_C roots



/-- Check every candidate retained on this bank. An absent enclosure is an exact
marking decision that the root belongs outside the bank. -/
def candidatePointCheck {n : ℕ} (enclosures : Fin n → Option RatInterval) : Bool :=
  decide (∀ i, (enclosures i).elim true RatInterval.excludesZero = true)

/-- The Boolean point filter rules out an actual derivative zero at each
retained algebraic candidate, at its exact isolated abscissa. -/
theorem candidatePointCheck_sound {n : ℕ} {enclosures : Fin n → Option RatInterval}
    (checked : candidatePointCheck enclosures = true) (root : Fin n → ℝ)
    (g : ℝ → ℝ) (s : Set ℝ)
    (binding : ∀ i, match enclosures i with
      | none => root i ∉ s
      | some I => I.Contains (g (root i))) :
    ∀ i, root i ∈ s → g (root i) ≠ 0 := by
  have he : ∀ i, (enclosures i).elim true RatInterval.excludesZero = true :=
    of_decide_eq_true checked
  intro i hi
  have hb := binding i
  have hc := he i
  cases h : enclosures i with
  | none =>
      rw [h] at hb
      exact False.elim (hb hi)
  | some I =>
      rw [h] at hb hc
      exact RatInterval.ne_zero_of_excludesZero hc hb



/-- Exact endpoint signs for a root-count test. A zero sign requires the exact
point enclosure [0, 0], including at a vanishing intermediate remainder. -/
def RatInterval.signCheck (I : RatInterval) : SignType → Bool
  | .neg => I.strictNegative
  | .zero => decide (I.lo = 0 ∧ I.hi = 0)
  | .pos => I.strictPositive

theorem RatInterval.signCheck_sound {I : RatInterval} {x : ℝ} {s : SignType}
    (checked : I.signCheck s = true) (hx : I.Contains x) : SignType.sign x = s := by
  cases s with
  | neg => exact (sign_eq_neg_one_iff).2 (RatInterval.neg_of_strictNegative checked hx)
  | zero =>
      have he : I.lo = 0 ∧ I.hi = 0 := of_decide_eq_true checked
      apply (sign_eq_zero_iff).2
      exact le_antisymm (by simpa [he.2] using hx.2) (by simpa [he.1] using hx.1)
  | pos => exact (sign_eq_one_iff).2 (RatInterval.pos_of_strictPositive checked hx)

/-- Combined Boolean test of the finite endpoint-sign receipt. Sign variations
are the ordinary zero-skipping variations already provided by Mathlib. -/
def realRootSignReceiptCheck {n : ℕ} (receipt : Fin n → RatInterval × SignType) : Bool :=
  decide (∀ i, (receipt i).1.signCheck (receipt i).2 = true)

theorem realRootSignReceiptCheck_sound {n : ℕ} {receipt : Fin n → RatInterval × SignType}
    (checked : realRootSignReceiptCheck receipt = true) (values : Fin n → ℝ)
    (binding : ∀ i, (receipt i).1.Contains (values i)) :
    (List.ofFn values).signVariations = (List.ofFn fun i ↦ (receipt i).2).signVariations := by
  have hs : ∀ i, (receipt i).1.signCheck (receipt i).2 = true := of_decide_eq_true checked
  have he : (SignType.sign ∘ values) = fun i ↦ (receipt i).2 := by
    funext i
    exact RatInterval.signCheck_sound (hs i) (binding i)
  rw [← List.signVariations_map_sign (List.ofFn values), List.map_ofFn, he]


end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.realRootDegreeCheck_sound
#print axioms CatalanCore.Uniform.Decay.CurveSign.realRootFactorCheck_sound
#print axioms CatalanCore.Uniform.Decay.CurveSign.candidatePointCheck_sound
#print axioms CatalanCore.Uniform.Decay.CurveSign.realRootSignReceiptCheck_sound
