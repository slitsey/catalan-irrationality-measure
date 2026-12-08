module

public import CatalanCore.Uniform.Decay.Machine.Cert
public import CatalanCore.Uniform.Decay.Machine.Contour
public import CatalanCore.Uniform.Decay.Machine.EPPresent
public import CatalanCore.Decay.TheoremA
public import CatalanCore.Decay.WeakAsymp
public import CatalanCore.Decay.WeakGas
public import CatalanCore.Decay.Confluent.Machine
public import CatalanCore.Uniform.Decay.Class.CurveSignRealEnclosure
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Polynomial.PartialFractions
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # The equilibrium-problem record (EP) and the REP interface

The EP is plain data: numbers, rational functions, intervals, finite families. There is no sum type of
carriers and no family or class tag. `rh`, `affine` and the terminal tags are not in the EP (§1.1,
"Moved out"). `d` is derived, not stored. A design carries a list of `(EP, REP)` pairs (`RepPair`).

REP is a `Prop` about the PAIR (EP, polynomial family), never about the EP alone (Proposition 2.2). -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA
  CatalanCore.Decay.Confluent
 

/-! ## The record -/

/-- A rational function in the kernel variable (refinement, NOTES: coefficients in `ℚ`). -/
abbrev RatFun := RatFunc ℚ

/-- Evaluation of a rational function of the kernel variable at a complex point (a pole gives `0`). -/
noncomputable def RatFun.evalC (f : RatFun) (z : ℂ) : ℂ := RatFunc.eval (algebraMap ℚ ℂ) z f

/-- The variable of the problem. `quotient` is the map from the kernel variable to the base (Hankel)
variable (the identity when they agree); `reflections` generate the symmetry group acting on the kernel
variable; `conjugation` records the complex-conjugation symmetry. -/
structure KernelVariable where
  /-- The quotient map, stored as its presentation (`EPPresent`). -/
  quotientL : RatFunL
  /-- The reflections, stored as presentations. -/
  reflectionsL : List RatFunL
  conjugation : Bool

/-- The quotient map (the rational function of its presentation). -/
noncomputable def KernelVariable.quotient (kv : KernelVariable) : RatFun := kv.quotientL.toRatFun

/-- The reflections (the rational functions of their presentations). -/
noncomputable def KernelVariable.reflections (kv : KernelVariable) : List RatFun :=
  kv.reflectionsL.map RatFunL.toRatFun

/-- `log N_n = A n^d log n + B n^d + o(n^d)`. -/
structure Normaliser where
  A : ℚ
  B : ℝ

/-- The external field `V_k` of a species (or the atom field `a_k` of a coset): `V''` rational in the
kernel variable (log places and kink sizes are DERIVED, not stored), the strip rate `stripRate · π` of
the kernel (`stripRate · π · |Im z|`, signed), an additive constant and a linear coefficient. -/
structure EPField where
  /-- `V''`, stored as its presentation (`EPPresent`). -/
  VppL : RatFunL
  stripRate : ℚ
  const : ℂ
  linear : ℂ

/-- `V''` (the rational function of its presentation). -/
noncomputable def EPField.Vpp (f : EPField) : RatFun := f.VppL.toRatFun

/-- The numerator of a rational function, over `ℂ`. -/
noncomputable def RatFun.numC (f : RatFun) : Polynomial ℂ := (RatFunc.num f).map (algebraMap ℚ ℂ)

/-- The (monic) denominator of a rational function, over `ℂ`. -/
noncomputable def RatFun.denomC (f : RatFun) : Polynomial ℂ :=
  (RatFunc.denom f).map (algebraMap ℚ ℂ)

/-- The poles of a rational function in `ℂ`. -/
noncomputable def RatFun.poles (f : RatFun) : Finset ℂ := by
  classical exact f.denomC.roots.toFinset

/-- The multiplicity of a pole. -/
noncomputable def RatFun.mult (f : RatFun) (a : ℂ) : ℕ := by
  classical exact f.denomC.roots.count a

theorem RatFun.evalC_eq (f : RatFun) (z : ℂ) : f.evalC z = f.numC.eval z / f.denomC.eval z := by
  unfold RatFun.evalC RatFunc.eval RatFun.numC RatFun.denomC
  rw [Polynomial.eval_map, Polynomial.eval_map]

theorem RatFun.denomC_eq (f : RatFun) :
    f.denomC = ∏ a ∈ f.poles, (Polynomial.X - Polynomial.C a) ^ f.mult a := by
  classical
  have hm : f.denomC.Monic := (RatFunc.monic_denom f).map _
  have hcard : Multiset.card f.denomC.roots = f.denomC.natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  calc f.denomC = (f.denomC.roots.map fun a => Polynomial.X - Polynomial.C a).prod := h.symm
    _ = _ := by
      unfold RatFun.poles RatFun.mult
      convert Finset.prod_multiset_map_count f.denomC.roots
        (fun a => Polynomial.X - Polynomial.C a)

theorem pf_term_aux (w c E : ℂ) (n j : ℕ) (hj : j ≤ n) (hw : w ≠ 0) :
    c * w ^ j * E = c / w ^ (n - j) * (w ^ n * E) := by
  have h : w ^ n = w ^ (n - j) * w ^ j := (pow_sub_mul_pow w hj).symm
  rw [h]
  have : w ^ (n - j) ≠ 0 := pow_ne_zero _ hw
  field_simp

/-- Partial fractions over `ℂ`: a polynomial part and constants on the principal parts. -/
theorem RatFun.exists_pf (f : RatFun) :
    ∃ (q : Polynomial ℂ) (c : ℂ → ℕ → ℂ), ∀ z : ℂ, (∀ a ∈ f.poles, z ≠ a) →
      f.evalC z = q.eval z + ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
        c a j / (z - a) ^ (f.mult a - j) := by
  classical
  obtain ⟨q, r, hr, hf⟩ := Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (R := ℂ)
    f.numC (s := f.poles) (g := fun a => Polynomial.X - Polynomial.C a)
    (fun a _ => Polynomial.monic_X_sub_C a)
    (fun a _ b _ hab => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))) f.mult
  refine ⟨q, fun a j => if h : j < f.mult a then (r a ⟨j, h⟩).coeff 0 else 0, fun z hz => ?_⟩
  have hQ : f.denomC.eval z = ∏ a ∈ f.poles, (z - a) ^ f.mult a := by
    rw [f.denomC_eq, Polynomial.eval_prod]
    simp
  have hQ0 : f.denomC.eval z ≠ 0 := by
    rw [hQ]; exact Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (sub_ne_zero.mpr (hz a ha))
  rw [RatFun.evalC_eq, div_eq_iff hQ0]
  have hf' := congrArg (Polynomial.eval z) hf
  rw [hf', hQ]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [add_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a ha => ?_)
  rw [Finset.sum_mul, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  rw [dif_pos hj]
  simp only [Fin.eta]
  have hdeg : (r a j).degree < (Polynomial.X - Polynomial.C a).degree := hr a ha j
  rw [Polynomial.degree_X_sub_C] at hdeg
  have hrC : r a j = Polynomial.C ((r a j).coeff 0) :=
    Polynomial.eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp hdeg)
  have he : (r a j).eval z = (r a j).coeff 0 := by
    conv_lhs => rw [hrC]
    simp
  rw [he, ← Finset.mul_prod_erase f.poles (fun x => (z - x) ^ f.mult x) ha]
  exact pf_term_aux (z - a) _ _ (f.mult a) j hj.le (sub_ne_zero.mpr (hz a ha))

theorem conj_comp_algebraMap : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ :=
  RingHom.ext fun q => by simp [eq_ratCast]

theorem poly_eval_conj (p : Polynomial ℚ) (z : ℂ) :
    (p.map (algebraMap ℚ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((p.map (algebraMap ℚ ℂ)).eval z) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, conj_comp_algebraMap]

theorem poly_map_conj_eval (q : Polynomial ℂ) (z : ℂ) :
    (q.map (starRingEnd ℂ)).eval z = starRingEnd ℂ (q.eval (starRingEnd ℂ z)) := by
  rw [Polynomial.eval_map]
  have := Polynomial.hom_eval₂ q (RingHom.id ℂ) (starRingEnd ℂ) (starRingEnd ℂ z)
  rw [Complex.conj_conj] at this
  rw [RingHom.comp_id] at this
  exact this.symm

theorem RatFun.evalC_conj (f : RatFun) (z : ℂ) :
    f.evalC (starRingEnd ℂ z) = starRingEnd ℂ (f.evalC z) := by
  rw [RatFun.evalC_eq, RatFun.evalC_eq, map_div₀]
  unfold RatFun.numC RatFun.denomC
  rw [poly_eval_conj, poly_eval_conj]

theorem RatFun.mem_poles_iff (f : RatFun) (a : ℂ) : a ∈ f.poles ↔ f.denomC.IsRoot a := by
  classical
  have hm : f.denomC.Monic := (RatFunc.monic_denom f).map _
  unfold RatFun.poles
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hm.ne_zero]

theorem RatFun.conj_mem_poles (f : RatFun) {a : ℂ} (ha : a ∈ f.poles) :
    starRingEnd ℂ a ∈ f.poles := by
  rw [RatFun.mem_poles_iff] at ha ⊢
  unfold RatFun.denomC at ha ⊢
  rw [Polynomial.IsRoot.def, poly_eval_conj, (Polynomial.IsRoot.def.mp ha), map_zero]

theorem RatFun.mult_conj (f : RatFun) (a : ℂ) : f.mult (starRingEnd ℂ a) = f.mult a := by
  classical
  have hmap : f.denomC.map (starRingEnd ℂ) = f.denomC := by
    unfold RatFun.denomC
    rw [Polynomial.map_map, conj_comp_algebraMap]
  have h := Polynomial.eq_rootMultiplicity_map (p := f.denomC) (f := starRingEnd ℂ)
    (starRingEnd ℂ).injective a
  rw [hmap] at h
  unfold RatFun.mult
  rw [Polynomial.count_roots, Polynomial.count_roots]
  exact h.symm

/-- Partial fractions over `ℂ`, symmetric under conjugation: the principal-part coefficients at real
poles are real. -/
theorem RatFun.exists_pf_real (f : RatFun) :
    ∃ (q : Polynomial ℂ) (c : ℂ → ℕ → ℂ),
      (∀ z : ℂ, (∀ a ∈ f.poles, z ≠ a) →
        f.evalC z = q.eval z + ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
          c a j / (z - a) ^ (f.mult a - j)) ∧
      ∀ a ∈ f.poles, a.im = 0 → ∀ j, (c a j).im = 0 := by
  classical
  obtain ⟨q, c, hc⟩ := f.exists_pf
  set cj : ℂ →+* ℂ := starRingEnd ℂ with hcj
  refine ⟨(1 / 2 : ℂ) • (q + q.map cj), fun a j => (c a j + cj (c (cj a) j)) / 2, ?_, ?_⟩
  · intro z hz
    have hz' : ∀ a ∈ f.poles, cj z ≠ a := fun a ha h => by
      apply hz (cj a) (f.conj_mem_poles ha)
      rw [← h]; simp [hcj]
    have hA := hc z hz
    have hB0 := hc (cj z) hz'
    have hB : f.evalC z = cj (q.eval (cj z)) + ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
        cj (c a j) / (z - cj a) ^ (f.mult a - j) := by
      have := congrArg cj hB0
      rw [RatFun.evalC_conj, Complex.conj_conj] at this
      rw [this, map_add, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_div₀, map_pow, map_sub, hcj, Complex.conj_conj]
    have hB' : ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
        cj (c a j) / (z - cj a) ^ (f.mult a - j) =
        ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
          cj (c (cj a) j) / (z - a) ^ (f.mult a - j) := by
      refine Finset.sum_nbij' (fun a => cj a) (fun a => cj a)
        (fun a ha => f.conj_mem_poles ha) (fun a ha => f.conj_mem_poles ha)
        (fun a _ => by simp [hcj]) (fun a _ => by simp [hcj]) (fun a _ => ?_)
      rw [f.mult_conj a]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hcj]
    rw [hB'] at hB
    have e1 : ((1 / 2 : ℂ) • (q + q.map cj)).eval z = (q.eval z + cj (q.eval (cj z))) / 2 := by
      rw [Polynomial.eval_smul, Polynomial.eval_add, poly_map_conj_eval, smul_eq_mul]; ring
    have e2 : ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
        (c a j + cj (c (cj a) j)) / 2 / (z - a) ^ (f.mult a - j) =
        ((∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a), c a j / (z - a) ^ (f.mult a - j)) +
          ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
            cj (c (cj a) j) / (z - a) ^ (f.mult a - j)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]
    linear_combination (1 / 2 : ℂ) * hA + (1 / 2 : ℂ) * hB
  · intro a ha ha0 j
    have this : starRingEnd ℂ a = a := Complex.conj_eq_iff_im.mpr ha0
    simp [hcj, this, Complex.add_im, Complex.conj_im]

/-- The polynomial part of the partial-fraction decomposition (chosen, conjugation-symmetric). -/
noncomputable def RatFun.pfQ (f : RatFun) : Polynomial ℂ := Classical.choose f.exists_pf_real

/-- The principal-part coefficients (chosen): `pfC a j` multiplies `1 / (z - a) ^ (mult a - j)`. -/
noncomputable def RatFun.pfC (f : RatFun) : ℂ → ℕ → ℂ :=
  Classical.choose (Classical.choose_spec f.exists_pf_real)

theorem RatFun.pf_spec (f : RatFun) (z : ℂ) (hz : ∀ a ∈ f.poles, z ≠ a) :
    f.evalC z = f.pfQ.eval z + ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
      f.pfC a j / (z - a) ^ (f.mult a - j) :=
  (Classical.choose_spec (Classical.choose_spec f.exists_pf_real)).1 z hz

/-- The principal-part coefficients at real poles are real. -/
theorem RatFun.pfC_real (f : RatFun) : ∀ a ∈ f.poles, a.im = 0 → ∀ j, (f.pfC a j).im = 0 :=
  (Classical.choose_spec (Classical.choose_spec f.exists_pf_real)).2

/-- The double primitive of `w ^ (-m)`: `m = 1`: `w log w - w`; `m = 2`: `-log w`;
`m ≥ 3`: `w ^ (2 - m) / ((m - 1) (m - 2))` (principal logarithm). -/
noncomputable def Gterm (m : ℕ) (w : ℂ) : ℂ :=
  if m = 1 then w * Complex.log w - w else if m = 2 then -Complex.log w
  else w ^ (2 - (m : ℤ)) / (((m : ℂ) - 1) * ((m : ℂ) - 2))

/-- The primitive of `w ^ (-m)`. -/
noncomputable def Gd (m : ℕ) (w : ℂ) : ℂ :=
  if m = 1 then Complex.log w else if m = 2 then -w⁻¹ else -(w ^ (1 - (m : ℤ))) / ((m : ℂ) - 1)

theorem Gterm_hasDerivAt (m : ℕ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (Gterm m) (Gd m w) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hlog : HasDerivAt Complex.log w⁻¹ w := (Complex.hasStrictDerivAt_log hw).hasDerivAt
  by_cases h1 : m = 1
  · have e : Gterm m = fun x => x * Complex.log x - x := by funext x; simp [Gterm, h1]
    have e' : Gd m w = Complex.log w := by simp [Gd, h1]
    rw [e, e']
    have := ((hasDerivAt_id w).mul hlog).sub (hasDerivAt_id w)
    exact this.congr_deriv (by simp [mul_inv_cancel₀ hw0])
  by_cases h2 : m = 2
  · have e : Gterm m = fun x => -Complex.log x := by funext x; simp [Gterm, h1, h2]
    have e' : Gd m w = -w⁻¹ := by simp [Gd, h2]
    rw [e, e']
    exact hlog.neg
  · have h1' : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
    have h2' : (m : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
    have e : Gterm m = fun x => x ^ (2 - (m : ℤ)) / (((m : ℂ) - 1) * ((m : ℂ) - 2)) := by
      funext x; simp [Gterm, h1, h2]
    have e' : Gd m w = -(w ^ (1 - (m : ℤ))) / ((m : ℂ) - 1) := by simp [Gd, h1, h2]
    rw [e, e']
    refine ((hasDerivAt_zpow (2 - (m : ℤ)) w (Or.inl hw0)).div_const _).congr_deriv ?_
    have e1 : (2 - (m : ℤ) - 1) = 1 - (m : ℤ) := by ring
    rw [e1]
    push_cast
    field_simp
    ring

theorem Gd_hasDerivAt (m : ℕ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (Gd m) (w ^ (-(m : ℤ))) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hlog : HasDerivAt Complex.log w⁻¹ w := (Complex.hasStrictDerivAt_log hw).hasDerivAt
  by_cases h1 : m = 1
  · have e : Gd m = Complex.log := by funext x; simp [Gd, h1]
    rw [e]
    subst h1
    simpa [zpow_neg] using hlog
  by_cases h2 : m = 2
  · have e : Gd m = fun x => -x⁻¹ := by funext x; simp [Gd, h1, h2]
    rw [e]
    subst h2
    refine (hasDerivAt_inv hw0).neg.congr_deriv ?_
    simp [zpow_neg]
  · have h1' : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
    have e : Gd m = fun x => -(x ^ (1 - (m : ℤ))) / ((m : ℂ) - 1) := by
      funext x; simp [Gd, h1, h2]
    rw [e]
    refine ((hasDerivAt_zpow (1 - (m : ℤ)) w (Or.inl hw0)).neg.div_const _).congr_deriv ?_
    have e1 : (1 - (m : ℤ) - 1) = -(m : ℤ) := by ring
    rw [e1]
    push_cast
    field_simp
    ring

/-- The polynomial part of the double primitive. -/
noncomputable def polyDP (q : Polynomial ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * z ^ (k + 2) / (((k : ℂ) + 1) * ((k : ℂ) + 2))

/-- The polynomial part of the primitive. -/
noncomputable def polyD1 (q : Polynomial ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * z ^ (k + 1) / ((k : ℂ) + 1)

theorem polyDP_hasDerivAt (q : Polynomial ℂ) (z : ℂ) : HasDerivAt (polyDP q) (polyD1 q z) z := by
  unfold polyDP polyD1
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  refine (((hasDerivAt_pow (k + 2) z).const_mul (q.coeff k)).div_const _).congr_deriv ?_
  have e : k + 2 - 1 = k + 1 := by omega
  rw [e]
  push_cast
  field_simp

theorem polyD1_hasDerivAt (q : Polynomial ℂ) (z : ℂ) : HasDerivAt (polyD1 q) (q.eval z) z := by
  unfold polyD1
  rw [Polynomial.eval_eq_sum_range]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  refine (((hasDerivAt_pow (k + 1) z).const_mul (q.coeff k)).div_const _).congr_deriv ?_
  have e : k + 1 - 1 = k := by omega
  rw [e]
  push_cast
  field_simp

/-- The canonical double primitive of a rational function: term by term on the partial-fraction
decomposition over `ℂ` (`x^k ↦ x^{k+2}/((k+1)(k+2))`, `(x-a)^{-m} ↦ ...` for `m ≥ 3`, `-log(x-a)` for
`m = 2`, `(x-a)log(x-a) - (x-a)` for `m = 1`, principal logarithms). The decomposition is the one of
`RatFun.exists_pf` (unique, with the principal parts of degree `< deg (X - a) = 1`). -/
noncomputable def RatFun.doublePrimitive (f : RatFun) (z : ℂ) : ℂ :=
  polyDP f.pfQ z + ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
    f.pfC a j * Gterm (f.mult a - j) (z - a)

/-- The first primitive. -/
noncomputable def RatFun.simplePrimitive (f : RatFun) (z : ℂ) : ℂ :=
  polyD1 f.pfQ z + ∑ a ∈ f.poles, ∑ j ∈ Finset.range (f.mult a),
    f.pfC a j * Gd (f.mult a - j) (z - a)

/-- The complement of the log cuts `a + (-∞, 0]` of the poles (principal logarithms). On it the
double primitive is holomorphic. -/
def RatFun.cutDomain (f : RatFun) : Set ℂ := {z | ∀ a ∈ f.poles, z - a ∈ Complex.slitPlane}

theorem RatFun.isOpen_cutDomain (f : RatFun) : IsOpen f.cutDomain := by
  have : f.cutDomain = ⋂ a ∈ f.poles, (fun z => z - a) ⁻¹' Complex.slitPlane := by
    ext z; simp [RatFun.cutDomain]
  rw [this]
  exact isOpen_biInter_finset fun a _ => Complex.isOpen_slitPlane.preimage (by fun_prop)

theorem RatFun.doublePrimitive_hasDerivAt (f : RatFun) {z : ℂ} (hz : z ∈ f.cutDomain) :
    HasDerivAt f.doublePrimitive (f.simplePrimitive z) z := by
  unfold RatFun.doublePrimitive RatFun.simplePrimitive
  refine (polyDP_hasDerivAt _ z).add (HasDerivAt.fun_sum fun a ha => HasDerivAt.fun_sum fun j _ => ?_)
  exact ((Gterm_hasDerivAt _ (hz a ha)).comp_sub_const z a).const_mul _

theorem RatFun.simplePrimitive_hasDerivAt (f : RatFun) {z : ℂ} (hz : z ∈ f.cutDomain) :
    HasDerivAt f.simplePrimitive (f.evalC z) z := by
  have hz0 : ∀ a ∈ f.poles, z ≠ a := fun a ha h =>
    Complex.slitPlane_ne_zero (hz a ha) (sub_eq_zero.mpr h)
  rw [f.pf_spec z hz0]
  unfold RatFun.simplePrimitive
  refine (polyD1_hasDerivAt _ z).add (HasDerivAt.fun_sum fun a ha => HasDerivAt.fun_sum fun j _ => ?_)
  refine (((Gd_hasDerivAt _ (hz a ha)).comp_sub_const z a).const_mul _).congr_deriv ?_
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- The second derivative of the double primitive is the rational function, off the log cuts. -/
theorem RatFun.doublePrimitive_deriv2 (f : RatFun) {z : ℂ} (hz : z ∈ f.cutDomain) :
    deriv (deriv f.doublePrimitive) z = f.evalC z := by
  have h1 : deriv f.doublePrimitive =ᶠ[nhds z] f.simplePrimitive :=
    Filter.eventuallyEq_of_mem (f.isOpen_cutDomain.mem_nhds hz) fun y hy =>
      (f.doublePrimitive_hasDerivAt hy).deriv
  rw [h1.deriv_eq]
  exact (f.simplePrimitive_hasDerivAt hz).deriv

/-- The real part of `Gterm` on the real line (no branch survives: only `log |t|`). -/
noncomputable def GtermRe (m : ℕ) (t : ℝ) : ℝ :=
  if m = 1 then t * Real.log |t| - t else if m = 2 then -Real.log |t|
  else t ^ (2 - (m : ℤ)) / (((m : ℝ) - 1) * ((m : ℝ) - 2))

theorem Gterm_re_real (m : ℕ) (t : ℝ) : (Gterm m (t : ℂ)).re = GtermRe m t := by
  unfold Gterm GtermRe
  split_ifs with h1 h2
  · simp [Complex.log_re]
  · simp [Complex.log_re]
  · have : ((t : ℂ) ^ (2 - (m : ℤ)) / (((m : ℂ) - 1) * ((m : ℂ) - 2))) =
        ((t ^ (2 - (m : ℤ)) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]

theorem GtermRe_continuousOn (m : ℕ) : ContinuousOn (GtermRe m) {t : ℝ | t ≠ 0} := by
  unfold GtermRe
  by_cases h1 : m = 1
  · simp only [h1, ↓reduceIte]
    exact (continuousOn_id.mul (continuous_abs.continuousOn.log fun t ht => abs_ne_zero.mpr ht)).sub
      continuousOn_id
  by_cases h2 : m = 2
  · simp only [h1, h2, ↓reduceIte]
    exact (continuous_abs.continuousOn.log fun t ht => abs_ne_zero.mpr ht).neg
  · simp only [h1, h2, ↓reduceIte]
    exact (continuousOn_zpow₀ _).div_const _

/-- The real part of the double primitive has no branch on `ℝ` minus the poles, provided the
principal-part coefficients at real poles are real (`RatFun.pfC_real`: the chosen decomposition is
symmetrised under conjugation, which `f ∈ ℚ(x)` allows). -/
theorem RatFun.re_doublePrimitive_continuousOn (f : RatFun) :
    ContinuousOn (fun x : ℝ => (f.doublePrimitive (x : ℂ)).re)
      {x : ℝ | ∀ a ∈ f.poles, (x : ℂ) ≠ a} := by
  unfold RatFun.doublePrimitive
  simp only [Complex.add_re, Complex.re_sum]
  refine ContinuousOn.add ?_
    (continuousOn_finsetSum _ fun a ha => continuousOn_finsetSum _ fun j _ => ?_)
  · refine Continuous.continuousOn ?_
    unfold polyDP
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun k _ => by fun_prop)
  · by_cases ha0 : a.im = 0
    · have haR : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [ha0])
      have hc := f.pfC_real a ha ha0 j
      have hfun : ∀ x ∈ {x : ℝ | ∀ a ∈ f.poles, (x : ℂ) ≠ a},
          (f.pfC a j * Gterm (f.mult a - j) ((x : ℂ) - a)).re =
            (f.pfC a j).re * GtermRe (f.mult a - j) (x - a.re) := by
        intro x _
        have hx : (x : ℂ) - a = ((x - a.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [ha0]
        rw [Complex.mul_re, hc, zero_mul, sub_zero, hx, Gterm_re_real]
      refine ContinuousOn.congr ?_ hfun
      refine continuousOn_const.mul ?_
      refine (GtermRe_continuousOn _).comp (continuousOn_id.sub continuousOn_const) ?_
      intro x hx h
      apply hx a ha
      rw [haR]
      exact_mod_cast sub_eq_zero.mp h
    · refine Continuous.continuousOn (Complex.continuous_re.comp (continuous_const.mul ?_))
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have hs : (y : ℂ) - a ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using ha0))
      exact ContinuousAt.comp (f := fun y : ℝ => (y : ℂ) - a) (g := Gterm (f.mult a - j))
        (Gterm_hasDerivAt _ hs).continuousAt (by fun_prop)

/-- The potential `V(z) = ∬ V'' + const + linear · z + stripRate · π · |Im z|`. -/
noncomputable def EPField.potential (f : EPField) (z : ℂ) : ℂ :=
  f.Vpp.doublePrimitive z + f.const + f.linear * z + (f.stripRate : ℂ) * Real.pi * |z.im|

/-- An end of a real interval of the EP (DESIGN-TS4B-FEET A1): a rational number (the old case, every end of
every record on file but the three-state feet), or the real base point of place `i` of the chart's marking
(a foot, a crossing). The value of a `place` end is read through the resolver `pt : ℕ → ℝ`. -/
inductive Endpoint where
  | rational (q : ℚ)
  | place (i : ℕ)
  deriving DecidableEq

/-- The real value of an end under the resolver `pt`. -/
def Endpoint.val (pt : ℕ → ℝ) : Endpoint → ℝ
  | .rational q => (q : ℝ)
  | .place i => pt i

@[simp] theorem Endpoint.val_rational (pt : ℕ → ℝ) (q : ℚ) : (Endpoint.rational q).val pt = q := rfl

/-- The rational enclosure of an end: a rational end is its own enclosure, a `place` end reads the supplied
enclosures `enc` of the places. -/
def Endpoint.encl (enc : ℕ → Option CurveSign.RatInterval) : Endpoint → Option CurveSign.RatInterval
  | .rational q => some ⟨q, q⟩
  | .place i => enc i

/-- An end that has an enclosure when no place has one is a rational end (enclosures of places are supplied
by P2a). -/
theorem Endpoint.eq_rational_of_encl {e : Endpoint} {I : CurveSign.RatInterval}
    (h : e.encl (fun _ => none) = some I) : e = Endpoint.rational I.lo ∧ I.hi = I.lo := by
  cases e with
  | rational q => simp only [Endpoint.encl, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | place i => simp [Endpoint.encl] at h

/-- The resolved ends lie in their enclosures: every place `i` that has an enclosure `I` has `pt i ∈ I`
(DESIGN-TS4B-FEET A3). The hypothesis of every soundness theorem that reads a place end through `enc`. For
`enc = fun _ => none` (no place has an enclosure) it holds at every resolver (`Endpoint.enclSound_none`). -/
def Endpoint.EnclSound (enc : ℕ → Option CurveSign.RatInterval) (pt : ℕ → ℝ) : Prop :=
  ∀ i I, enc i = some I → I.Contains (pt i)

theorem Endpoint.enclSound_none (pt : ℕ → ℝ) : Endpoint.EnclSound (fun _ => none) pt := by
  intro i I h; simp at h

/-- The value of an end lies in its enclosure. -/
theorem Endpoint.contains_of_encl {enc : ℕ → Option CurveSign.RatInterval} {pt : ℕ → ℝ}
    (hE : Endpoint.EnclSound enc pt) {e : Endpoint} {I : CurveSign.RatInterval}
    (h : e.encl enc = some I) : I.Contains (e.val pt) := by
  cases e with
  | rational q =>
    simp only [Endpoint.encl, Option.some.injEq] at h
    subst h
    exact ⟨le_rfl, le_rfl⟩
  | place i => exact hE i I h

/-- One piece of a piecewise-constant density on a real interval. -/
structure DensityPiece where
  lo : Endpoint
  hi : Endpoint
  dens : ℚ

/-- A signed measure with piecewise-constant density (a frozen charge `ν_p`, or a capacity measure). -/
abbrev PiecewiseMeasure := List DensityPiece

/-- The logarithmic potential `U^ν(z) = ∫ log(1/|z - x|) dν(x)`. -/
noncomputable def PiecewiseMeasure.potential (ν : PiecewiseMeasure) (pt : ℕ → ℝ) (z : ℂ) : ℝ :=
  (ν.map fun p => (p.dens : ℝ) * ∫ x in (p.lo.val pt)..(p.hi.val pt), -Real.log ‖z - (x : ℂ)‖).sum

/-- The energy `I(ν) = ∬ log(1/|x - y|) dν dν`. -/
noncomputable def PiecewiseMeasure.energy (ν : PiecewiseMeasure) (pt : ℕ → ℝ) : ℝ :=
  (ν.map fun p => (ν.map fun q => (p.dens : ℝ) * q.dens *
    ∫ x in (p.lo.val pt)..(p.hi.val pt), ∫ y in (q.lo.val pt)..(q.hi.val pt), -Real.log |x - y|).sum).sum

/-- A vertex `(real end, rational imaginary part)` as a complex number, the real end read through `pt`. -/
def qc (pt : ℕ → ℝ) (p : Endpoint × ℚ) : ℂ := ⟨p.1.val pt, (p.2 : ℝ)⟩

/-- A polyline arc whose vertices have a real coordinate that is an `Endpoint` (a rational, or a place of
the chart) and a rational imaginary part (consecutive vertices joined by segments), plus an optional
ray `v + t d`, `t ≥ 0` (rational direction `d`), out of the first vertex (`startRay`) and out of the last vertex
(`endRay`) for an end at infinity. `bank` names the arc's bank in the species' `banks` (`0` = the main bank). -/
structure Arc where
  verts : List (Endpoint × ℚ)
  startRay : Option (ℚ × ℚ)
  endRay : Option (ℚ × ℚ)
  bank : ℕ := 0

/-- The segments of the polyline. -/
def Arc.segs (a : Arc) : List ((Endpoint × ℚ) × (Endpoint × ℚ)) := a.verts.zip a.verts.tail

/-- The rays of the arc, as (vertex, direction). -/
def Arc.rays (a : Arc) : List ((Endpoint × ℚ) × (ℚ × ℚ)) :=
  (match a.verts.head?, a.startRay with | some v, some d => [(v, d)] | _, _ => []) ++
  (match a.verts.getLast?, a.endRay with | some v, some d => [(v, d)] | _, _ => [])

/-- The point set of the arc. -/
def Arc.pts (a : Arc) (pt : ℕ → ℝ) : Set ℂ :=
  {z | (∃ v ∈ a.verts, z = qc pt v) ∨
    (∃ s ∈ a.segs, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = qc pt s.1 + (t : ℂ) * (qc pt s.2 - qc pt s.1)) ∨
    (∃ r ∈ a.rays, ∃ t : ℝ, 0 ≤ t ∧ z = qc pt r.1 + (t : ℂ) * qc pt (Endpoint.rational r.2.1, r.2.2))}

/-- The bounded part of the arc: its vertices and segments (the point set `pts` without the rays). The
clearance and boundedness checks cover this part by balls; the rays carry the tail clause
(`EP.tailCheckAt`, DESIGN-TS4B-FEET A7). -/
def Arc.finPts (a : Arc) (pt : ℕ → ℝ) : Set ℂ :=
  {z | (∃ v ∈ a.verts, z = qc pt v) ∨
    (∃ s ∈ a.segs, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = qc pt s.1 + (t : ℂ) * (qc pt s.2 - qc pt s.1))}

theorem Arc.finPts_subset_pts (a : Arc) (pt : ℕ → ℝ) : a.finPts pt ⊆ a.pts pt := by
  intro z hz
  rcases hz with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- An arc without rays has only its bounded part. -/
theorem Arc.pts_eq_finPts {a : Arc} (h : a.rays = []) (pt : ℕ → ℝ) : a.pts pt = a.finPts pt := by
  ext z
  constructor
  · rintro (h1 | h1 | ⟨r, hr, -⟩)
    · exact Or.inl h1
    · exact Or.inr h1
    · rw [h] at hr; simp at hr
  · exact fun hz => a.finPts_subset_pts pt hz

/-- Arc-length measure on a segment. -/
noncomputable def segMeasure (pt : ℕ → ℝ) (p q : Endpoint × ℚ) : Measure ℂ :=
  ENNReal.ofReal ‖qc pt q - qc pt p‖ •
    Measure.map (fun t : ℝ => qc pt p + (t : ℂ) * (qc pt q - qc pt p)) (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Arc-length measure on a ray. -/
noncomputable def rayMeasure (pt : ℕ → ℝ) (v : Endpoint × ℚ) (d : ℚ × ℚ) : Measure ℂ :=
  ENNReal.ofReal ‖qc pt (Endpoint.rational d.1, d.2)‖ •
    Measure.map (fun t : ℝ => qc pt v + (t : ℂ) * qc pt (Endpoint.rational d.1, d.2))
      (volume.restrict (Set.Ici (0 : ℝ)))

/-- Arc-length measure on the bounded part of the arc (its segments). -/
noncomputable def Arc.finMeasure (a : Arc) (pt : ℕ → ℝ) : Measure ℂ :=
  (a.segs.map fun s => segMeasure pt s.1 s.2).sum

/-- Arc-length measure on the rays of the arc. -/
noncomputable def Arc.rayPart (a : Arc) (pt : ℕ → ℝ) : Measure ℂ :=
  (a.rays.map fun r => rayMeasure pt r.1 r.2).sum

/-- Arc-length measure on the arc: the bounded part and the rays. -/
noncomputable def Arc.measure (a : Arc) (pt : ℕ → ℝ) : Measure ℂ :=
  a.finMeasure pt + a.rayPart pt

/-- Γ_k: a finite union of rectifiable arcs. -/
abbrev ContourClass := List Arc

/-- A lattice coset `(offset + step · ℤ)/n` on the union of the (bounded) real `support` intervals; `jetOrd` is
the jet order (confluent multiplicity `jetOrd + 1`; `0` = plain point); `fugacity` enters only through
its modulus; `atomField` is `a_k` on the sites. -/
structure Coset where
  offset : ℚ
  support : List (Endpoint × Endpoint)
  jetOrd : ℕ
  fugacity : ℂ
  atomField : EPField
  step : ℕ := 1

/-- A bank of a species: its strip rate exceeds the main bank's by `stripInc` (the field on an arc of the
bank is `V_k + δ_β`, `δ_β = stripInc · π · |Im z|`) and its capacity is `capacity` (`c_β`, stored here only). -/
structure Bank where
  stripInc : ℚ
  capacity : ℚ

structure Species where
  mass : ℚ
  /-- `N_k = n T_k + O(1)` (1) or `O(1)` (0). -/
  countOrd : Fin 2
  contour : Option ContourClass
  field : EPField
  contourJet : ℕ
  cosets : List Coset
  /-- The capacity measure (source of truth for the capacity). -/
  cap : Option PiecewiseMeasure
  /-- The banks; bank `0` is the main bank (strip increment `0`), so `[]` is the main bank alone. Each arc of
  the contour names its bank by index. -/
  banks : List Bank := []

/-- Probe atoms: per species, the real intervals `E_k` of lattice sites whose field is `a_k + ρ`
(atoms of the SAME species; each site used at most once). -/
abbrev ProbeData (nSp : ℕ) := Fin nSp → List (ℚ × ℚ)

/-- Decay data only: the target reals, the polydisc dimension, and the scale conversion (reported scale =
factor × n). Content constants (Λ, cRate, packets) are not EP data; Theorem C data is the type's
coefficient-bound package (the `T` of `decayBound_of_det_one_add`), not the EP. -/
structure Targets where
  constants : List ℝ
  polydisc : ℕ
  scaleConversion : ℚ

/-- The equilibrium-problem record. `species` and the plane families are indexed by `Fin`; the planes
carry no data of their own. -/
structure EP where
  kernel : KernelVariable
  normaliser : Normaliser
  nSp : ℕ
  nPl : ℕ
  species : Fin nSp → Species
  /-- `φ_pk` (default `id`), stored as presentations (`EPPresent`). -/
  mapsL : Fin nPl → Fin nSp → Option RatFunL
  /-- `c_pk`. -/
  charges : Fin nPl → Fin nSp → ℚ
  /-- `ν_p`: the frozen charge, a field datum with one home. -/
  frozen : Fin nPl → PiecewiseMeasure
  probe : Option (ProbeData nSp)
  targets : Targets

/-- `φ_pk` (the rational functions of the presentations). -/
noncomputable def EP.maps (ep : EP) (p : Fin ep.nPl) (k : Fin ep.nSp) : Option RatFun :=
  (ep.mapsL p k).map RatFunL.toRatFun

/-- The computed check that every rational datum of the EP is a checked presentation (`RatFunL.check`):
the kernel quotient and reflections, `V''` of every species field and every coset's atom field, every map. -/
def EP.presentedCheck (ep : EP) : Bool :=
  ep.kernel.quotientL.check && ep.kernel.reflectionsL.all RatFunL.check &&
    (List.finRange ep.nSp).all (fun k => (ep.species k).field.VppL.check &&
      (ep.species k).cosets.all fun cs => cs.atomField.VppL.check) &&
    (List.finRange ep.nPl).all fun p => (List.finRange ep.nSp).all fun k =>
      ((ep.mapsL p k).map RatFunL.check).getD true

/-- `d = 1` iff every species has `countOrd = 0` (one-index sum); otherwise `2`. Derived. -/
def EP.d (ep : EP) : ℕ := if ∀ k, (ep.species k).countOrd = 0 then 1 else 2

/-- The normaliser sequence, with `o(n^d)` absorbed into `A_n` of REP. -/
noncomputable def EP.normN (ep : EP) (n : ℕ) : ℝ :=
  Real.exp ((ep.normaliser.A : ℝ) * (n : ℝ) ^ ep.d * Real.log n + ep.normaliser.B * (n : ℝ) ^ ep.d)

/-- A rational bound on the modulus of the poles (Cauchy). -/
noncomputable def RatFun.poleBound (f : RatFun) : ℚ :=
  1 + ∑ i ∈ Finset.range (RatFunc.denom f).natDegree, |(RatFunc.denom f).coeff i|

theorem RatFun.norm_pole_lt (f : RatFun) {a : ℂ} (ha : a ∈ f.poles) : ‖a‖ < (f.poleBound : ℝ) := by
  classical
  have hm : f.denomC.Monic := (RatFunc.monic_denom f).map _
  have hroot : f.denomC.IsRoot a := by
    unfold RatFun.poles at ha
    exact (Polynomial.mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp ha)
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero hroot
  have h' : ‖a‖ < (Polynomial.cauchyBound f.denomC : ℝ) := by exact_mod_cast h
  refine h'.trans_le ?_
  unfold Polynomial.cauchyBound RatFun.poleBound
  have hdeg : f.denomC.natDegree = (RatFunc.denom f).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
  rw [hm.leadingCoeff, hdeg]
  have hsup : ((Finset.range (RatFunc.denom f).natDegree).sup fun i => ‖f.denomC.coeff i‖₊) ≤
      ∑ i ∈ Finset.range (RatFunc.denom f).natDegree, ‖f.denomC.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖f.denomC.coeff i‖₊)
      (fun _ _ => zero_le) hi
  have hc : ∀ i, ‖f.denomC.coeff i‖ = |(((RatFunc.denom f).coeff i : ℚ) : ℝ)| := fun i => by
    unfold RatFun.denomC
    rw [Polynomial.coeff_map, eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]
  simp only [nnnorm_one, div_one, one_mul]
  have h2 : (((Finset.range (RatFunc.denom f).natDegree).sup fun i => ‖f.denomC.coeff i‖₊ : NNReal) : ℝ) ≤
      ∑ i ∈ Finset.range (RatFunc.denom f).natDegree, |(((RatFunc.denom f).coeff i : ℚ) : ℝ)| := by
    refine (NNReal.coe_le_coe.mpr hsup).trans_eq ?_
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [coe_nnnorm, hc]
  push_cast
  linarith

theorem convex_gt_aux {B p q t : ℝ} (hp : B < p) (hq : B < q) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    B < p + t * (q - p) := by
  by_cases hle : t ≤ 1 / 2
  · nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_pos.2 hp).le, mul_nonneg h0 (sub_pos.2 hq).le]
  · push_neg at hle
    nlinarith [mul_nonneg (sub_nonneg.2 hle.le) (sub_pos.2 hq).le,
      mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hp).le]

/-- A vertex is far from every cut: right of `B`, or above `B`, or below `-B`. -/
def vertOK (B : ℚ) (v : ℚ × ℚ) : Bool :=
  decide (B < v.1) || decide (v.2 < -B) || decide (B < v.2)

/-- A segment lies in one of the three far half planes. -/
def segOK (B : ℚ) (p q : ℚ × ℚ) : Bool :=
  (decide (B < p.1) && decide (B < q.1)) || (decide (p.2 < -B) && decide (q.2 < -B)) ||
    (decide (B < p.2) && decide (B < q.2))

/-- A ray stays in one of the three far half planes. -/
def rayOK (B : ℚ) (v d : ℚ × ℚ) : Bool :=
  (decide (B < v.1) && decide (0 ≤ d.1)) || (decide (v.2 < -B) && decide (d.2 ≤ 0)) ||
    (decide (B < v.2) && decide (0 ≤ d.2))

/-- A vertex as a rational box (DESIGN-TS4B-FEET A3, A6): the centre `(mid, im)` and the radius `r`, half the
width of the enclosure of its real end, read from `Endpoint.encl enc`; `none` if the end has no enclosure.
For a rational end the radius is `0` and the centre is the vertex itself. -/
def Arc.vertQ (enc : ℕ → Option CurveSign.RatInterval) (v : Endpoint × ℚ) : Option ((ℚ × ℚ) × ℚ) :=
  (v.1.encl enc).map fun I => (((I.lo + I.hi) / 2, v.2), (I.hi - I.lo) / 2)

/-- The vertex lies in its box: within `r` of the centre in the real direction, and exactly on the rational
imaginary part. -/
theorem Arc.vertQ_sound {enc : ℕ → Option CurveSign.RatInterval} {pt : ℕ → ℝ}
    (hE : Endpoint.EnclSound enc pt) {v : Endpoint × ℚ} {u : (ℚ × ℚ) × ℚ}
    (h : Arc.vertQ enc v = some u) :
    |(qc pt v).re - (u.1.1 : ℝ)| ≤ (u.2 : ℝ) ∧ (qc pt v).im = (u.1.2 : ℝ) := by
  unfold Arc.vertQ at h
  cases hv : v.1.encl enc with
  | none => simp [hv] at h
  | some I =>
    rw [hv] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := Endpoint.contains_of_encl hE hv
    refine ⟨?_, rfl⟩
    show |v.1.val pt - (((I.lo + I.hi) / 2 : ℚ) : ℝ)| ≤ (((I.hi - I.lo) / 2 : ℚ) : ℝ)
    push_cast
    rw [abs_le]; constructor <;> linarith

/-- The lower corner of the box bounds the vertex from the left. -/
theorem Arc.vertQ_lo {enc : ℕ → Option CurveSign.RatInterval} {pt : ℕ → ℝ}
    (hE : Endpoint.EnclSound enc pt) {v : Endpoint × ℚ} {u : (ℚ × ℚ) × ℚ}
    (h : Arc.vertQ enc v = some u) :
    ((u.1.1 - u.2 : ℚ) : ℝ) ≤ (qc pt v).re ∧ (qc pt v).im = (u.1.2 : ℝ) := by
  obtain ⟨h1, h2⟩ := Arc.vertQ_sound hE h
  refine ⟨?_, h2⟩
  rw [abs_le] at h1
  push_cast
  linarith [h1.1]

/-- The finite computed check: every vertex, segment and ray of the arc is far from the disc of
radius `B`, in the sense above, reading each vertex through the lower corner of its box (`Arc.vertQ enc`; a
vertex with a `place` end that has no enclosure makes the check `false`). -/
def Arc.farFrom (enc : ℕ → Option CurveSign.RatInterval) (B : ℚ) (a : Arc) : Bool :=
  a.verts.all (fun v => (Arc.vertQ enc v).any fun u => vertOK B (u.1.1 - u.2, u.1.2)) &&
    a.segs.all (fun s => match Arc.vertQ enc s.1, Arc.vertQ enc s.2 with
      | some p, some q => segOK B (p.1.1 - p.2, p.1.2) (q.1.1 - q.2, q.1.2)
      | _, _ => false) &&
    a.rays.all (fun r => (Arc.vertQ enc r.1).any fun u => rayOK B (u.1.1 - u.2, u.1.2) r.2)

/-- A ray that passes `rayOK` from the lower corner of its vertex box stays in one of the three far half
planes. -/
theorem Arc.far_of_rayOK {enc : ℕ → Option CurveSign.RatInterval} {pt : ℕ → ℝ}
    (hE : Endpoint.EnclSound enc pt) {B : ℚ} {v : Endpoint × ℚ} {d : ℚ × ℚ} {u : (ℚ × ℚ) × ℚ}
    (hq : Arc.vertQ enc v = some u) (h : rayOK B (u.1.1 - u.2, u.1.2) d = true) {t : ℝ} (ht0 : 0 ≤ t) :
    (B : ℝ) < (qc pt v + (t : ℂ) * qc pt (Endpoint.rational d.1, d.2)).re ∨
      (qc pt v + (t : ℂ) * qc pt (Endpoint.rational d.1, d.2)).im < -(B : ℝ) ∨
      (B : ℝ) < (qc pt v + (t : ℂ) * qc pt (Endpoint.rational d.1, d.2)).im := by
  obtain ⟨hlo, him0⟩ := Arc.vertQ_lo hE hq
  simp only [rayOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hre : (qc pt v + (t : ℂ) * qc pt (Endpoint.rational d.1, d.2)).re =
      (qc pt v).re + t * (d.1 : ℝ) := by simp [qc]
  have him : (qc pt v + (t : ℂ) * qc pt (Endpoint.rational d.1, d.2)).im =
      (u.1.2 : ℝ) + t * (d.2 : ℝ) := by rw [← him0]; simp [qc]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · left; rw [hre]
    have h1' : (B : ℝ) < ((u.1.1 - u.2 : ℚ) : ℝ) := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ d.1 := by exact_mod_cast h2
    nlinarith [mul_nonneg ht0 h2']
  · right; left; rw [him]
    have h1' : (u.1.2 : ℝ) < -(B : ℝ) := by exact_mod_cast h1
    have h2' : (d.2 : ℝ) ≤ 0 := by exact_mod_cast h2
    nlinarith [mul_nonneg ht0 (neg_nonneg.2 h2')]
  · right; right; rw [him]
    have h1' : (B : ℝ) < (u.1.2 : ℝ) := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ d.2 := by exact_mod_cast h2
    nlinarith [mul_nonneg ht0 h2']

theorem Arc.far_of_farFrom {enc : ℕ → Option CurveSign.RatInterval} {B : ℚ} {a : Arc}
    (h : a.farFrom enc B = true) (pt : ℕ → ℝ) (hE : Endpoint.EnclSound enc pt) :
    ∀ z ∈ a.pts pt, (B : ℝ) < z.re ∨ z.im < -(B : ℝ) ∨ (B : ℝ) < z.im := by
  simp only [Arc.farFrom, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hv, hs⟩, hr⟩ := h
  intro z hz
  rcases hz with ⟨v, hvm, rfl⟩ | ⟨s, hsm, t, ht0, ht1, rfl⟩ | ⟨r, hrm, t, ht0, rfl⟩
  · have := hv v hvm
    cases hq : Arc.vertQ enc v with
    | none => simp [hq] at this
    | some w =>
      simp only [hq, Option.any_some] at this
      obtain ⟨hlo, him0⟩ := Arc.vertQ_lo hE hq
      simp only [vertOK, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h | h) | h
      · exact Or.inl (by
          have h' : (B : ℝ) < ((w.1.1 - w.2 : ℚ) : ℝ) := by exact_mod_cast h
          linarith)
      · exact Or.inr (Or.inl (by
          have h' : (w.1.2 : ℝ) < -(B : ℝ) := by exact_mod_cast h
          rw [him0]; exact h'))
      · exact Or.inr (Or.inr (by
          have h' : (B : ℝ) < (w.1.2 : ℝ) := by exact_mod_cast h
          rw [him0]; exact h'))
  · have := hs s hsm
    cases hp : Arc.vertQ enc s.1 with
    | none => simp [hp] at this
    | some p =>
    cases hq : Arc.vertQ enc s.2 with
    | none => simp [hp, hq] at this
    | some q =>
    simp only [hp, hq, segOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨hplo, hpim⟩ := Arc.vertQ_lo hE hp
    obtain ⟨hqlo, hqim⟩ := Arc.vertQ_lo hE hq
    have hre : (qc pt s.1 + (t : ℂ) * (qc pt s.2 - qc pt s.1)).re =
        (qc pt s.1).re + t * ((qc pt s.2).re - (qc pt s.1).re) := by simp
    have him : (qc pt s.1 + (t : ℂ) * (qc pt s.2 - qc pt s.1)).im =
        (p.1.2 : ℝ) + t * ((q.1.2 : ℝ) - p.1.2) := by rw [← hpim, ← hqim]; simp
    rcases this with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · left; rw [hre]
      have h1' : (B : ℝ) < ((p.1.1 - p.2 : ℚ) : ℝ) := by exact_mod_cast h1
      have h2' : (B : ℝ) < ((q.1.1 - q.2 : ℚ) : ℝ) := by exact_mod_cast h2
      exact convex_gt_aux (by linarith) (by linarith) ht0 ht1
    · right; left; rw [him]
      have := convex_gt_aux (B := (B : ℝ)) (p := -(p.1.2 : ℝ)) (q := -(q.1.2 : ℝ)) (t := t)
        (by have : (p.1.2 : ℝ) < -(B : ℝ) := by exact_mod_cast h1
            linarith)
        (by have : (q.1.2 : ℝ) < -(B : ℝ) := by exact_mod_cast h2
            linarith) ht0 ht1
      linarith
    · right; right; rw [him]
      exact convex_gt_aux (by exact_mod_cast h1) (by exact_mod_cast h2) ht0 ht1
  · have := hr r hrm
    cases hq : Arc.vertQ enc r.1 with
    | none => simp [hq] at this
    | some u =>
    simp only [hq, Option.any_some] at this
    exact Arc.far_of_rayOK hE hq this ht0

/-- A contour arc does not cross a log cut of its species' field (principal logarithms of the poles of
`V''`), so the real part of the potential is continuous along it. A finite computed check on the
polyline: every vertex, segment and ray lies in the right half plane `Re > B`, or above `B`, or below
`-B`, where `B` is the Cauchy bound of the denominator of `V''` (all poles have modulus `< B`, and the
cut of a pole `p` is the half line `p - [0, ∞)`). Sufficient, not necessary. -/
noncomputable def EPField.cutFree (f : EPField) (enc : ℕ → Option CurveSign.RatInterval) (a : Arc) : Bool :=
  a.farFrom enc f.Vpp.poleBound

/-- Soundness of `cutFree` (DF08): the real part of the potential is continuous on the arc. -/
theorem EPField.cutFree_sound (f : EPField) (enc : ℕ → Option CurveSign.RatInterval) (a : Arc)
    (h : f.cutFree enc a = true) (pt : ℕ → ℝ) (hE : Endpoint.EnclSound enc pt) :
    ContinuousOn (fun z => (f.potential z).re) (a.pts pt) := by
  have hU : ∀ z ∈ a.pts pt, z ∈ f.Vpp.cutDomain := by
    intro z hz p hp
    have hb := f.Vpp.norm_pole_lt hp
    have hre := Complex.abs_re_le_norm p
    have him := Complex.abs_im_le_norm p
    have far := Arc.far_of_farFrom h pt hE z hz
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.sub_re, Complex.sub_im]
    rcases far with h1 | h1 | h1
    · left; linarith [le_abs_self p.re]
    · right; intro hh; linarith [neg_abs_le p.im]
    · right; intro hh; linarith [le_abs_self p.im]
  unfold EPField.potential
  refine Complex.continuous_re.comp_continuousOn ?_
  have h1 : ContinuousOn f.Vpp.doublePrimitive (a.pts pt) := fun z hz =>
    (f.Vpp.doublePrimitive_hasDerivAt (hU z hz)).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun z : ℂ => (|z.im| : ℝ)) (a.pts pt) :=
    (continuous_abs.comp Complex.continuous_im).continuousOn
  exact ((h1.add continuousOn_const).add (continuousOn_const.mul continuousOn_id)).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h2))

/-! ## Frames: rational ends and ordered ends -/

/-- Every end of the EP is rational (the old case: no `place` end in a coset support, a capacity piece, a
frozen charge or a contour vertex). The gas of such an EP does not read the resolver (`EP.resolver_irrelevant`). -/
def EP.AllRational (ep : EP) : Prop :=
  (∀ k, ∀ cs ∈ (ep.species k).cosets, ∀ iv ∈ cs.support,
      (∃ q, iv.1 = Endpoint.rational q) ∧ ∃ q, iv.2 = Endpoint.rational q) ∧
  (∀ k, ∀ p ∈ ((ep.species k).cap.getD []), (∃ q, p.lo = Endpoint.rational q) ∧ ∃ q, p.hi = Endpoint.rational q) ∧
  (∀ l, ∀ p ∈ ep.frozen l, (∃ q, p.lo = Endpoint.rational q) ∧ ∃ q, p.hi = Endpoint.rational q) ∧
  (∀ k, ∀ a ∈ (ep.species k).contour.getD [], ∀ v ∈ a.verts, ∃ q, v.1 = Endpoint.rational q)

/-- The ends of the resolved frame `pt` are in order: every real interval of the EP (a coset support, a
capacity piece, a frozen block) one of whose ends is a `place` has its lower end at most its upper end. For
an EP with only rational ends the condition is empty: `FrameOK` is `True` there (`EP.frameOK_of_allRational`). -/
def EP.FrameOK (ep : EP) (pt : ℕ → ℝ) : Prop :=
  (∀ k, ∀ cs ∈ (ep.species k).cosets, ∀ iv ∈ cs.support,
      (∀ q₁ q₂, iv ≠ (Endpoint.rational q₁, Endpoint.rational q₂)) → iv.1.val pt ≤ iv.2.val pt) ∧
  (∀ k, ∀ p ∈ ((ep.species k).cap.getD []),
      (∀ q₁ q₂, (p.lo, p.hi) ≠ (Endpoint.rational q₁, Endpoint.rational q₂)) → p.lo.val pt ≤ p.hi.val pt) ∧
  (∀ l, ∀ p ∈ ep.frozen l,
      (∀ q₁ q₂, (p.lo, p.hi) ≠ (Endpoint.rational q₁, Endpoint.rational q₂)) → p.lo.val pt ≤ p.hi.val pt)

theorem EP.frameOK_of_allRational {ep : EP} (h : ep.AllRational) (pt : ℕ → ℝ) : ep.FrameOK pt := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨fun k cs hcs iv hiv hne => ?_, fun k p hp hne => ?_, fun l p hp hne => ?_⟩
  · obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := h1 k cs hcs iv hiv
    exact absurd (Prod.ext hq₁ hq₂) (hne q₁ q₂)
  · obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := h2 k p hp
    exact absurd (Prod.ext hq₁ hq₂) (hne q₁ q₂)
  · obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := h3 l p hp
    exact absurd (Prod.ext hq₁ hq₂) (hne q₁ q₂)

/-! ## The gas of an EP: sites, weights, partition function -/

/-- A particle position of a species: kernel point, coset index, jet slot. A continuum point has coset
index `0` and carries its bank in the jet slot (`0` = the main bank); a lattice site has jet slot `0`. -/
abbrev Site := ℂ × ℕ × ℕ

noncomputable def EP.image (ep : EP) (p : Fin ep.nPl) (k : Fin ep.nSp) (x : Site) : ℂ :=
  match ep.maps p k with
  | none => x.1
  | some f => f.evalC x.1

noncomputable def EP.chargeR (ep : EP) (p : Fin ep.nPl) (k : Fin ep.nSp) : ℝ := (ep.charges p k : ℝ)

/-- The continuum measure of species `k` on `Site` (zero if there is no contour): each arc carries its
arc-length measure at `(z, 0, bank)`. -/
noncomputable def EP.contMeasure (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) : Measure Site :=
  (((ep.species k).contour.getD []).map fun a =>
    Measure.map (fun z : ℂ => (z, 0, a.bank)) (a.measure pt)).sum

/-- The bounded part of the continuum measure of species `k` (the segments of every arc, on `Site`). -/
noncomputable def EP.finContMeasure (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) : Measure Site :=
  (((ep.species k).contour.getD []).map fun a =>
    Measure.map (fun z : ℂ => (z, 0, a.bank)) (a.finMeasure pt)).sum

/-- The ray part of the continuum measure of species `k` (the rays of every arc, on `Site`). -/
noncomputable def EP.rayContMeasure (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) : Measure Site :=
  (((ep.species k).contour.getD []).map fun a =>
    Measure.map (fun z : ℂ => (z, 0, a.bank)) (a.rayPart pt)).sum

/-- The continuum measure is its bounded part plus its rays. -/
theorem EP.contMeasure_eq (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) :
    ep.contMeasure pt k = ep.finContMeasure pt k + ep.rayContMeasure pt k := by
  unfold EP.contMeasure EP.finContMeasure EP.rayContMeasure
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Arc.measure]
  exact Measure.map_add _ _ (by fun_prop)

/-- `κ_β − κ_main` of bank `β` (`0` for the main bank `β = 0` and for an index outside the list). -/
def Species.stripInc (sp : Species) (β : ℕ) : ℚ :=
  if β = 0 then 0 else ((sp.banks[β]?.map Bank.stripInc).getD 0)

/-- `δ_β(z) = (κ_β − κ_main) π |Im z|` for the bank `β = x.2.2` of the site (`0` for the main bank and at
every real point, hence at every lattice site). -/
noncomputable def EP.bankField (ep : EP) (k : Fin ep.nSp) (x : Site) : ℝ :=
  ((ep.species k).stripInc x.2.2 : ℝ) * Real.pi * |x.1.im|

/-- `δ_β(z) = (κ_β − κ_main) π |Im z|` of bank `β` at the point `z` (the bank field of the site `(z, 0, β)`). -/
noncomputable def EP.bankDelta (ep : EP) (k : Fin ep.nSp) (β : ℕ) (z : ℂ) : ℝ :=
  ep.bankField k (z, 0, β)

/-- `Re V_k^tot(z) = Re V_k(z) + δ_β(z) + 2 Σ_p c_pk U^{ν_p}(φ_pk z)`, `β` the bank of the site. -/
noncomputable def EP.gasV (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) (x : Site) : ℝ :=
  ((ep.species k).field.potential x.1).re + ep.bankField k x +
    2 *∑ p, ep.chargeR p k * (ep.frozen p).potential pt (ep.image p k x)

open scoped Classical in
/-- `1[x ∈ E_k]`. -/
noncomputable def EP.probeInd (ep : EP) (k : Fin ep.nSp) (x : Site) : ℝ :=
  match ep.probe with
  | none => 0
  | some E => if x.1.im = 0 ∧ ∃ iv ∈ E k, (iv.1 : ℝ) ≤ x.1.re ∧ x.1.re ≤ (iv.2 : ℝ) then 1 else 0

/-- The atom field `a_c(x) + ρ · 1[x ∈ E_k]` (real part; the fugacity is separate). -/
noncomputable def EP.gasA (ep : EP) (ρ : ℝ) (k : Fin ep.nSp) (x : Site) : ℝ :=
  match (ep.species k).cosets[x.2.1]? with
  | none => 0
  | some cs => (cs.atomField.potential x.1).re + ρ * ep.probeInd k x

/-- The modulus of the fugacity of the coset of a site. -/
noncomputable def EP.fugMod (ep : EP) (k : Fin ep.nSp) (x : Site) : ℝ :=
  match (ep.species k).cosets[x.2.1]? with
  | none => 0
  | some cs => ‖cs.fugacity‖

/-- The lattice points of a coset at scale `n` (finitely many: the supports are bounded; none at `n = 0`,
where the spacing `1/n` is undefined: `WeakHypConf.atoms_card` needs `card ≤ C0 * 0`). -/
noncomputable def Coset.sites (cs : Coset) (pt : ℕ → ℝ) (n : ℕ) : Finset ℚ :=
  open Classical in
  let R : ℝ := (cs.support.map fun iv => max |iv.1.val pt| |iv.2.val pt|).foldr max 0
  let M : ℤ := ⌈(R + |(cs.offset : ℝ)|) * n⌉
  if n = 0 then ∅ else
  ((Finset.Icc (-M) M).image fun j : ℤ => (cs.offset + (cs.step : ℚ) * j) / n).filter fun x =>
    ∃ iv ∈ cs.support, iv.1.val pt ≤ (x : ℝ) ∧ (x : ℝ) ≤ iv.2.val pt

/-- The lattice sites of species `k` at scale `n` (one site per lattice point of each coset; the
coset index separates cosets). -/
noncomputable def EP.sites (ep : EP) (pt : ℕ → ℝ) (n : ℕ) (k : Fin ep.nSp) : Finset Site :=
  open Classical in
  (List.finRange (ep.species k).cosets.length).toFinset.biUnion fun c =>
    ((ep.species k).cosets.get c |>.sites pt n).image fun x : ℚ => (((x : ℝ) : ℂ), c.val, 0)

/-- The confluent sites: lattice sites of the cosets with jet order `1` (capacity two). -/
noncomputable def EP.confSites (ep : EP) (pt : ℕ → ℝ) (n : ℕ) (k : Fin ep.nSp) : Finset Site :=
  open Classical in
  ((List.finRange (ep.species k).cosets.length).toFinset.filter fun c =>
      ((ep.species k).cosets.get c).jetOrd = 1).biUnion fun c =>
    ((ep.species k).cosets.get c |>.sites pt n).image fun x : ℚ => (((x : ℝ) : ℂ), c.val, 0)

/-- Computed check: every coset has jet order at most `1` (plain or a confluent pair). -/
def EP.jetOK (ep : EP) : Bool :=
  decide (∀ k : Fin ep.nSp, ∀ cs ∈ (ep.species k).cosets, cs.jetOrd ≤ 1)

/-- `Z_n(ρ)` (EP-SPEC §2.1): the frozen-frozen constant `e^{-n² Σ_p I(ν_p)}` times the confluent gas
sum (`partitionZConf`, confluent pairs keyed by site identity; the contour is the parameter `Γ`, a list of arbitrary paths per species), with fugacity moduli on occupied
sites, the probe field `a + ρ 1_E`, the total field `V^tot` on the continuum, and the same-site
factor `ε = n^{-2/α}` (the one of `weak_duality_vector_confluent`; `α = 1` gives `n⁻²`). `N n k` is the
particle count. -/
noncomputable def EP.Z (ep : EP) (pt : ℕ → ℝ) (Γ : Fin ep.nSp → Contour) (N : ℕ → Fin ep.nSp → ℕ) (α : ℝ)
    (n : ℕ) (ρ : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) ^ 2 * ∑ p, (ep.frozen p).energy pt) *
    partitionZConf (((n : ℝ) ^ (2 / α))⁻¹) (fun k => (Γ k).measure) ep.image ep.chargeR
      (fun k x => Real.exp (-(n : ℝ) * ep.gasV pt k x))
      (fun k x => ep.fugMod k x * Real.exp (-(n : ℝ) * ep.gasA ρ k x)) (N n) (ep.sites pt n)
      (ep.confSites pt n)

/-! ## The resolver is irrelevant when every end is rational -/

theorem Endpoint.val_eq_of_rational {e : Endpoint} (h : ∃ q, e = Endpoint.rational q) (pt pt' : ℕ → ℝ) :
    e.val pt = e.val pt' := by
  obtain ⟨q, rfl⟩ := h; rfl

theorem Coset.sites_resolver_irrelevant {cs : Coset}
    (h : ∀ iv ∈ cs.support, (∃ q, iv.1 = Endpoint.rational q) ∧ ∃ q, iv.2 = Endpoint.rational q)
    (pt pt' : ℕ → ℝ) (n : ℕ) : cs.sites pt n = cs.sites pt' n := by
  have e1 : ∀ iv ∈ cs.support, iv.1.val pt = iv.1.val pt' ∧ iv.2.val pt = iv.2.val pt' := fun iv hiv =>
    ⟨Endpoint.val_eq_of_rational (h iv hiv).1 pt pt', Endpoint.val_eq_of_rational (h iv hiv).2 pt pt'⟩
  have hR : (cs.support.map fun iv => max |iv.1.val pt| |iv.2.val pt|) =
      (cs.support.map fun iv => max |iv.1.val pt'| |iv.2.val pt'|) :=
    List.map_congr_left fun iv hiv => by rw [(e1 iv hiv).1, (e1 iv hiv).2]
  unfold Coset.sites
  simp only [hR]
  split_ifs
  · rfl
  · refine Finset.filter_congr fun x _ => ?_
    constructor <;> rintro ⟨iv, hiv, h1, h2⟩ <;> refine ⟨iv, hiv, ?_, ?_⟩
    · rwa [← (e1 iv hiv).1]
    · rwa [← (e1 iv hiv).2]
    · rwa [(e1 iv hiv).1]
    · rwa [(e1 iv hiv).2]

theorem PiecewiseMeasure.potential_resolver_irrelevant {ν : PiecewiseMeasure}
    (h : ∀ p ∈ ν, (∃ q, p.lo = Endpoint.rational q) ∧ ∃ q, p.hi = Endpoint.rational q) (pt pt' : ℕ → ℝ) :
    ν.potential pt = ν.potential pt' := by
  funext z
  unfold PiecewiseMeasure.potential
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [Endpoint.val_eq_of_rational (h p hp).1 pt pt', Endpoint.val_eq_of_rational (h p hp).2 pt pt']

theorem PiecewiseMeasure.energy_resolver_irrelevant {ν : PiecewiseMeasure}
    (h : ∀ p ∈ ν, (∃ q, p.lo = Endpoint.rational q) ∧ ∃ q, p.hi = Endpoint.rational q) (pt pt' : ℕ → ℝ) :
    ν.energy pt = ν.energy pt' := by
  unfold PiecewiseMeasure.energy
  congr 1
  refine List.map_congr_left fun p hp => ?_
  congr 1
  refine List.map_congr_left fun q hq => ?_
  rw [Endpoint.val_eq_of_rational (h p hp).1 pt pt', Endpoint.val_eq_of_rational (h p hp).2 pt pt',
    Endpoint.val_eq_of_rational (h q hq).1 pt pt', Endpoint.val_eq_of_rational (h q hq).2 pt pt']

theorem Arc.mem_verts_of_mem_rays {a : Arc} {r : (Endpoint × ℚ) × (ℚ × ℚ)} (hr : r ∈ a.rays) :
    r.1 ∈ a.verts := by
  unfold Arc.rays at hr
  rcases List.mem_append.mp hr with h | h
  · rcases hv : a.verts.head? with _ | v <;> rcases hd : a.startRay with _ | d <;>
      simp only [hv, hd, List.not_mem_nil] at h
    have : r = (v, d) := List.mem_singleton.mp h
    subst this
    exact List.mem_of_mem_head? hv
  · rcases hv : a.verts.getLast? with _ | v <;> rcases hd : a.endRay with _ | d <;>
      simp only [hv, hd, List.not_mem_nil] at h
    have : r = (v, d) := List.mem_singleton.mp h
    subst this
    exact List.mem_of_getLast? hv

theorem Arc.measure_resolver_irrelevant {a : Arc} (h : ∀ v ∈ a.verts, ∃ q, v.1 = Endpoint.rational q)
    (pt pt' : ℕ → ℝ) : a.measure pt = a.measure pt' := by
  have hq : ∀ v ∈ a.verts, qc pt v = qc pt' v := fun v hv => by
    unfold qc; rw [Endpoint.val_eq_of_rational (h v hv) pt pt']
  unfold Arc.measure Arc.finMeasure Arc.rayPart
  congr 1
  · congr 1
    refine List.map_congr_left fun s hs => ?_
    have h1 : s.1 ∈ a.verts := (List.of_mem_zip hs).1
    have h2 : s.2 ∈ a.verts := List.mem_of_mem_tail (List.of_mem_zip hs).2
    unfold segMeasure
    rw [hq _ h1, hq _ h2]
  · congr 1
    refine List.map_congr_left fun r hr => ?_
    have h1 : r.1 ∈ a.verts := Arc.mem_verts_of_mem_rays hr
    unfold rayMeasure
    rw [hq _ h1]
    rfl

/-- **The resolver is irrelevant for an all-rational EP** (the old case, DESIGN-TS4B-FEET section E, P1): the
sites, the continuum measure and the partition function do not read `pt`. -/
theorem EP.resolver_irrelevant (ep : EP) (h : ep.AllRational) (pt pt' : ℕ → ℝ) :
    ep.sites pt = ep.sites pt' ∧ ep.contMeasure pt = ep.contMeasure pt' ∧
      ∀ Γ : Fin ep.nSp → Contour, ep.Z pt Γ = ep.Z pt' Γ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hco : ∀ k (c : Fin (ep.species k).cosets.length) n,
      ((ep.species k).cosets.get c).sites pt n = ((ep.species k).cosets.get c).sites pt' n :=
    fun k c n => Coset.sites_resolver_irrelevant (h1 k _ (List.get_mem _ _)) pt pt' n
  have hs : ep.sites pt = ep.sites pt' := by
    funext n k
    unfold EP.sites
    simp only [hco]
  have hc : ep.confSites pt = ep.confSites pt' := by
    funext n k
    unfold EP.confSites
    simp only [hco]
  have hm : ep.contMeasure pt = ep.contMeasure pt' := by
    funext k
    unfold EP.contMeasure
    congr 1
    refine List.map_congr_left fun a ha => ?_
    rw [Arc.measure_resolver_irrelevant (h4 k a ha) pt pt']
  have hP : ∀ l, (ep.frozen l).potential pt = (ep.frozen l).potential pt' := fun l =>
    PiecewiseMeasure.potential_resolver_irrelevant (h3 l) pt pt'
  have hV : ep.gasV pt = ep.gasV pt' := by
    funext k x
    unfold EP.gasV
    simp only [hP]
  have hE : ∀ p, (ep.frozen p).energy pt = (ep.frozen p).energy pt' := fun p =>
    PiecewiseMeasure.energy_resolver_irrelevant (h3 p) pt pt'
  refine ⟨hs, hm, fun Γ => ?_⟩
  funext N α n ρ
  unfold EP.Z
  rw [hs, hc, hV]
  simp only [hE]

/-- The fugacity factors cost at most `F ^ ΣN`. -/
theorem partitionZConf_atoms_le {κ P : Type} [Fintype κ] [DecidableEq κ] [Fintype P]
    {X : κ → Type} [∀ k, MeasurableSpace (X k)] (ε : ℝ) (hε : 0 ≤ ε) (m : ∀ k, Measure (X k))
    (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ) (W Wa g : ∀ k, X k → ℝ) (F : ℝ) (hF : 1 ≤ F)
    (hW : ∀ k x, 0 ≤ W k x) (hWa : ∀ k x, 0 ≤ Wa k x) (hg0 : ∀ k x, 0 ≤ g k x)
    (hgF : ∀ k x, g k x ≤ F) (N : κ → ℕ) (Λ Λc : ∀ k, Finset (X k)) :
    partitionZConf ε m φ c W (fun k x => g k x * Wa k x) N Λ Λc ≤
      F ^ (∑ k, N k) * partitionZConf ε m φ c W Wa N Λ Λc := by
  classical
  unfold partitionZConf
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  have hT' := Fintype.mem_piFinset.mp hT
  have hatoms : (∏ k, ∏ s ∈ T k, g k s.1 * Wa k s.1) ≤
      F ^ (∑ k, N k) * ∏ k, ∏ s ∈ T k, Wa k s.1 := by
    have e1 : ∀ k, ∏ s ∈ T k, g k s.1 * Wa k s.1 = (∏ s ∈ T k, g k s.1) * ∏ s ∈ T k, Wa k s.1 :=
      fun k => Finset.prod_mul_distrib
    simp_rw [e1]
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ =>
      Finset.prod_nonneg fun s _ => hWa k s.1)
    refine Finset.prod_le_prod₀ (fun k _ => Finset.prod_nonneg fun s _ => hg0 k s.1) fun k _ => ?_
    have hcard : (T k).card ≤ N k := (Finset.mem_filter.mp (hT' k)).2.1
    calc ∏ s ∈ T k, g k s.1 ≤ ∏ s ∈ T k, F :=
          Finset.prod_le_prod₀ (fun s _ => hg0 k s.1) fun s _ => hgF k s.1
      _ = F ^ (T k).card := Finset.prod_const _
      _ ≤ F ^ N k := pow_le_pow_right₀ hF hcard
  refine (mul_le_mul_of_nonneg_right hatoms ?_).trans_eq (mul_assoc _ _ _)
  exact integral_nonneg fun x => mul_nonneg
    (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => hW k _)
    (interactionConf_nonneg hε _ _ _)

/-- Comparison of `Z` with `partitionZConf`: the frozen constant times `F ^ ΣN` (`e^{O(n)}`). -/
theorem EP.Z_le_partitionZConf (ep : EP) (pt : ℕ → ℝ) (Γ : Fin ep.nSp → Contour) (N : ℕ → Fin ep.nSp → ℕ)
    (α ρ : ℝ) :
    ∃ F : ℝ, 0 < F ∧ ∀ n : ℕ, ep.Z pt Γ N α n ρ ≤
      Real.exp (-(n : ℝ) ^ 2 * ∑ p, (ep.frozen p).energy pt) * F ^ (∑ k, N n k) *
        partitionZConf (((n : ℝ) ^ (2 / α))⁻¹) (fun k => (Γ k).measure) ep.image ep.chargeR
          (fun k x => Real.exp (-(n : ℝ) * ep.gasV pt k x))
          (fun k x => Real.exp (-(n : ℝ) * ep.gasA ρ k x)) (N n) (ep.sites pt n) (ep.confSites pt n) := by
  classical
  set F : ℝ := 1 + ∑ k, ∑ i : Fin (ep.species k).cosets.length,
    ‖((ep.species k).cosets.get i).fugacity‖ with hFdef
  have hsum0 : 0 ≤ ∑ k, ∑ i : Fin (ep.species k).cosets.length,
      ‖((ep.species k).cosets.get i).fugacity‖ :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => norm_nonneg _
  have hF1 : 1 ≤ F := by linarith
  have hgF : ∀ k x, ep.fugMod k x ≤ F := by
    intro k x
    unfold EP.fugMod
    rcases hc : (ep.species k).cosets[x.2.1]? with _ | cs
    · simp only; linarith
    · simp only
      obtain ⟨hlt, hcs⟩ := List.getElem?_eq_some_iff.mp hc
      have h1 : ‖cs.fugacity‖ ≤ ∑ i : Fin (ep.species k).cosets.length,
          ‖((ep.species k).cosets.get i).fugacity‖ := by
        have := Finset.single_le_sum (f := fun i : Fin (ep.species k).cosets.length =>
          ‖((ep.species k).cosets.get i).fugacity‖) (fun i _ => norm_nonneg _)
          (Finset.mem_univ ⟨x.2.1, hlt⟩)
        simpa [hcs] using this
      have h2 : ∑ i : Fin (ep.species k).cosets.length,
          ‖((ep.species k).cosets.get i).fugacity‖ ≤ ∑ k, ∑ i : Fin (ep.species k).cosets.length,
          ‖((ep.species k).cosets.get i).fugacity‖ :=
        Finset.single_le_sum (f := fun k => ∑ i : Fin (ep.species k).cosets.length,
          ‖((ep.species k).cosets.get i).fugacity‖)
          (fun k _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_univ k)
      linarith
  have hg0 : ∀ k x, 0 ≤ ep.fugMod k x := by
    intro k x
    unfold EP.fugMod
    rcases (ep.species k).cosets[x.2.1]? with _ | cs
    · simp
    · exact norm_nonneg _
  refine ⟨F, by linarith, fun n => ?_⟩
  have := partitionZConf_atoms_le (((n : ℝ) ^ (2 / α))⁻¹)
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun k => (Γ k).measure) ep.image ep.chargeR
    (fun k x => Real.exp (-(n : ℝ) * ep.gasV pt k x))
    (fun k x => Real.exp (-(n : ℝ) * ep.gasA ρ k x)) ep.fugMod F hF1
    (fun k x => (Real.exp_pos _).le) (fun k x => (Real.exp_pos _).le) hg0 hgF (N n) (ep.sites pt n)
    (ep.confSites pt n)
  unfold EP.Z
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

/-! ## REP -/

/-- REP(EP, F): there are `κ_n` with `limsup κ_n ≤ κ` and `A_n` with `log A_n = o(n^d)` such that for all
`n` and every member of scale `n` on the complex disc of radius `exp (-ρ n)`:
`|F_n(u)| ≤ N_n e^{κ_n n^d} A_n Z_n(ρ)`, `Z_n` at the resolver `pt` of the places of the ends, on the contour `Γ`
(one list of arbitrary paths per species: the contour is a parameter, not the EP's polyline). A statement about the
PAIR (EP, `Fam`): Proposition 2.2. -/
def REP (ep : EP) (pt : ℕ → ℝ) (Γ : Fin ep.nSp → Contour) (N : ℕ → Fin ep.nSp → ℕ) (Fam : PolyFamily) (scale : Fam.ι → ℕ) (ρ κ α : ℝ) :
    Prop :=
  ∃ κn An : ℕ → ℝ, (∀ η > 0, ∀ᶠ n : ℕ in atTop, κn n ≤ κ + η) ∧
    (∀ η > 0, ∀ᶠ n : ℕ in atTop, An n ≤ Real.exp (η * (n : ℝ) ^ ep.d)) ∧ (∀ n, 0 ≤ An n) ∧
    ∀ (n : ℕ) (u : Fam.ι × ℂ),
      (Fam.Adm u.1 ∧ scale u.1 = n ∧ ‖u.2 - (Fam.const : ℂ)‖ ≤ Real.exp (-ρ * (n : ℝ))) →
        ‖((Fam.Q u.1).map (algebraMap ℚ ℂ)).eval u.2‖ ≤
          ep.normN n * Real.exp (κn n * (n : ℝ) ^ ep.d) * An n * ep.Z pt Γ N α n ρ

/-- A design supplies a finite list of pairs: an EP and a proof of its REP for the design's family.
Every REP_j gives an upper bound with rate `D_j`, so `max_j D_j` is valid. -/
structure RepPair (Fam : PolyFamily) (scale : Fam.ι → ℕ) (ρ : ℝ) where
  ep : EP
  count : ℕ → Fin ep.nSp → ℕ
  /-- The scale exponent `α` of the same-site factor `ε = n^{-2/α}`. -/
  α : ℝ
  /-- The particle-count densities `T_k` and the count closeness (REP obligation R1). -/
  T : Fin ep.nSp → ℝ
  CN : ℝ
  N_close : ∀ (n : ℕ) k, |(count n k : ℝ) - n * T k| ≤ CN
  κ : ℝ
  /-- The contours the type allows (the homotopy class of the curve's own paths: straight legs and free arcs). -/
  contourOK : (Fin ep.nSp → Contour) → Prop
  /-- REP for every frame `pt` (every resolution of the places of the ends) whose ends are in order
  (`EP.FrameOK`; `True` for an EP with only rational ends, where this is the old statement) and every contour
  the type allows. -/
  rep : ∀ (pt : ℕ → ℝ) (Γ : Fin ep.nSp → Contour), ep.FrameOK pt → contourOK Γ → REP ep pt Γ count Fam scale ρ κ α

/-- A measure with a strictly positive integrable function is σ-finite. -/
theorem sigmaFinite_of_pos_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hpos : ∀ x, 0 < f x) : SigmaFinite μ := by
  refine ⟨⟨⟨fun j => {x | 1 / ((j : ℝ) + 1) ≤ ‖f x‖}, fun _ => trivial, fun j => ?_, ?_⟩⟩⟩
  · exact hf.measure_norm_ge_lt_top (by positivity)
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (hpos x).ne')
    exact ⟨j, hj.le⟩

/-- Polynomial-in-`n` powers of a positive constant are eventually below `exp (η n²)`. -/
theorem pow_le_exp_quad_eventually {F : ℝ} (hF : 0 < F) {η a c : ℝ} (hη : 0 < η) (ha : 0 ≤ a)
    (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ a * n + c → F ^ m ≤ Real.exp (η * (n : ℝ) ^ 2) := by
  set L : ℝ := |Real.log F| with hLdef
  have hL : 0 ≤ L := abs_nonneg _
  refine (Filter.eventually_ge_atTop (⌈(a + c) * L / η⌉₊ + 1)).mono fun n hn m hm => ?_
  have hn' : ((⌈(a + c) * L / η⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have h1 := Nat.le_ceil ((a + c) * L / η)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) ⌈(a + c) * L / η⌉₊]
  have hn2 : (a + c) * L / η ≤ n := by linarith
  have hn3 : (a + c) * L ≤ η * n := by
    rw [div_le_iff₀ hη] at hn2; linarith
  rw [← Real.exp_log hF, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have e1 : (m : ℝ) * Real.log F ≤ (a * n + c) * L :=
    calc (m : ℝ) * Real.log F ≤ (m : ℝ) * L :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (a * n + c) * L := mul_le_mul_of_nonneg_right hm hL
  have e2 : (a * n + c) * L ≤ (a + c) * L * n := by
    nlinarith [mul_nonneg hc hL, mul_nonneg (mul_nonneg hc hL) (sub_nonneg.2 hn1)]
  have e3 : (a + c) * L * n ≤ η * n * n :=
    mul_le_mul_of_nonneg_right hn3 (by linarith)
  nlinarith

/-- **Proposition 2.1** (EP-level weak duality). With `d = 2`, no `n² log n` normaliser term, REP, and
the hypotheses (H1)-(H4), (C) of Theorem A for the gas of the EP (stated as `WeakHyp`), the family has
`DecayBound` of rate `D_ρ(σ, ℓ) - κ - B` on the disc of radius rate `ρ`, where `D_ρ = dualValue + Σ_p I(ν_p)`:
`Qval w ρm` is the energy of the trial `τ_p` of the species masses only (`WeakHyp.neutral`), the frozen
field enters the gas through `gasV`, and `Z` carries the constant `e^{-n² Σ I(ν_p)}` that `partitionZ`
does not. DF08 discharges it through
`decayBound_of_weak_duality`. -/
theorem decayBound_of_rep (ep : EP) (pt : ℕ → ℝ) (Γ : Fin ep.nSp → Contour) (N : ℕ → Fin ep.nSp → ℕ)
    (Fam : PolyFamily) (scale : Fam.ι → ℕ) (ρ κ α : ℝ) (hrep : REP ep pt Γ N Fam scale ρ κ α) (hd : ep.d = 2)
    (hA : ep.normaliser.A = 0) (_hjet : ep.jetOK = true)
    {J : Type} [Fintype J] (ρm : Fin ep.nPl → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρm p j)] (w : Fin ep.nPl → J → ℝ) {b A : ℝ}
    (T ℓ dd : Fin ep.nSp → ℝ) {CN C0 RΛ d0 : ℝ}
    (hyp : WeakHypConf (fun k => (Γ k).measure) ep.image ep.chargeR (ep.gasV pt) (ep.gasA ρ) ρm w b A α T ℓ dd N CN
      (fun n k => ep.sites pt n k) (fun n k => ep.confSites pt n k) (fun k => (Γ k).support) C0 RΛ d0) :
    DecayBound Fam scale 2 (dualValue T ℓ dd (Qval w ρm) + ∑ p, (ep.frozen p).energy pt - κ -
      ep.normaliser.B) ρ := by
  classical
  obtain ⟨F, hF, hZ⟩ := EP.Z_le_partitionZConf ep pt Γ N α ρ
  obtain ⟨κn, An, hκ, hA', hA0, hbound⟩ := hrep
  haveI : ∀ k, SigmaFinite ((Γ k).measure) := fun k => by
    obtain ⟨θ, -, hint⟩ := hyp.H3
    exact sigmaFinite_of_pos_integrable (hint k) fun x =>
      mul_pos (Real.exp_pos _) (Finset.prod_pos fun p _ =>
        Real.rpow_pos_of_pos (by linarith [norm_nonneg (ep.image p k x)]) _)
  set S : ℝ := ∑ p, (ep.frozen p).energy pt with hS
  set B : ℝ := ep.normaliser.B with hB
  have key := decayBound_of_weak_duality_confluent (X := fun _ => Site) (fun k => (Γ k).measure) ep.image
    ep.chargeR (ep.gasV pt) (ep.gasA ρ) ρm w T ℓ dd N (fun n k => ep.sites pt n k)
    (fun n k => ep.confSites pt n k) (fun k => (Γ k).support) hyp Fam scale ρ
    (fun n => κn n + B - S) (fun n => An n * F ^ (∑ k, N n k)) (κ + B - S)
    (fun η hη => (hκ η hη).mono fun n hn => by linarith)
    (fun η hη => ?_) (fun n => mul_nonneg (hA0 n) (pow_nonneg hF.le _)) ?_
  · have e : dualValue T ℓ dd (Qval w ρm) + S - κ - B =
        dualValue T ℓ dd (Qval w ρm) - (κ + B - S) := by ring
    rw [e]; exact key
  · -- growth of `A_n F^{ΣN}`
    have hη2 : 0 < η / 2 := by linarith
    have ha : 0 ≤ ∑ k, |T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    have hc : 0 ≤ (Fintype.card (Fin ep.nSp) : ℝ) * CN :=
      mul_nonneg (Nat.cast_nonneg _) hyp.CN_nonneg
    refine ((hA'  (η / 2) hη2).and (pow_le_exp_quad_eventually hF hη2 ha hc)).mono
      fun n ⟨hn1, hn2⟩ => ?_
    rw [hd] at hn1
    have hm : ((∑ k, N n k : ℕ) : ℝ) ≤ (∑ k, |T k|) * n +
        (Fintype.card (Fin ep.nSp) : ℝ) * CN := by
      push_cast
      calc ∑ k, (N n k : ℝ) ≤ ∑ k, (|T k| * n + CN) := Finset.sum_le_sum fun k _ => by
            have h1 := (abs_le.mp (hyp.N_close n k)).2
            have h2 : (n : ℝ) * T k ≤ |T k| * n := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
            linarith
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp
    have h3 := hn2 _ hm
    calc An n * F ^ (∑ k, N n k) ≤ Real.exp (η / 2 * (n : ℝ) ^ 2) *
          Real.exp (η / 2 * (n : ℝ) ^ 2) :=
          mul_le_mul hn1 h3 (pow_nonneg hF.le _) (Real.exp_pos _).le
      _ = Real.exp (η * (n : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  · intro n u hu
    have hb := hbound n u hu
    have hz := hZ n
    unfold EP.normN at hb
    rw [hd, hA] at hb
    simp only [Rat.cast_zero, zero_mul, zero_add] at hb
    have hpz : 0 ≤ Real.exp (B * (n : ℝ) ^ 2) * Real.exp (κn n * (n : ℝ) ^ 2) * An n :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hA0 n)
    have e : Real.exp (B * (n : ℝ) ^ 2) * Real.exp (κn n * (n : ℝ) ^ 2) * An n *
        (Real.exp (-(n : ℝ) ^ 2 * S) * F ^ (∑ k, N n k) * partitionZConf (((n : ℝ) ^ (2 / α))⁻¹) (fun k => (Γ k).measure) ep.image
          ep.chargeR (fun k x => Real.exp (-(n : ℝ) * ep.gasV pt k x))
          (fun k x => Real.exp (-(n : ℝ) * ep.gasA ρ k x)) (N n) (ep.sites pt n) (ep.confSites pt n)) =
        Real.exp ((κn n + B - S) * (n : ℝ) ^ 2) * (An n * F ^ (∑ k, N n k)) *
          partitionZConf (((n : ℝ) ^ (2 / α))⁻¹) (fun k => (Γ k).measure) ep.image ep.chargeR
            (fun k x => Real.exp (-(n : ℝ) * ep.gasV pt k x))
            (fun k x => Real.exp (-(n : ℝ) * ep.gasA ρ k x)) (N n) (ep.sites pt n)
            (ep.confSites pt n) := by
      have : Real.exp ((κn n + B - S) * (n : ℝ) ^ 2) = Real.exp (B * (n : ℝ) ^ 2) *
          Real.exp (κn n * (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) ^ 2 * S) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [this]; ring
    exact hb.trans ((mul_le_mul_of_nonneg_left hz hpz).trans_eq e)


end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.decayBound_of_rep
#print axioms CatalanCore.Uniform.Decay.Machine.EP.Z_le_partitionZConf
#print axioms CatalanCore.Uniform.Decay.Machine.RatFun.doublePrimitive_deriv2
#print axioms CatalanCore.Uniform.Decay.Machine.EPField.cutFree_sound
#print axioms CatalanCore.Uniform.Decay.Machine.RatFun.re_doublePrimitive_continuousOn
