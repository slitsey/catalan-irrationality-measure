module

public import CatalanCore.Uniform.Decay.Class.ClassDCarrier
public import CatalanCore.Uniform.Decay.Class.ClassDNV
public import CatalanCore.Uniform.Content.Shape.Alt
public import CatalanCore.Uniform.Support.NV
public import CatalanCore.Uniform.NV.PoleSource

public section

/-! The native finite difference of a translated Class D pole table. -/

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Class.ClassDRationalDesign

open Filter Finset Polynomial
open CatalanCore.Uniform CatalanCore.Uniform.Content.Shape CatalanCore.Uniform.Support

variable (D : ClassDRationalDesign)

/-- The active pole list has been collected by offset and order. All orders
at one offset use the same translated head. -/
structure StepPoleCover : Prop where
  nonzero : ∀ j : Fin D.poleCount, (D.pole j).weight ≠ 0
  distinct : Function.Injective fun j : Fin D.poleCount => ((D.pole j).offset, (D.pole j).order)
  head_eq : ∀ j k : Fin D.poleCount, (D.pole j).offset = (D.pole k).offset →
    ∀ r : ℕ, (D.pole j).head r = (D.pole k).head r

private def stepOffsets : Finset ℚ := univ.image fun j : Fin D.poleCount => (D.pole j).offset

private def offsetTerms (s : ℚ) : Finset (Fin D.poleCount) :=
  univ.filter fun j => (D.pole j).offset = s

private def offsetOrder (s : ℚ) : ℕ := (D.offsetTerms s).sup fun j => (D.pole j).order

/-- Total degree counts maximal order once at each offset. -/
@[expose] def effectiveStepDegree : ℕ :=
  ∑ s ∈ (univ.image fun j : Fin D.poleCount => (D.pole j).offset),
    (univ.filter fun j : Fin D.poleCount => (D.pole j).offset = s).sup fun j => (D.pole j).order

private theorem effectiveStepDegree_eq : D.effectiveStepDegree = ∑ s ∈ D.stepOffsets, D.offsetOrder s := rfl

private theorem offset_mem (j : Fin D.poleCount) : (D.pole j).offset ∈ D.stepOffsets :=
  mem_image.mpr ⟨j, mem_univ _, rfl⟩

private theorem order_le_offsetOrder (j : Fin D.poleCount) :
    (D.pole j).order ≤ D.offsetOrder (D.pole j).offset := by
  unfold offsetOrder
  apply Finset.le_sup (f := fun i => (D.pole i).order)
  exact Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩

private theorem exists_top_term {s : ℚ} (hs : s ∈ D.stepOffsets) :
    ∃ j : Fin D.poleCount, (D.pole j).offset = s ∧ (D.pole j).order = D.offsetOrder s := by
  obtain ⟨i, _, hi⟩ := mem_image.mp hs
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (D.offsetTerms s)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩ (fun j => (D.pole j).order)
  exact ⟨j, (mem_filter.mp hj).2, he.symm⟩

private noncomputable def offsetHead (r : ℕ) (s : ℚ) : ℕ :=
  if hs : s ∈ D.stepOffsets then (D.pole (Classical.choose (D.exists_top_term hs))).head r else 0

private theorem offsetHead_eq (hD : D.StepPoleCover) (r : ℕ) (j : Fin D.poleCount) :
    D.offsetHead r (D.pole j).offset = (D.pole j).head r := by
  rw [offsetHead, dite_eq_left (D.offset_mem j)]
  exact hD.head_eq _ j (Classical.choose_spec (D.exists_top_term (D.offset_mem j))).1 r

private noncomputable def stepSite (r : ℕ) (s : ℚ) : ℚ := -((D.offsetHead r s : ℚ) + s)

private noncomputable def stepFactor (r : ℕ) (s : ℚ) : ℚ[X] := X - C (D.stepSite r s)

private noncomputable def stepDenominator (r : ℕ) : ℚ[X] :=
  ∏ s ∈ D.stepOffsets, D.stepFactor r s ^ D.offsetOrder s

private noncomputable def puncturedTerm (r : ℕ) (j : Fin D.poleCount) : ℚ[X] :=
  let s := (D.pole j).offset
  D.stepFactor r s ^ (D.offsetOrder s - (D.pole j).order) *
    ∏ t ∈ D.stepOffsets.erase s, D.stepFactor r t ^ D.offsetOrder t

private noncomputable def stepNumerator (r : ℕ) : ℚ[X] :=
  ∑ j : Fin D.poleCount, C (D.pole j).weight * D.puncturedTerm r j

private theorem stepFactor_monic (r : ℕ) (s : ℚ) : (D.stepFactor r s).Monic := monic_X_sub_C _

private theorem stepFactor_degree (r : ℕ) (s : ℚ) : (D.stepFactor r s).natDegree = 1 := natDegree_X_sub_C _

private theorem puncturedTerm_monic (r : ℕ) (j : Fin D.poleCount) : (D.puncturedTerm r j).Monic := by
  unfold puncturedTerm
  exact ((D.stepFactor_monic r _).pow _).mul
    (monic_prod_of_monic _ _ fun s _ => (D.stepFactor_monic r s).pow _)

private theorem denominator_factor (r : ℕ) (j : Fin D.poleCount) :
    D.stepDenominator r = D.stepFactor r (D.pole j).offset ^ (D.pole j).order * D.puncturedTerm r j := by
  classical
  unfold stepDenominator puncturedTerm
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (D.order_le_offsetOrder j)]
  exact (Finset.mul_prod_erase _ _ (D.offset_mem j)).symm

private theorem denominator_degree (r : ℕ) : (D.stepDenominator r).natDegree = D.effectiveStepDegree := by
  classical
  unfold stepDenominator
  rw [natDegree_prod_of_monic _ _ (fun s _ => (D.stepFactor_monic r s).pow _), D.effectiveStepDegree_eq]
  apply Finset.sum_congr rfl
  intro s _
  rw [natDegree_pow, D.stepFactor_degree, mul_one]

private theorem punctured_degree (r : ℕ) (j : Fin D.poleCount) :
    (D.puncturedTerm r j).natDegree = D.effectiveStepDegree - (D.pole j).order := by
  have h := D.denominator_degree r
  rw [D.denominator_factor r j,
    (((D.stepFactor_monic r _).pow _).natDegree_mul (D.puncturedTerm_monic r j)), natDegree_pow,
    D.stepFactor_degree, mul_one] at h
  omega

private theorem numerator_degree (hdeg : 2 ≤ D.effectiveStepDegree) (r : ℕ) :
    (D.stepNumerator r).natDegree ≤ D.effectiveStepDegree - 2 := by
  classical
  have hle : (D.stepNumerator r).natDegree ≤ D.effectiveStepDegree - 1 := by
    unfold stepNumerator
    apply natDegree_sum_le_of_forall_le
    intro j _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [D.punctured_degree]
    have := (D.pole j).order_pos
    omega
  have hz : (D.stepNumerator r).coeff (D.effectiveStepDegree - 1) = 0 := by
    unfold stepNumerator
    rw [finsetSum_coeff, ← D.pole_balance]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_C_mul]
    by_cases hj : (D.pole j).order = 1
    · rw [ite_eq_left hj, ← hj, ← D.punctured_degree r j, coeff_natDegree,
        (D.puncturedTerm_monic r j).leadingCoeff, mul_one]
    · rw [ite_eq_right hj, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [D.punctured_degree]
      have := (D.pole j).order_pos
      omega
  simpa only [Nat.sub_sub] using natDegree_le_pred hle hz

private theorem offset_pos {s : ℚ} (hs : s ∈ D.stepOffsets) : 0 < s := by
  obtain ⟨j, hj, _⟩ := D.exists_top_term hs
  rw [← hj]
  exact (D.pole j).offset_pos

private theorem offset_le_one {s : ℚ} (hs : s ∈ D.stepOffsets) : s ≤ 1 := by
  obtain ⟨j, hj, _⟩ := D.exists_top_term hs
  rw [← hj]
  exact (D.pole j).offset_le

private theorem stepFactor_eval (r : ℕ) (s a : ℚ) :
    (D.stepFactor r s).eval a = a + (D.offsetHead r s : ℚ) + s := by
  simp [stepFactor, stepSite]
  ring

private theorem factor_pos (r a : ℕ) {s : ℚ} (hs : s ∈ D.stepOffsets) :
    0 < (D.stepFactor r s).eval (a : ℚ) := by
  rw [D.stepFactor_eval]
  exact add_pos_of_nonneg_of_pos (by positivity) (D.offset_pos hs)

private theorem denominator_regular (r a : ℕ) : (D.stepDenominator r).eval (a : ℚ) ≠ 0 := by
  classical
  simp only [stepDenominator, eval_prod, eval_pow]
  exact Finset.prod_ne_zero_iff.mpr fun s hs => pow_ne_zero _ (D.factor_pos r a hs).ne'

private theorem denominator_eval_factor (r : ℕ) (j : Fin D.poleCount) (a : ℚ) :
    (D.stepDenominator r).eval a =
      (D.stepFactor r (D.pole j).offset).eval a ^ (D.pole j).order * (D.puncturedTerm r j).eval a := by
  rw [D.denominator_factor r j, eval_mul, eval_pow]

private theorem value_cleared (r a : ℕ) :
    (D.stepDenominator r).eval (a : ℚ) *
      (∑ j : Fin D.poleCount, (D.pole j).weight /
        (D.stepFactor r (D.pole j).offset).eval (a : ℚ) ^ (D.pole j).order) =
      (D.stepNumerator r).eval (a : ℚ) := by
  simp only [stepNumerator, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hx := (D.factor_pos r a (D.offset_mem j)).ne'
  rw [D.denominator_eval_factor r j]
  field_simp
  <;> ring

private theorem jet_cleared (r a : ℕ) :
    (D.stepDenominator r).derivative.eval (a : ℚ) *
      (∑ j : Fin D.poleCount, (D.pole j).weight /
        (D.stepFactor r (D.pole j).offset).eval (a : ℚ) ^ (D.pole j).order) -
    (D.stepDenominator r).eval (a : ℚ) *
      (∑ j : Fin D.poleCount, (D.pole j).order * (D.pole j).weight /
        (D.stepFactor r (D.pole j).offset).eval (a : ℚ) ^ ((D.pole j).order + 1)) =
      (D.stepNumerator r).derivative.eval (a : ℚ) := by
  classical
  simp only [stepNumerator, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let f := D.stepFactor r (D.pole j).offset
  let g := D.puncturedTerm r j
  let c := (D.pole j).weight
  let m := (D.pole j).order
  have hf : f.derivative = 1 := by simp [f, stepFactor]
  have hx : f.eval (a : ℚ) ≠ 0 := (D.factor_pos r a (D.offset_mem j)).ne'
  have hD : D.stepDenominator r = f ^ m * g := D.denominator_factor r j
  change (D.stepDenominator r).derivative.eval (a : ℚ) * (c / f.eval (a : ℚ) ^ m) -
    (D.stepDenominator r).eval (a : ℚ) * ((m : ℚ) * c / f.eval (a : ℚ) ^ (m + 1)) = _
  rw [hD]
  simp only [derivative_mul, derivative_pow, hf, mul_one, eval_add, eval_mul, eval_pow, eval_C]
  have hm : 0 < m := (D.pole j).order_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hk]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ]
  field_simp
  <;> ring

private theorem value_increment (hD : D.StepPoleCover) (r a : ℕ) :
    D.value r (a + 1) - D.value r a =
      ∑ j : Fin D.poleCount, (D.pole j).weight /
        (D.stepFactor r (D.pole j).offset).eval (a : ℚ) ^ (D.pole j).order := by
  rw [D.value_eq, D.value_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_range_succ, add_sub_cancel_left, ClassDPole.increment, D.stepFactor_eval,
    D.offsetHead_eq hD, Nat.cast_add]

private theorem diagonal_increment (hD : D.StepPoleCover) (r a : ℕ) :
    D.diagonal r (a + 1) - D.diagonal r a =
      ∑ j : Fin D.poleCount, (D.pole j).order * (D.pole j).weight /
        (D.stepFactor r (D.pole j).offset).eval (a : ℚ) ^ ((D.pole j).order + 1) := by
  rw [D.diagonal_eq, D.diagonal_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show a + 1 + (D.pole j).head r = a + (D.pole j).head r + 1 by omega,
    Finset.sum_range_succ, add_sub_cancel_left, ClassDPole.diagonalTerm, D.stepFactor_eval,
    D.offsetHead_eq hD, Nat.cast_add]

private theorem stepData (hD : D.StepPoleCover) (r : ℕ) (x : ℚ) :
    NV.StepData 1 (D.stepDenominator r) (D.stepNumerator r)
      (NV.onNaturals (D.value r)) (NV.onNaturals fun a => x - D.diagonal r a) := by
  constructor
  · intro a
    rw [← Nat.cast_add, NV.onNaturals_nat, NV.onNaturals_nat, D.value_increment hD]
    exact D.value_cleared r a
  · intro a
    simp only [← Nat.cast_add, NV.onNaturals_nat]
    rw [D.value_increment hD,
      show x - D.diagonal r (a + 1) - (x - D.diagonal r a) =
        -(D.diagonal r (a + 1) - D.diagonal r a) by ring,
      D.diagonal_increment hD, mul_neg, ← sub_eq_add_neg]
    exact D.jet_cleared r a

private theorem equal_site_mod_int (r : ℕ) {s t : ℚ} (hs : s ∈ D.stepOffsets) (ht : t ∈ D.stepOffsets)
    (k : ℤ) (h : D.stepSite r s + (k : ℚ) = D.stepSite r t) : s = t ∧ k = 0 := by
  have he : s - t = ((D.offsetHead r t : ℤ) - (D.offsetHead r s : ℤ) + k : ℤ) := by
    unfold stepSite at h
    push_cast
    linarith only [h]
  have hlow : (-1 : ℤ) < (D.offsetHead r t : ℤ) - (D.offsetHead r s : ℤ) + k := by
    exact_mod_cast (show (-1 : ℚ) < (((D.offsetHead r t : ℤ) - (D.offsetHead r s : ℤ) + k : ℤ) : ℚ) by
      rw [← he]
      linarith only [D.offset_pos hs, D.offset_le_one ht])
  have hhigh : (D.offsetHead r t : ℤ) - (D.offsetHead r s : ℤ) + k < 1 := by
    exact_mod_cast (show (((D.offsetHead r t : ℤ) - (D.offsetHead r s : ℤ) + k : ℤ) : ℚ) < 1 by
      rw [← he]
      linarith only [D.offset_pos ht, D.offset_le_one hs])
  have hz : (D.offsetHead r t : ℤ) - (D.offsetHead r s : ℤ) + k = 0 := by omega
  rw [hz, Int.cast_zero] at he
  have hst := sub_eq_zero.mp he
  subst t
  exact ⟨rfl, by omega⟩

private theorem site_factor_ne_zero (r : ℕ) {s t : ℚ} (hs : s ∈ D.stepOffsets) (ht : t ∈ D.stepOffsets)
    (hne : s ≠ t) : (D.stepFactor r t).eval (D.stepSite r s) ≠ 0 := by
  intro hz
  simp only [stepFactor, eval_sub, eval_X, eval_C] at hz
  have he : D.stepSite r s + (0 : ℤ) = D.stepSite r t := by simpa using sub_eq_zero.mp hz
  exact hne (D.equal_site_mod_int r hs ht 0 he).1

private theorem numerator_nonzero_at (hD : D.StepPoleCover) (r : ℕ) {s : ℚ} (hs : s ∈ D.stepOffsets) :
    (D.stepNumerator r).eval (D.stepSite r s) ≠ 0 := by
  classical
  obtain ⟨j, hj, htop⟩ := D.exists_top_term hs
  have hsEval : (D.stepFactor r s).eval (D.stepSite r s) = 0 := by simp [stepFactor]
  have hzero (i : Fin D.poleCount) (hne : i ≠ j) :
      (C (D.pole i).weight * D.puncturedTerm r i).eval (D.stepSite r s) = 0 := by
    simp only [puncturedTerm, eval_mul, eval_pow, eval_C, eval_prod]
    by_cases hi : (D.pole i).offset = s
    · have hlt : (D.pole i).order < D.offsetOrder s := by
        have hle := D.order_le_offsetOrder i
        rw [hi] at hle
        refine lt_of_le_of_ne hle fun he => hne (hD.distinct (Prod.ext (hi.trans hj.symm) (he.trans htop.symm)))
      rw [hi, hsEval, zero_pow (by omega : D.offsetOrder s - (D.pole i).order ≠ 0), zero_mul, mul_zero]
    · have hmem : s ∈ D.stepOffsets.erase (D.pole i).offset := mem_erase.mpr ⟨Ne.symm hi, hs⟩
      have hz : ∏ t ∈ D.stepOffsets.erase (D.pole i).offset,
          (D.stepFactor r t).eval (D.stepSite r s) ^ D.offsetOrder t = 0 := by
        apply Finset.prod_eq_zero hmem
        rw [hsEval, zero_pow (Nat.ne_of_gt (htop ▸ (D.pole j).order_pos))]
      rw [hz, mul_zero, mul_zero]
  rw [stepNumerator, eval_finsetSum, Finset.sum_eq_single j (fun i _ hi => hzero i hi) (by simp)]
  simp only [puncturedTerm, eval_mul, eval_C, eval_pow, eval_prod, hj, ← htop, Nat.sub_self,
    pow_zero, one_mul]
  apply mul_ne_zero (hD.nonzero j)
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  exact pow_ne_zero _ (D.site_factor_ne_zero r hs (mem_of_mem_erase ht) (Ne.symm (ne_of_mem_erase ht)))

private theorem denominator_off_orbit (r : ℕ) {s : ℚ} (hs : s ∈ D.stepOffsets) (k : ℤ) (hk : k ≠ 0) :
    (D.stepDenominator r).eval (D.stepSite r s + (k : ℚ)) ≠ 0 := by
  classical
  simp only [stepDenominator, eval_prod, eval_pow]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  apply pow_ne_zero
  intro hz
  simp only [stepFactor, eval_sub, eval_X, eval_C] at hz
  exact hk (D.equal_site_mod_int r hs ht k (sub_eq_zero.mp hz)).2

private theorem nonsummable (hD : D.StepPoleCover) (hdeg : 2 ≤ D.effectiveStepDegree) (r : ℕ) :
    NV.NonsummableStep 1 (D.stepDenominator r) (D.stepNumerator r) := by
  classical
  obtain ⟨s, hs⟩ : D.stepOffsets.Nonempty := by
    by_contra! h
    rw [D.effectiveStepDegree_eq, h, Finset.sum_empty] at hdeg
    omega
  obtain ⟨j, hj, htop⟩ := D.exists_top_term hs
  have hpole : (D.stepDenominator r).eval (D.stepSite r s) = 0 := by
    rw [D.denominator_eval_factor r j, hj]
    simp [stepFactor, zero_pow (Nat.ne_of_gt (D.pole j).order_pos)]
  have h : NV.IsolatedStepPole 1 (D.stepSite r s) (D.stepDenominator r) (D.stepNumerator r) :=
    { step_ne_zero := one_ne_zero
      pole := hpole
      residue := D.numerator_nonzero_at hD r hs
      forward := fun n => by
        have hn : ((n : ℤ) + 1) ≠ 0 := by omega
        simpa using D.denominator_off_orbit r hs ((n : ℤ) + 1) hn
      backward := fun n => by
        have hn : -((n : ℤ) + 1) ≠ 0 := by omega
        simpa [sub_eq_add_neg] using D.denominator_off_orbit r hs (-((n : ℤ) + 1)) hn }
  exact h.nonsummable

private theorem component_counts (c : ℚ) (hc : 0 < c) (hgeom : D.blocks = altGeom c hc)
    (heven : 2 ∣ D.stride) (r : ℕ) (hr : 0 < r) :
    (D.geometry r).C = range (D.stride * r) ∧
    NV.componentCount ((D.geometry r).C ∪ (D.geometry r).X' ∪ (D.geometry r).Y') 1 = 1 ∧
    NV.componentCount (D.geometry r).C 1 = 1 := by
  have hdvd : 2 ∣ D.stride * r := dvd_mul_of_dvd_left heven r
  have hp : 0 < D.stride * r := Nat.mul_pos D.stride_pos hr
  have hh := altGeom_hybShape c hc (Nat.mod_eq_zero_of_dvd hdvd)
  have hnodes := hybrid_nodes_eq ((altGeom c hc).geometry (D.stride * r)) (D.stride * r)
    hh.C_eq hh.xs_eq hh.ys_eq
  rw [D.geometry_eq, hgeom, hnodes, hh.C_eq]
  exact ⟨rfl, componentCount_range _ (by omega), componentCount_range _ hp⟩

/-- Shift one produces N02's nonvanishing witness on the actual alternating
family. The depth bound is half the total degree of the collected pole table. -/
noncomputable def lownerStep_of_rational (hD : D.StepPoleCover)
    (hdegree : 2 ≤ D.effectiveStepDegree) (c : ℚ) (hc : 0 < c)
    (hgeom : D.blocks = altGeom c hc) (heven : 2 ∣ D.stride)
    (hdepth : ∀ᶠ r : ℕ in atTop, D.effectiveStepDegree / 2 ≤ D.depth r) : D.toClassDDesign.LownerStep where
  shift := 1
  shift_pos := by decide
  numerator := D.stepNumerator
  denominator := D.stepDenominator
  denominator_degree r := by rw [D.denominator_degree]; exact hdegree
  balanced r := by rw [D.denominator_degree]; exact D.numerator_degree hdegree r
  regular := D.denominator_regular
  stepData := D.stepData hD
  nonsummable := D.nonsummable hD hdegree
  visible := by
    filter_upwards [eventually_ge_atTop (max 1 D.effectiveStepDegree)] with r hr
    have hr₀ : 0 < r := (le_max_left _ _).trans hr
    obtain ⟨hc', hall, _⟩ := D.component_counts c hc hgeom heven r hr₀
    change 1 ≤ (D.geometry r).C.card + (D.geometry r).k ∧ _
    rw [hall, hc', Finset.card_range, D.denominator_degree]
    have hscale : r ≤ D.stride * r := by
      simpa using Nat.mul_le_mul_right r D.stride_pos
    have hdeg := (le_max_right 1 D.effectiveStepDegree).trans hr
    omega
  depth_le := by
    filter_upwards [eventually_gt_atTop 0, hdepth] with r hr hdepth
    obtain ⟨_, htotal, hcommon⟩ := D.component_counts c hc hgeom heven r hr
    change ((D.stepDenominator r).natDegree +
      NV.componentCount ((D.geometry r).C ∪ (D.geometry r).X' ∪ (D.geometry r).Y') 1 +
      NV.componentCount (D.geometry r).C 1 - 2) / 2 ≤ D.depth r
    rw [D.denominator_degree, htotal, hcommon]
    omega

#print axioms lownerStep_of_rational

end CatalanCore.Uniform.Decay.Class.ClassDRationalDesign
