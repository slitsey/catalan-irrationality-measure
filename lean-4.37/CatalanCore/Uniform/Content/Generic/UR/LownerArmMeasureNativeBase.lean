module

public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeC04
public import CatalanCore.Uniform.Content.Generic.UR.C47PointRealization
public import CatalanCore.Uniform.Content.Generic.MasterContentRow

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset Polynomial GaussField
open CatalanCore.Uniform CatalanCore.Uniform.Content.Generic.HOL

private noncomputable def armMemberFormal (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) : MvPolynomial Unit ℚ :=
  let F := armNativeFrame D M n deleted (0 : ℚ)
  (Matrix.of fun j k : Fin F.n =>
    MvPolynomial.C (F.lowner j k) +
      (if F.xs j = F.ys k then MvPolynomial.X () else 0)).det

/-- The native recentered arm pencil in one polynomial variable. -/
noncomputable def armMemberPolynomial (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) : ℚ[X] :=
  MvPolynomial.uniqueAlgEquiv ℚ Unit (armMemberFormal D M n deleted)

private theorem arm_member_formal_eval (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] (x : K) :
    MvPolynomial.aeval (fun _ : Unit => x) (armMemberFormal D M n deleted) =
      (armNativeFrame D M n deleted x).lowner.det := by
  let F := armNativeFrame D M n deleted (0 : ℚ)
  let G := armNativeFrame D M n deleted x
  let terms := armModeTermsAt D M n
  let ev : MvPolynomial Unit ℚ →ₐ[ℚ] K := MvPolynomial.aeval (fun _ => x)
  have hR (k : ℕ) : algebraMap ℚ K ((RatData.ofTerms terms).r (k : ℚ)) =
      (RatData.ofTerms terms).r (k : K) := by
    simp only [RatData.r, RatData.ofTerms, List.map_map, Polynomial.eval_zero, add_zero,
      map_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, map_mul, map_inv₀, map_pow, map_add, map_natCast, map_ratCast]
  have hDr (k : ℕ) : algebraMap ℚ K ((RatData.ofTerms terms).dr (k : ℚ)) =
      (RatData.ofTerms terms).dr (k : K) := by
    simp only [RatData.dr, RatData.ofTerms, List.map_map, Polynomial.derivative_zero,
      Polynomial.eval_zero, add_zero, map_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, map_mul, map_inv₀, map_pow, map_add, map_neg, map_natCast,
      map_ratCast]
  have hF (t : ℤ) : algebraMap ℚ K (F.f t) = G.f t := by
    simp only [F, G, armNativeFrame, frameOfCell, CauchyFrame.ofRat, RatData.f, map_sum]
    exact Finset.sum_congr rfl (fun k _ => hR k)
  have hD (t : ℤ) : algebraMap ℚ K (F.d t) + x = G.d t := by
    simp only [F, G, armNativeFrame, frameOfCell, CauchyFrame.ofRat, RatData.diag,
      RatData.dsum, mul_one, sub_zero, zero_sub, map_add, map_neg, map_ratCast, map_sum]
    rw [Finset.sum_congr rfl (fun k _ => hDr k)]
    ring
  change ev (armMemberFormal D M n deleted) = G.lowner.det
  unfold armMemberFormal
  rw [AlgHom.map_det]
  congr 1
  ext j k
  change ev (MvPolynomial.C (F.lowner j k) +
      (if F.xs j = F.ys k then MvPolynomial.X () else 0)) = G.lowner j k
  by_cases hs : F.xs j = F.ys k
  · have hs' : G.xs j = G.ys k := hs
    rw [ite_eq_left hs, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      F.lowner_apply_diag j k hs, G.lowner_apply_diag j k hs']
    exact hD (F.xs j)
  · have hs' : G.xs j ≠ G.ys k := hs
    rw [ite_eq_right hs, add_zero, MvPolynomial.aeval_C,
      F.lowner_apply_ne j k hs, G.lowner_apply_ne j k hs',
      map_mul, map_inv₀, map_sub, map_intCast, hF, hF]; rfl

theorem arm_member_polynomial_eval (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] (x : K) :
    Polynomial.aeval x (armMemberPolynomial D M n deleted) =
      (armNativeFrame D M n deleted x).lowner.det := by
  simpa only [armMemberPolynomial, Polynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_const_uniqueAlgEquiv] using arm_member_formal_eval D M n deleted x

private theorem arm_gauss_aeval (p : ℕ) [Fact p.Prime] (P : MvPolynomial Unit ℚ) :
    gaussVal p Unit (MvPolynomial.aeval (fun _ : Unit => betaGaussX p) P) = c47MvGauss p P := by
  let i := algebraMap (MvPolynomial Unit ℚ_[p]) (GaussK p Unit)
  let f := MvPolynomial.map (σ := Unit) (algebraMap ℚ ℚ_[p])
  let ev : MvPolynomial Unit ℚ →ₐ[ℚ] GaussK p Unit :=
    MvPolynomial.aeval (fun _ => betaGaussX p)
  have hMap : i.comp f = ev.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      change i (f (MvPolynomial.C q)) = ev (MvPolynomial.C q)
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq]
      exact ((IsScalarTower.algebraMap_apply ℚ ℚ_[p] (GaussK p Unit) q).trans
        (IsScalarTower.algebraMap_apply ℚ_[p] (MvPolynomial Unit ℚ_[p]) (GaussK p Unit)
          (algebraMap ℚ ℚ_[p] q))).symm
    · rintro ⟨⟩
      change i (f (MvPolynomial.X ())) = ev (MvPolynomial.X ())
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
      rfl
  have h := congrArg (fun g : MvPolynomial Unit ℚ →+* GaussK p Unit => g P) hMap
  change i (f P) = ev P at h
  change gaussVal p Unit (ev P) = _
  rw [← h]
  exact Valuation.extendToLocalization_apply_map_apply (gaussValA p Unit)
    (gaussValA_supp p Unit) (GaussK p Unit) (f P)

theorem arm_member_coefficient_valuation (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p j : ℕ) (hp : p.Prime)
    (hj : (armMemberPolynomial D M n deleted).coeff j ≠ 0) :
    armNativeValuation D M n deleted p ≤
      (padicValRat p ((armMemberPolynomial D M n deleted).coeff j) : WithTop ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [armNativeValuation, dite_eq_left hp, ← arm_member_formal_eval D M n deleted (betaGaussX p),
    arm_gauss_aeval]
  have h : c47MvGauss p (armMemberFormal D M n deleted) ≤
      c47Order p ((armMemberPolynomial D M n deleted).coeff j) := by
    rw [armMemberPolynomial, MvPolynomial.coeff_uniqueAlgEquiv]
    exact (le_c47MvGauss_iff p _ _).mp le_rfl _
  have hq : ((armMemberPolynomial D M n deleted).coeff j : ℚ_[p]) ≠ 0 := by exact_mod_cast hj
  rw [c47Order, Padic.addValuation.apply hq, Padic.valuation_ratCast] at h
  exact h

private noncomputable def armZeroMultiplier (n : ℕ) (v : ℝ) : ℚ :=
  ((2 : ℚ) ^ (⌊-v / Real.log 2⌋ : ℤ)) ^ (n ^ 2)

private theorem armZeroMultiplier_pos (n : ℕ) (v : ℝ) : 0 < armZeroMultiplier n v :=
  pow_pos (zpow_pos (by norm_num) _) _

private theorem armZeroMultiplier_log_le (n : ℕ) (v : ℝ) :
    Real.log (armZeroMultiplier n v : ℝ) ≤ -v * (n : ℝ) ^ 2 := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFloor : (⌊-v / Real.log 2⌋ : ℝ) * Real.log 2 ≤ -v :=
    (mul_le_mul_of_nonneg_right (Int.floor_le _) hLog.le).trans_eq
      (div_mul_cancel₀ _ hLog.ne')
  unfold armZeroMultiplier
  rw [Rat.cast_pow, Rat.cast_zpow, Real.log_pow, Real.log_zpow]
  simp only [Rat.cast_ofNat, Nat.cast_pow]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hFloor (sq_nonneg (n : ℝ))

noncomputable def armMemberWindow (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) : Finset ℕ :=
  primeWindow (armModePrimeEnd D M : ℝ)⁻¹ n

theorem mem_armMemberWindow (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) :
    p ∈ armMemberWindow D M n ↔ p.Prime ∧ p ≤ armModePrimeEnd D M * n := by
  have hH : 0 < armModePrimeEnd D M := by
    dsimp [armModePrimeEnd]
    exact lt_of_lt_of_le (by omega : 0 < 1 + 2 * (armModeRankSuffix M).num.natAbs)
      (le_max_left _ _)
  rw [armMemberWindow, mem_primeWindow (inv_pos.mpr (by exact_mod_cast hH : 0 < (armModePrimeEnd D M : ℝ))),
    div_inv_eq_mul, mul_comm (n : ℝ), ← Nat.cast_mul, Nat.cast_le]

private theorem arm_exterior_valuation (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) (n : ℕ) (hn : 0 < n) (deleted : List ℕ)
    (hLen : deleted.length ≤ D.depth) (hNodes : ∀ j ∈ deleted, j < n)
    (p : ℕ) (hp : p.Prime) (hout : p ∉ armMemberWindow D M n) :
    0 ≤ armNativeValuation D M n deleted p := by
  have hlt : armModePrimeEnd D M * n < p :=
    lt_of_not_ge fun h => hout ((mem_armMemberWindow D M n p).2 ⟨hp, h⟩)
  have hlog : Nat.log p (armModePrimeEnd D M * n) = 0 :=
    Nat.log_eq_zero_iff.mpr (Or.inl hlt)
  let _ : Fact p.Prime := ⟨hp⟩
  have h := arm_native_entry_bound D M hM n p hn deleted hLen hNodes
  simpa only [armEntryPrice, cauchyEntryPrice, hlog, mul_zero, Nat.cast_zero,
    neg_zero, WithTop.coe_zero] using h

private theorem arm_valuation_finite (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p j : ℕ) (hp : p.Prime)
    (hj : (armMemberPolynomial D M n deleted).coeff j ≠ 0) :
    (((armNativeValuation D M n deleted p).untopD 0 : ℤ) : WithTop ℤ) =
      armNativeValuation D M n deleted p := by
  have h := arm_member_coefficient_valuation D M n deleted p j hp hj
  cases he : armNativeValuation D M n deleted p using WithTop.recTopCoe with
  | top => rw [he] at h; exact (WithTop.not_top_le_coe _ h).elim
  | coe v => simp

/-- The native positive signed clearer, with the standard separate zero-polynomial branch. -/
noncomputable def armMemberMultiplier (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (v : ℝ) : ℚ := by
  classical
  exact if armMemberPolynomial D M n deleted = 0 then armZeroMultiplier n v
    else signedContentMultiplier (armMemberWindow D M n)
      (fun p => (armNativeValuation D M n deleted p).untopD 0)

theorem arm_member_multiplier_pos (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (v : ℝ) :
    0 < armMemberMultiplier D M n deleted v := by
  classical
  unfold armMemberMultiplier
  split
  · exact armZeroMultiplier_pos _ _
  · exact signedContentMultiplier_pos _ _ (fun p hp => ((mem_armMemberWindow D M n p).1 hp).1)

theorem arm_member_multiplier_integral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) (n : ℕ) (hn : 0 < n) (deleted : List ℕ)
    (hLen : deleted.length ≤ D.depth) (hNodes : ∀ j ∈ deleted, j < n)
    (v : ℝ) (j : ℕ) :
    ∃ z : ℤ, armMemberMultiplier D M n deleted v * (armMemberPolynomial D M n deleted).coeff j = z := by
  classical
  by_cases hQ : armMemberPolynomial D M n deleted = 0
  · exact ⟨0, by simp [hQ]⟩
  rw [armMemberMultiplier, ite_eq_right hQ]
  apply signedContentMultiplier_integral _ _ _
    (fun p hp => ((mem_armMemberWindow D M n p).1 hp).1)
  intro p hp hj
  have h := arm_member_coefficient_valuation D M n deleted p j hp hj
  by_cases hpw : p ∈ armMemberWindow D M n
  · rw [ite_eq_left hpw, ← WithTop.coe_le_coe, arm_valuation_finite D M n deleted p j hp hj]
    exact h
  · rw [ite_eq_right hpw]
    exact WithTop.coe_le_coe.mp ((arm_exterior_valuation D M hM n hn deleted hLen hNodes p hp hpw).trans h)

noncomputable def armMemberScore (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) : EReal :=
  masterIntContent (armNativeValuation D M n deleted) (armMemberWindow D M n) 0 n

private theorem arm_member_score_eq_neglog (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (v : ℝ) (hQ : armMemberPolynomial D M n deleted ≠ 0) :
    armMemberScore D M n deleted =
      ((-Real.log (armMemberMultiplier D M n deleted v : ℝ) / (n : ℝ) ^ 2 : ℝ) : EReal) := by
  classical
  let Q := armMemberPolynomial D M n deleted
  have hj : Q.coeff Q.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hQ
  rw [armMemberMultiplier, ite_eq_right hQ, log_signedContentMultiplier _ _
    (fun p hp => ((mem_armMemberWindow D M n p).1 hp).1)]
  unfold armMemberScore masterIntContent masterContent
  simp only [Rat.cast_zero, zero_mul, EReal.coe_zero, add_zero, neg_neg,
    EReal.coe_div, EReal.coe_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hpw
  have hp := ((mem_armMemberWindow D M n p).1 hpw).1
  rw [Function.comp_apply, ← arm_valuation_finite D M n deleted p Q.natDegree hp hj,
    valE_int, EReal.coe_mul, WithTop.untopD_coe]

#print axioms arm_member_polynomial_eval
#print axioms arm_member_coefficient_valuation
#print axioms arm_member_multiplier_integral

end CatalanCore.Uniform.Content.Generic.UR
