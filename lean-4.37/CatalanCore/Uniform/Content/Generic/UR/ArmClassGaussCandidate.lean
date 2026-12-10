module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeDigitsRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmClassEarlyNative
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeResidueDigits
public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowFibre
public import CatalanCore.Uniform.Content.Generic.UR.ArmPhysicalFibre
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeResidueDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField Matrix

private theorem armClass_native_span (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {u n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hM : M.Covers D.shifts)
    (hAbove : (lownerArmClass D M u).lowerEnd < (p : ℚ) / n) :
    n + 2 * armModeSuffixAt M n < (lownerArmClass D M u).periods * p := by
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  have hS := armModeRankSuffix_pos M hM
  have hFloor : (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n :=
    Nat.floor_le (mul_nonneg hS.le (by positivity))
  have hA : a.upper = 1 + 2 * armModeRankSuffix M := by
    change (lownerArmClass D M u).upper = _
    rw [LownerArmClass.upper, lownerArmClass]
    rfl
  have hA₀ : 0 ≤ a.upper := by rw [hA]; positivity
  have hLo := (armModeClass_domain D M u hM).1
  have hX : a.upper / x ≤ a.upper / a.lowerEnd :=
    div_le_div_of_nonneg_left hA₀ hLo hAbove.le
  have hCap : a.upper / x < a.periods := by
    have hh := Nat.lt_floor_add_one (a.upper / a.lowerEnd)
    unfold LownerArmClass.periods
    push_cast
    linarith only [hX, hh]
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hEnd : a.upper * n < (a.periods : ℚ) * p := by
    dsimp only [x] at hCap
    rw [div_div_eq_mul_div, div_lt_iff₀ hpQ] at hCap
    exact hCap
  have hN : ((n + 2 * armModeSuffixAt M n : ℕ) : ℚ) ≤ a.upper * n := by
    rw [hA]
    push_cast
    linarith only [hFloor]
  exact_mod_cast hN.trans_lt hEnd

/-- Normalize the physical frame at any depth that bounds the orders of
its actual pole increments. The unscaled centre is already integral above
the class's lower endpoint. -/
theorem armNative_gauss_reached_normal (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p d : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hAbove : (lownerArmClass D M (p : ZMod (armConductor D)).val).lowerEnd < (p : ℚ) / n)
    (hOrder : ∀ t ∈ D.collectedTerms, ∀ k < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 → t.2.1 ≤ d)
    (deleted : List ℕ) :
    let F := armNativeFrame D M n deleted (betaGaussX p)
    F.BulkRange p ∧ F.PolarDepth (gaussVal p Unit) (p : GaussK p Unit) d ∧
      ∀ i j, 0 ≤ gaussVal p Unit (F.normA (p : GaussK p Unit) d i j) := by
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP : gaussVal p Unit (p : GaussK p Unit) = 1 := by
    rw [hpv.nat p hp.pos, Nat.Prime.multiplicity_self]
    rfl
  have hCentre := armNative_centre_no_early D M hD hM hn hLarge hAbove
  have hNormCentre : 0 ≤ gaussVal p Unit
      ((p : GaussK p Unit) ^ (d + 1) * (betaGaussX p - (armModeOffsetAt D M n : GaussK p Unit))) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, hP]
    exact add_nonneg (nsmul_nonneg (by decide) _) hCentre
  obtain ⟨hSpan, hHeight⟩ := armNative_prime_height D M hn hp hLarge
  exact armNative_polar D M hp hpv hP (betaGaussX p) deleted hNormCentre
    (fun a ha => (hHeight a ha).2.2.1) (fun a ha => (hHeight a ha).2.1) hSpan
    (fun a ha j hj => (hHeight a ha).2.2.2 j hj.le) hOrder

/-- The normalized value residue at the reached order, on every physical
node including the residues omitted from the counted gain. -/
theorem armNative_gauss_reached_value_residue (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p d : ℕ} [Fact p.Prime] (hn : 0 < n) (hd : 0 < d)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hOrder : ∀ a ∈ D.collectedTerms, ∀ j < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (j + armModeMoveAt M n a.1) a.1 → a.2.1 ≤ d)
    (deleted : List ℕ) (t : ℤ) (ht : t.toNat ≤ n + 2 * armModeSuffixAt M n)
    (hIntegral : 0 ≤ gaussVal p Unit
      ((p : GaussK p Unit) ^ d * (armNativeFrame D M n deleted (betaGaussX p)).f t)) :
    let V := armNativeValueDigit D M p n d t
    ¬ p ∣ V.den ∧
      lownerResidue (fun _ h => gaussInt_of_nonneg h) _ hIntegral =
        lownerQDigit (IsLocalRing.ResidueField (GaussInt p Unit)) V := by
  dsimp only
  let R := GaussInt p Unit
  let K := GaussK p Unit
  let v := gaussVal p Unit
  let hR (x : K) (h : 0 ≤ v x) := gaussInt_of_nonneg h
  let V := armNativeValueDigit D M p n d t
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hP := lownerPrime_val (R := R) hp hpv
  have hP' : v (p : K) = 1 := by
    simpa only [map_natCast] using hP
  have hHeight := (armNative_prime_height D M hn hp hLarge).2
  have hDiff := armNative_value_digit D M hp hpv hP' hd
    (betaGaussX p) deleted t ht (fun a ha => (hHeight a ha).2.2.1)
    (fun a ha => (hHeight a ha).2.1) (fun a ha j hj => (hHeight a ha).2.2.2 j hj.le) hOrder
  have hV : 0 ≤ v (V : K) := armRat_of_digit hIntegral V hDiff
  have hDen := armRat_den_unit hp hpv hP' V hV
  refine ⟨hDen, ?_⟩
  exact (lownerResidue_eq_of_sub hR gaussInt_val_nonneg hIntegral hV hDiff).trans
    (lownerRatDigit hR hpv (lownerLambda_gauss_uniformizer p Unit) hP gaussInt_val_nonneg V hDen)

#print axioms armNative_gauss_reached_normal
#print axioms armNative_gauss_reached_value_residue

/-- Below the counted cutoff, the largest collected order controls the
entrywise debit uniformly over the deletion list. -/
theorem armNative_counted_low (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p d : ℕ} [Fact p.Prime] (hn : 0 < n) (hM : M.Covers D.shifts)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hOrder : ∀ a ∈ D.collectedTerms, a.2.1 ≤ d) (deleted : List ℕ) :
    (⌊(-((d : ℝ) + 1) * (1 + (armModeRankSuffix M : ℝ))) * (n : ℝ)⌋ : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  let F := armNativeFrame D M n deleted (betaGaussX p)
  have hSize := armNative_size D M (betaGaussX p) n deleted
  have hSuffix : (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n :=
    Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM).le (by positivity))
  have hRat : (F.n : ℚ) ≤ (1 + armModeRankSuffix M) * n := by
    have hs : (F.n : ℚ) ≤ (n : ℚ) + armModeSuffixAt M n := by exact_mod_cast hSize
    rw [add_mul, one_mul]
    exact hs.trans (add_le_add_right hSuffix _)
  have hReal : (F.n : ℝ) ≤ (1 + (armModeRankSuffix M : ℝ)) * n := by exact_mod_cast hRat
  refine le_trans ?_ (armNative_bulk_trivial D M hn hLarge hOrder deleted)
  apply WithTop.coe_le_coe.mpr
  apply (Int.cast_le (R := ℝ)).mp
  refine (Int.floor_le _).trans ?_
  push_cast
  have hDebit := mul_le_mul_of_nonneg_left hReal (show 0 ≤ (d : ℝ) + 1 by positivity)
  linarith only [hDebit]

#print axioms armNative_counted_low

/-- A counted fibre at the period cap of the full class, with the reached
heads and the digit prefixes chosen by the formula. -/
def armCountedWindowFibreOf (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (N : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (parity : ℕ) : ArmFibreClass :=
  let B := armCountedWindowBounds i w
  let digits := armCountedWindowDigit i w N sources
  ⟨(B.labels (parity % 2)).toFinset, (B.labels ((parity + 1) % 2)).toFinset,
    fun r c => lownerBlockEntry digits r.val c.val, fun j => (digits j).value,
    fun j => armCountedWindowEarly i w heads j = true, lownerArmPaired sources⟩

/-- The arithmetic facts supplied by a retained residue of a counted
window. Its digit functions use the actual reached order. -/
structure ArmCountedFibreAt (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p d : ℕ) (deleted : List ℕ) (σ : Fin p) (A : ArmFibreClass)
    (digits : ℕ → LownerDigit) : Prop where
  rows : ∀ j : ℕ, ((σ.val + p * j : ℕ) : ℤ) ∈ rowSet n (armModeSuffixAt M n) deleted ↔ j ∈ A.rows
  columns : ∀ j : ℕ, ((σ.val + p * j : ℕ) : ℤ) ∈ colSet n (armModeSuffixAt M n) deleted ↔ j ∈ A.columns
  value : ∀ j : ℕ, A.level j = (digits j).value
  block : ∀ i j, A.block i j = lownerBlockEntry digits i.val j.val
  early : ∀ j, A.beforePole j → j = 0 ∧ A.level j = 0
  noPole : ∀ j, A.beforePole j →
    ∀ t ∈ D.collectedTerms, ∀ k < σ.val + p * j,
      ¬ lownerPoleAt p (k + armModeMoveAt M n t.1) t.1
  exactDigit : ∀ j, σ.val + p * j < n + 2 * armModeSuffixAt M n →
    (digits j).value = armNativeValueDigit D M p n d ((σ.val + p * j : ℕ) : ℤ) ∧
      (digits j).derivative = armNativeDerivativeDigit D M p n (d + 1) ((σ.val + p * j : ℕ) : ℤ)
  second : A.paired = true → d = 1

set_option maxHeartbeats 1000000 in
/-- The actual Gauss determinant realizes the summed counted gain at the
physical reached order, with the full-square debit at that same order. -/
theorem armClass_native_counted_candidate (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p d : ℕ} [Fact p.Prime] (hn : 0 < n) (hd : 0 < d)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hOrder : ∀ t ∈ D.collectedTerms, ∀ k < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 → t.2.1 ≤ d)
    (deleted : List ℕ) (classes : Fin p → Option ArmFibreClass) (level : ArmCountedLevel) :
    let a := lownerArmClass D M (p : ZMod (armConductor D)).val
    let F := armNativeFrame D M n deleted (betaGaussX p)
    a.lowerEnd < (p : ℚ) / n → a.periods < p →
    (∀ σ A, classes σ = some A → ArmFibreClassCalibrated A p level ∧
      ∃ digits, ArmCountedFibreAt D M n p d deleted σ A digits ∧
        ∀ j < a.periods, (¬ p ∣ (digits j).value.den) ∧ (¬ p ∣ (digits j).derivative.den)) →
    let gain := ∑ σ : Fin p, ((classes σ).map (armFibreCandidateCount · level)).getD 0
    ((((gain : ℕ) : ℤ) - ((d + 1) * F.n : ℕ) : ℤ) : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  classical
  dsimp only
  intro hAbove hPeriod hSelect
  have hp : p.Prime := Fact.out
  let R := GaussInt p Unit
  let K := GaussK p Unit
  let v := gaussVal p Unit
  let ϖ : R := p
  let P := algebraMap R K ϖ
  let hR (z : K) (h : 0 ≤ v z) := gaussInt_of_nonneg h
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let a := lownerArmClass D M (p : ZMod (armConductor D)).val
  let V := armNativeValueDigit D M p n d
  have hpv : PAdicVal v p := gaussVal_padicVal p Unit
  have hϖ : Irreducible ϖ := lownerLambda_gauss_uniformizer p Unit
  letI : CharP (IsLocalRing.ResidueField R) p := lownerResidueChar hp hϖ
  have hP : v P = 1 := lownerPrime_val hp hpv
  have hCast : P = (p : K) := map_natCast (algebraMap R K) p
  have hP' : v (p : K) = 1 := by simpa only [hCast] using hP
  obtain ⟨hB, hκ', hNorm⟩ :=
    armNative_gauss_reached_normal D M hD hM hn hLarge hAbove hOrder deleted
  have hκ : F.PolarDepth v P d := by rw [hCast]; exact hκ'
  have hA (r c : Fin F.n) : 0 ≤ v (F.normA P d r c) := by rw [hCast]; exact hNorm r c
  have hN (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ t ∧ t < ((n + 2 * armModeSuffixAt M n : ℕ) : ℤ) :=
    lownerLambda_node_bounds (RatData.ofTerms (armModeTermsAt D M n))
      (betaGaussX p - (armModeOffsetAt D M n : K)) n (armModeSuffixAt M n) deleted ht
  have hV (t : ℤ) (ht : t ∈ F.nodes) :
      lownerResidue hR (P ^ d * F.f t) (hκ.1 t ht) =
        lownerQDigit (IsLocalRing.ResidueField R) (V t) := by
    have ht' : t.toNat ≤ n + 2 * armModeSuffixAt M n := by have h := hN t ht; omega
    have h := (armNative_gauss_reached_value_residue D M hn hd hLarge hOrder deleted t
      ht' (hκ'.1 t ht)).2
    simpa only [hCast] using h
  have hLength := armClass_native_span D M hn hp.pos (hD.2.2.2.2.2 M hM) hAbove
  have hSpan (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ t ∧ t < ((a.periods * p : ℕ) : ℤ) :=
    ⟨(hN t ht).1, (hN t ht).2.trans (by exact_mod_cast hLength)⟩
  have hCentre := armNative_centre_no_early D M hD hM hn hLarge hAbove
  have hHeight := (armNative_prime_height D M hn hp hLarge).2
  have hRname : F.R = rowSet n (armModeSuffixAt M n) deleted := frameOfCell_R _ _ _ _ _
  have hCname : F.C = colSet n (armModeSuffixAt M n) deleted := frameOfCell_C _ _ _ _ _
  have hDet := armFibreCandidateDet hp hpv hϖ hP gaussInt_val_nonneg hR F hκ hA V hV classes level
  rw [armNativeValuation, dif_pos hp]
  apply hDet
  intro σ A hAclass
  obtain ⟨hCalibration, digits, hRead, hDen⟩ := hSelect σ A hAclass
  have hRows (j : ℕ) : ((σ.val + p * j : ℕ) : ℤ) ∈ F.R ↔ j ∈ A.rows :=
    hRname.symm ▸ hRead.rows j
  have hCols (j : ℕ) : ((σ.val + p * j : ℕ) : ℤ) ∈ F.C ↔ j ∈ A.columns :=
    hCname.symm ▸ hRead.columns j
  have hNode (j : ℕ) (hj : j ∈ A.rows ∪ A.columns) :
      ((σ.val + p * j : ℕ) : ℤ) ∈ F.nodes := by
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.mem_union_left _ ((hRows j).mpr h)
    · exact Finset.mem_union_right _ ((hCols j).mpr h)
  have hJ (j : ℕ) (hj : j ∈ A.rows ∪ A.columns) : j < a.periods := by
    have h := (hSpan _ (hNode j hj)).2
    have h' : p * j < p * a.periods := by
      rw [mul_comm p a.periods]
      exact (Nat.le_add_left _ _).trans_lt (by exact_mod_cast h)
    exact Nat.lt_of_mul_lt_mul_left h'
  have hActual (j : ℕ) (hj : j ∈ A.rows ∪ A.columns) :
      σ.val + p * j < n + 2 * armModeSuffixAt M n := by
    exact_mod_cast (hN _ (hNode j hj)).2
  refine ⟨hCalibration, hRead.early, ?_⟩
  obtain ⟨er, her⟩ := armPhysicalFibreIndex hp.pos σ F.xs F.hxs A.rows
    (fun j hj => hJ j (Finset.mem_union_left _ hj))
    (fun t ht => hSpan t (Finset.mem_union_left _ ht)) (fun j _ => hRows j)
  obtain ⟨ec, hec⟩ := armPhysicalFibreIndex hp.pos σ F.ys F.hys A.columns
    (fun j hj => hJ j (Finset.mem_union_right _ hj))
    (fun t ht => hSpan t (Finset.mem_union_right _ ht)) (fun j _ => hCols j)
  refine armPhysical_fibre_read hp hpv hϖ hP hCast gaussInt_val_nonneg hR F hB hκ hA
    hd σ A digits hRead.value hRead.block (fun j hj => (hRead.early j hj).1)
    V hV ?_ (fun j hj => hDen j (hJ j hj)) ?_ ?_ er ec her hec
  · intro j hj t ht
    subst t
    have hj' : (((σ.val + p * j : ℕ) : ℤ)).toNat ≤ n + 2 * armModeSuffixAt M n := by
      simpa only [Int.toNat_natCast] using (hActual j hj).le
    have hv := armNative_value_digit D M hp hpv hP' hd (betaGaussX p)
      deleted _ hj' (fun a ha => (hHeight a ha).2.2.1) (fun a ha => (hHeight a ha).2.1)
      (fun a ha k hk => (hHeight a ha).2.2.2 k hk.le) hOrder
    have hDiag := armNative_diagonal_digit D M hp hpv hP' (Nat.succ_pos d) (betaGaussX p)
      deleted _ hj' hCentre (fun a ha => (hHeight a ha).2.2.1) (fun a ha => (hHeight a ha).2.1)
      (fun a ha k hk => (hHeight a ha).2.2.2 k hk.le)
      (fun a ha k hk hPole => Nat.succ_le_succ (hOrder a ha k hk hPole))
    have hDig := hRead.exactDigit j (hActual j hj)
    refine ⟨fun _ => ?_, fun _ => ?_, fun he _ => ?_⟩
    · change 1 ≤ v (P ^ d * F.f (((σ.val + p * j : ℕ) : ℤ)) - ((digits j).value : K))
      rw [hCast, hDig.1]
      exact hv
    · change 1 ≤ v (P ^ (d + 1) * F.d (((σ.val + p * j : ℕ) : ℤ)) - ((digits j).derivative : K))
      rw [hCast, hDig.2]
      exact hDiag
    · exact armNative_early_diagonal D M hn hLarge deleted _ hCentre (hRead.noPole j he)
  · intro j hj k hk
    have h₁ := hJ j (Finset.mem_union_left _ hj)
    have h₂ := hJ k (Finset.mem_union_right _ hk)
    exact armRat_period_div_den hp hpv hP' _ _ (hDen j h₁).1 (hDen k h₂).1
      (h₁.trans hPeriod) (h₂.trans hPeriod)
  · intro hPaired i hi t ht
    obtain rfl : d = 1 := hRead.second hPaired
    subst ht
    have hPos (a : ℚ × ℕ × ℚ) (ha : a ∈ D.collectedTerms) : 1 ≤ a.2.1 := (hD.2.2.2.1 a ha).2.2.1
    have hp2 : 2 < p := by
      have hs : 3 ≤ armModePrimeEnd D M := by
        have h := Rat.num_pos.mpr (armModeRankSuffix_pos M (hD.2.2.2.2.2 M hM))
        refine le_trans ?_ (le_max_left _ _)
        omega
      by_contra! hle
      have h1 := Nat.pow_le_pow_left hs 2
      have h2 := Nat.pow_le_pow_left hle 2
      have h3 := Nat.le_mul_of_pos_right ((armModePrimeEnd D M) ^ 2) hn
      omega
    have hDigI := hRead.exactDigit i (hActual i hi)
    constructor
    · have h := armNative_diagonal_second D M hpv hP' (betaGaussX p) deleted
        (((σ.val + p * i : ℕ) : ℤ)) (by simpa only [Int.toNat_natCast] using (hActual i hi).le)
        hCentre hPos (fun a ha => (hHeight a ha).2.2.1) (fun a ha => (hHeight a ha).2.1) hOrder
      change 2 ≤ v (P ^ (1 + 1) * F.d (((σ.val + p * i : ℕ) : ℤ)) - ((digits i).derivative : K))
      rw [hCast, hDigI.2]
      exact h
    · intro j hj u hu
      subst hu
      have hDigJ := hRead.exactDigit j (hActual j hj)
      have h := armNative_value_second D M hp hp2 hpv hP' (betaGaussX p) deleted σ.val
        hPos (fun a ha => (hHeight a ha).2.2.1) (fun a ha => (hHeight a ha).2.1) hOrder j i
        (hActual j hj) (hActual i hi)
      change 2 ≤ v (P ^ 1 * F.f (((σ.val + p * j : ℕ) : ℤ)) - P ^ 1 * F.f (((σ.val + p * i : ℕ) : ℤ)) -
        (((digits j).value - (digits i).value : ℚ) : K))
      rw [hCast, hDigI.1, hDigJ.1]
      exact h

#print axioms armClass_native_counted_candidate

set_option maxHeartbeats 1000000 in
/-- The actual Gauss-frame determinant realizes the finite candidate gain
on any selection of retained counted fibres. The selectors can omit strips
and paired deletions, with the full normalization debit kept unchanged. -/
theorem armClass_native_candidate (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hpOdd : p % 2 = 1)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hSimple : ∀ a ∈ D.collectedTerms, a.2.1 = 1)
    (i : LownerFormulaIndex) (deleted : List ℕ)
    (classes : Fin p → Option ArmFibreClass) (level : ArmCountedLevel) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x := (p : ℚ) / n
    let F := armNativeFrame D M n deleted (betaGaussX p)
    ArmClassCutRead a x i → a.lowerEnd < x → a.periods < p →
    (∀ σ A, classes σ = some A → ArmFibreClassCalibrated A p level ∧
      ∃ w ∈ i.groups.windows, ∃ b : ℕ, σ ∈ armClassGoodResidues i n p deleted w b ∧
        A = armCountedWindowFibre a i w (σ.val + n) ∧
        ∀ j < a.periods,
          let digits := armCountedWindowDigit i w a.periods a.prefixes j
          (¬ p ∣ digits.value.den) ∧ (¬ p ∣ digits.derivative.den)) →
    let gain := ∑ σ : Fin p, ((classes σ).map (armFibreCandidateCount · level)).getD 0
    ((((gain : ℕ) : ℤ) - (2 * F.n : ℕ) : ℤ) : WithTop ℤ) ≤ armNativeValuation D M n deleted p := by
  classical
  dsimp only
  intro hRead hAbove hPeriod hSelect
  have hp : p.Prime := Fact.out
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let F := armNativeFrame D M n deleted (betaGaussX p)
  apply armClass_native_counted_candidate D M hD hM hn (by decide : 0 < 1) hLarge
    (fun t ht _ _ _ => (hSimple t ht).le) deleted classes level hAbove hPeriod
  intro σ A hAclass
  obtain ⟨hCalibration, w, hw, b, hg, rfl, hDen⟩ := hSelect σ A hAclass
  let A := armCountedWindowFibre a i w (σ.val + n)
  let digits := armCountedWindowDigit i w a.periods a.prefixes
  have hLabels := armClass_native_window_labels D M hn hp.pos hpOdd (hD.2.2.2.2.2 M hM) hRead hw hg
  have hRows (j : ℕ) :
      ((σ.val + p * j : ℕ) : ℤ) ∈ rowSet n (armModeSuffixAt M n) deleted ↔ j ∈ A.rows := by
    simpa only [A, armCountedWindowFibre, armCountedWindowBounds, List.mem_toFinset, Nat.add_zero, ite_true]
      using hLabels 0 (by decide) j
  have hCols (j : ℕ) :
      ((σ.val + p * j : ℕ) : ℤ) ∈ colSet n (armModeSuffixAt M n) deleted ↔ j ∈ A.columns := by
    simpa only [A, armCountedWindowFibre, armCountedWindowBounds, List.mem_toFinset, Nat.one_ne_zero, ite_false]
      using hLabels 1 (by decide) j
  have hActual (j : ℕ) (hj : j ∈ A.rows ∪ A.columns) :
      σ.val + p * j < n + 2 * armModeSuffixAt M n := by
    have ht : ((σ.val + p * j : ℕ) : ℤ) ∈ F.nodes := by
      rcases Finset.mem_union.mp hj with h | h
      · apply Finset.mem_union_left
        rw [show F.R = rowSet n (armModeSuffixAt M n) deleted from frameOfCell_R _ _ _ _ _]
        exact (hRows j).mpr h
      · apply Finset.mem_union_right
        rw [show F.C = colSet n (armModeSuffixAt M n) deleted from frameOfCell_C _ _ _ _ _]
        exact (hCols j).mpr h
    have hh := lownerLambda_node_bounds (RatData.ofTerms (armModeTermsAt D M n))
      (betaGaussX p - (armModeOffsetAt D M n : GaussK p Unit)) n (armModeSuffixAt M n) deleted ht
    exact_mod_cast hh.2
  have hDigits (j : ℕ) (hj : σ.val + p * j < n + 2 * armModeSuffixAt M n) :
      (digits j).value = armNativeValueDigit D M p n 1 ((σ.val + p * j : ℕ) : ℤ) ∧
        (digits j).derivative = armNativeDerivativeDigit D M p n 2 ((σ.val + p * j : ℕ) : ℤ) :=
    armClass_native_window_digit D M hD hM hn hp hLarge hSimple i w σ j b deleted hj hw hg hAbove hRead
  have hNo (j : ℕ) (he : A.beforePole j) := armClass_early_no_poles D M hD hM hn hp hLarge
    i w σ j b deleted hw hg hRead he
  refine ⟨hCalibration, digits, ⟨hRows, hCols, (fun _ => rfl), (fun _ _ => rfl), ?_,
    (fun j he => (hNo j he).2), hDigits, fun _ => rfl⟩, hDen⟩
  intro j he
  obtain ⟨hj0, hPole⟩ := hNo j he
  refine ⟨hj0, ?_⟩
  have hu := ((armCountedWindow_early_iff i w _ j).mp he).1
  let B := armCountedWindowBounds i w
  have hj : j ∈ A.rows ∪ A.columns := by
    by_cases hBounds : B.lower ≤ B.upper
    · by_cases h : (σ.val + n) % 2 = 0
      · have h' : (σ.val + n + 1) % 2 = 1 := by omega
        simpa only [A, armCountedWindowFibre, Finset.mem_union, List.mem_toFinset, h, h']
          using (B.mem_labels_either _ hBounds).mpr hu
      · have h' : (σ.val + n) % 2 = 1 := by omega
        have h'' : (σ.val + n + 1) % 2 = 0 := by omega
        simpa only [A, armCountedWindowFibre, Finset.mem_union, List.mem_toFinset, h', h'', or_comm]
          using (B.mem_labels_either _ hBounds).mpr hu
    · apply Finset.mem_union_left
      change j ∈ (B.labels ((σ.val + n) % 2)).toFinset
      rw [List.mem_toFinset, LownerLabelBounds.labels]
      exact List.mem_append_left _ (List.mem_range.mpr (hu.trans (lt_of_not_ge hBounds)))
  change (digits j).value = 0
  rw [(hDigits j (hActual j hj)).1]
  dsimp only [armNativeValueDigit, Int.toNat_natCast]
  apply Finset.sum_eq_zero
  intro k hk
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  have he' := hPole t ht k (mem_range.mp hk)
  simp [lownerLambdaLeadingTerm, he']

#print axioms armClass_native_candidate

end CatalanCore.Uniform.Content.Generic.UR
