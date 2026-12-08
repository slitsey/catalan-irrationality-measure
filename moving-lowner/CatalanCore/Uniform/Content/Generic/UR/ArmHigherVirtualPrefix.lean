module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientDigits
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeIntegral
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPolar

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL Copied

/-- One source term of the actual native signed prefix. -/
def armHigherNativePrefixTerm (M : TranslatedArmMode) (n : ℕ)
    (derivative : Bool) (w : ℕ) (t : ℚ × ℕ × ℚ) : ℚ :=
  translatedLownerPrefix t.1 (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2)
    (t.2.1+if derivative then 1 else 0)
    ((w : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1)

/-- One source term of the existing A1 finite signed digit formula. -/
def armHigherPrefixTermDigit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x residue : ℚ) (period : ℕ) (first derivative : Bool)
    (t : ℚ × ℕ × ℚ) : ℚ :=
  let order := armHigherOrder D-(if first then 1 else 0)
  if t.2.1 = order then
    let phase := (lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den
    let count := ⌊((period : ℚ)*x+residue-armModeRankMove M 1+
      armModeRankMove M t.1)/x+1-phase⌋
    translatedLownerPrefix phase
      (if derivative then -(order : ℚ)*t.2.2 else t.2.2)
      (order+if derivative then 1 else 0) count
  else 0

/-- The scalar term digit uses exactly the source order on its active branch. -/
theorem armHigherPrefixTermDigit_signed (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x residue : ℚ) (period : ℕ) (first derivative : Bool) (t : ℚ × ℕ × ℚ) :
    armHigherPrefixTermDigit D M u x residue period first derivative t =
      if t.2.1 = armHigherOrder D-(if first then 1 else 0) then
        translatedLownerPrefix (lownerLambdaPhase t.1 u)
          (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2)
          (t.2.1+if derivative then 1 else 0)
          ⌊((period : ℚ)*x+residue-armModeRankMove M 1+
            armModeRankMove M t.1)/x+1-(lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den⌋
      else 0 := by
  by_cases ht : t.2.1 = armHigherOrder D-(if first then 1 else 0)
  · simp [armHigherPrefixTermDigit, ht, lownerLambdaPhase]
  · simp [armHigherPrefixTermDigit, ht]

theorem armHigherNativePrefix_sum_terms (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (derivative : Bool) (w : ℕ) :
    armHigherNativePrefix D M n derivative w =
      (D.collectedTerms.map (armHigherNativePrefixTerm M n derivative w)).sum := by
  rfl

/-- Exposing the termwise finite sum changes neither the formula nor its count. -/
theorem armHigherPrefixDigit_sum_terms (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x residue : ℚ) (period : ℕ) (first derivative : Bool) :
    armHigherPrefixDigit D M u x residue period first derivative =
      (D.collectedTerms.map (armHigherPrefixTermDigit D M u x residue period first derivative)).sum := by
  let order := armHigherOrder D-(if first then 1 else 0)
  let F (t : ℚ × ℕ × ℚ) : ℚ :=
    translatedLownerPrefix ((lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den)
      (if derivative then -(order : ℚ)*t.2.2 else t.2.2)
      (order+if derivative then 1 else 0)
      ⌊((period : ℚ)*x+residue-armModeRankMove M 1+
        armModeRankMove M t.1)/x+1-(lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den⌋
  have hleft : armHigherPrefixDigit D M u x residue period first derivative =
      ((D.collectedTerms.filter fun t => t.2.1 == order).map F).sum := by
    unfold armHigherPrefixDigit
    dsimp only
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    let phase : ℚ := (lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den
    let count : ℤ := ⌊((period : ℚ)*x+residue-armModeRankMove M 1+
      armModeRankMove M t.1)/x+1-phase⌋
    let c : ℚ := if derivative then -(order : ℚ)*t.2.2 else t.2.2
    let degree : ℕ := order+(if derivative then 1 else 0)
    simp only [bind_pure_comp]
    change (if count < 0 then (-1 : ℚ) else 1) *
      (List.map (fun k : ℤ => c/(phase+(((min 0 count : ℤ) : ℚ)+(k : ℚ)))^degree)
        ((List.range count.natAbs).map fun k : ℕ => (k : ℤ))).sum =
      translatedLownerPrefix phase c degree count
    rw [List.map_map]
    simpa only [Int.cast_add, Int.cast_natCast, Function.comp_def] using
      armHigherSignedPrefix_formula phase c degree count
  have hfilter (xs : List (ℚ × ℕ × ℚ)) :
      ((xs.filter fun t => t.2.1 == order).map F).sum =
        (xs.map fun t => if t.2.1 = order then F t else 0).sum := by
    induction xs with
    | nil => simp
    | cons t ts ih =>
      by_cases ht : t.2.1 = order
      · simp only [List.filter_cons, beq_iff_eq, ht, decide_true, ite_true,
          List.map_cons, List.sum_cons, ih]
      · simp [ht, ih]
  rw [hleft]
  change ((D.collectedTerms.filter fun t => t.2.1 == order).map F).sum =
    (D.collectedTerms.map fun t => if t.2.1 = order then F t else 0).sum
  exact hfilter D.collectedTerms

/-- The conductor includes prime parity, and a good conductor class is odd. -/
theorem armHigherConductorClass_coprime_two (D : TranslatedArmDesign) (p : ℕ)
    (hp : p.Prime) (hGood : p ∉ armConductorPrimes D) :
    (p % armConductor D).Coprime 2 := by
  have hfold (xs : List ℚ) (q : ℕ) (hq : 2 ∣ q) :
      2 ∣ xs.foldl (fun q s => q.lcm s.den) q := by
    induction xs generalizing q with
    | nil => exact hq
    | cons a xs ih => exact ih _ (hq.trans (Nat.dvd_lcm_left _ _))
  have htwo : 2 ∣ armConductor D := hfold D.shifts 2 (dvd_refl _)
  have hnz : armConductor D ≠ 0 := (armConductor_pos D).ne'
  have hpc : p.Coprime (armConductor D) := hp.coprime_iff_not_dvd.mpr
    (fun hd => hGood (hp.mem_primeFactors hd hnz))
  have huc : (p % armConductor D).Coprime (armConductor D) := by
    change Nat.gcd (p % armConductor D) (armConductor D) = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hpc
  exact Nat.Coprime.of_dvd_right htwo huc

/-- In the virtual case every half term has order one, so its leading digit
vanishes and its first digit is the signed finite recurrence. -/
theorem armHigherPrefixTermDigit_half (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hu : u.Coprime 2) (x residue : ℚ) (period : ℕ) (first derivative : Bool)
    (t : ℚ × ℕ × ℚ) (hHalf : t.1 = 1/2) (hOrder : t.2.1 = 1)
    (hH : armHigherOrder D = 2) :
    armHigherPrefixTermDigit D M u x residue period first derivative t =
      if first then
        translatedLownerPrefix (1/2)
          (if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2)
          (1+if derivative then 1 else 0)
          ⌊((period : ℚ)*x+residue-armModeRankMove M 1+
            armModeRankMove M (1/2))/x+1-(1/2 : ℚ)⌋
      else 0 := by
  unfold armHigherPrefixTermDigit
  dsimp only
  rw [hH, hOrder, hHalf, armHigherHalfPhase u hu]
  cases first <;> simp

private theorem virtual_list_sum_bound {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (xs : List K)
    (h : ∀ a ∈ xs, (2 : WithTop ℤ) ≤ v a) : (2 : WithTop ℤ) ≤ v xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact (le_min (h a List.mem_cons_self)
      (ih fun z hz => h z (List.mem_cons_of_mem _ hz))).trans (v.map_add _ _)

#print axioms armHigherPrefixDigit_sum_terms
#print axioms armHigherConductorClass_coprime_two
#print axioms armHigherPrefixTermDigit_half

/-- The actual signed half-pole digit before the virtual base, after reflecting
its finite negative interval to a positive interval of the same length. -/
def armHigherNegativeHalfDigit (c : ℚ) (p degree m : ℕ) : ℚ :=
  -((-1 : ℚ)^degree * ((List.range m).map fun (i : ℕ) =>
    if (p : ℤ) ∣ 2*(i : ℤ)+1 then
      c / (((i : ℚ) + 1/2)/(p : ℚ))^degree else 0).sum)

private theorem negativeHalfDigit_pole (c : ℚ) (p degree m : ℕ) :
    armHigherNegativeHalfDigit c p degree m =
      -((-1 : ℚ)^degree * poleDigit (1/2) c p degree m) := by
  unfold armHigherNegativeHalfDigit poleDigit
  apply congrArg (fun xs : List ℚ => -((-1 : ℚ)^degree * xs.sum))
  apply List.map_congr_left
  intro i hi
  norm_num [poleNumerator]

/-- The existing signed finite recurrence at the half shift. -/
theorem armHigherVirtualHalfPrefix_reflect (c : ℚ) (degree m : ℕ) :
    translatedLownerPrefix (1/2) c degree (-(m : ℤ)) =
      -((-1 : ℚ)^degree * translatedLownerPrefix (1/2) c degree m) := by
  exact armHigherHalfPrefix_reflect c degree m

/-- Reflection identifies the exact negative half-pole digit with the
signed formula prefix selected by the integer threshold dictionary. -/
theorem armHigherNegativeHalfDigit_match (c : ℚ) (p m degree : ℕ) (count : ℤ)
    (hp : p.Prime) (hodd : p % 2 = 1)
    (hcut : ∀ k : ℤ, (p : ℚ) * ((1/2 : ℚ) + k) - 1/2 < -(m : ℚ) ↔ k < count) :
    armHigherNegativeHalfDigit c p degree m =
      translatedLownerPrefix (1/2) c degree count := by
  rw [negativeHalfDigit_pole]
  exact armHigherNegativeHalfPoleDigit_match c p degree m count hp.two_le hodd hcut

/-- The virtual half contribution has its exact first digit and an error
of valuation at least two. The same statement treats value and derivative
normalizations by setting extra to zero and one respectively. -/
theorem armHigherVirtualHalfPrefix_two_digits {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (p : ℕ) (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (c : ℚ) (extra m : ℕ) (count : ℤ)
    (hodd : p % 2 = 1) (hc : 0 ≤ v (c : K))
    (hArg : ∀ i < m, 2*i+1 < p^2)
    (hcut : ∀ k : ℤ, (p : ℚ) * ((1/2 : ℚ) + k) - 1/2 < -(m : ℚ) ↔ k < count) :
    (2 : WithTop ℤ) ≤ v
      ((p : K)^(2+extra) * (translatedLownerPrefix (1/2) c (1+extra) (-(m : ℤ)) : K) -
        (p : K) * (translatedLownerPrefix (1/2) c (1+extra) count : K)) := by
  have hDen : ¬ p ∣ (1/2 : ℚ).den := by
    norm_num
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hp1 := hp.one_lt
    have he : p = 2 := by omega
    simp [he] at hodd
  have hArgs : ∀ i < m, poleNumerator (1/2) i ≠ 0 ∧
      (poleNumerator (1/2) i).natAbs < p^2 := by
    intro i hi
    have he : poleNumerator (1/2) i = ((2*i+1 : ℕ) : ℤ) := by norm_num [poleNumerator]
    rw [he, Int.natAbs_natCast]
    exact ⟨by exact_mod_cast (show 2*i+1 ≠ 0 by omega), hArg i hi⟩
  have hint := pole_digits_integral hp hpv (1/2) c (1+extra) m hc hDen hArgs
  have hsplit : (translatedLownerPrefix (1/2) c (1+extra) (m : ℤ) : K) =
      (poleRest (1/2) c p (1+extra) m : K) +
        (poleDigit (1/2) c p (1+extra) m : K)/(p : K)^(1+extra) := by
    rw [pole_split hp]
    push_cast
    rfl
  have hpos := armHigherSinglePole_two_digits v p hp hP 2 extra 1 (by decide) (by decide)
    _ _ _ hint.1 hint.2 hsplit
  simp only [show (1 : ℕ) ≠ 2 by decide, ite_false, show 2-1 = (1 : ℕ) by decide,
    ite_true, sub_zero] at hpos
  have hmatch := armHigherNegativeHalfDigit_match c p m (1+extra) count hp hodd hcut
  rw [← hmatch]
  have he : (p : K)^(2+extra) *
      (translatedLownerPrefix (1/2) c (1+extra) (-(m : ℤ)) : K) -
        (p : K) * (armHigherNegativeHalfDigit c p (1+extra) m : K) =
      -((-1 : K)^(1+extra)) *
        ((p : K)^(2+extra) * (translatedLownerPrefix (1/2) c (1+extra) (m : ℤ) : K) -
          (p : K) * (poleDigit (1/2) c p (1+extra) m : K)) := by
    rw [armHigherVirtualHalfPrefix_reflect, negativeHalfDigit_pole]
    push_cast
    ring
  rw [he, AddValuation.map_mul]
  simpa only [AddValuation.map_neg, AddValuation.map_pow, AddValuation.map_one,
    nsmul_zero, zero_add] using hpos

set_option maxHeartbeats 800000 in
theorem armHigherNativeVirtualHalf_at {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hMode : M.Covers D.shifts)
    (hSupport : armHigherStructuredSupport D) (offset n p : ℕ)
    (hp : p.Prime) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (hn : 0 < n)
    (hLarge : (2*(armModeRankMove M 1 : ℝ)+10)*n < (p : ℝ)^2)
    (hBad : p ∉ armHigherBad D M offset n)
    (deleted : List ℕ) (I : ArmHigherResidueCell) (ω j : ℕ)
    (hI : I ∈ armHigherResidueCells D M (p % armConductor D) ((p : ℚ)/n))
    (hω : ω < p) (hGood : (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted)
    (hlo : I.lo < (ω : ℚ)/n) (hhi : (ω : ℚ)/n < I.hi)
    (hVirtual : ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n (1/2) < 0)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (hHalf : t.1 = 1/2)
    (derivative : Bool) :
    let x : ℚ := (p : ℚ)/n
    let count := ⌊((j : ℚ)*x+armHigherCellMid I-armModeRankMove M 1+
      armModeRankMove M (1/2))/x+1-(1/2 : ℚ)⌋
    let c := if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2
    (2 : WithTop ℤ) ≤ v
      ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
        (translatedLownerPrefix t.1 c (t.2.1+if derivative then 1 else 0)
          (((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1) :
            K) -
        (p : K) *
          (translatedLownerPrefix (1/2) c (1+if derivative then 1 else 0) count :
            K)) := by
  let g : ℝ := (armModeRankMove M 1 : ℝ)
  have hgQ : 0 ≤ armModeRankMove M 1 := armModeRankMove_nonneg M hMode 1
  have hg : 0 ≤ g := by
    dsimp only [g]
    exact_mod_cast hgQ
  let u := p % armConductor D
  let x : ℚ := (p : ℚ)/n
  let z : ℤ := ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n (1/2)
  let m := z.natAbs
  let c : ℚ := if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2
  let count : ℤ := ⌊((j : ℚ)*x+armHigherCellMid I-armModeRankMove M 1+
    armModeRankMove M (1/2))/x+1-(1/2 : ℚ)⌋
  have hp2 : 2 < p := by
    by_contra hh
    have hpR : (p : ℝ) ≤ 2 := by exact_mod_cast (Nat.le_of_not_gt hh)
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpR0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    change (2*g+10)*(n : ℝ) < (p : ℝ)^2 at hLarge
    nlinarith
  have hodd : p % 2 = 1 := by
    have ho := hp.eq_two_or_odd
    rcases ho with he | ho
    · omega
    · exact ho
  have hH : armHigherOrder D = 2 := by
    rcases hSupport.2.2 t ht with hunit | hh
    · rw [hHalf] at hunit
      norm_num at hunit
    · exact hh.1
  have htOrder : t.2.1 = 1 := by
    rcases hSupport.2.2 t ht with hunit | hh
    · rw [hHalf] at hunit
      norm_num at hunit
    · exact hh.2.2
  have hz : z < 0 := hVirtual
  have hzabs : z = -(m : ℤ) := by
    dsimp only [m]
    have hh : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
    omega
  have hm : m ≤ armModeMoveAt M n 1 := by
    have hzm : z = -(m : ℤ) := hzabs
    dsimp only [z] at hzm
    omega
  have hmoveQ : (armModeMoveAt M n 1 : ℚ) ≤ armModeRankMove M 1*n :=
    Nat.floor_le (mul_nonneg hgQ (Nat.cast_nonneg n))
  have hmove : (armModeMoveAt M n 1 : ℝ) ≤ g*n := by
    dsimp only [g]
    exact_mod_cast hmoveQ
  have hArg (i : ℕ) (hi : i < m) : 2*i+1 < p^2 := by
    have hiNat : 2*i+1 ≤ 2*armModeMoveAt M n 1+1 := by omega
    have hiR : (2 : ℝ)*i+1 ≤ 2*armModeMoveAt M n 1+1 := by exact_mod_cast hiNat
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    change (2*g+10)*(n : ℝ) < (p : ℝ)^2 at hLarge
    have hr : (2 : ℝ)*i+1 < (p : ℝ)^2 := by nlinarith
    exact_mod_cast hr
  have hc0 : 0 ≤ v (t.2.2 : K) :=
    translatedLownerRat_integral hpv t.2.2
      (armHigherBad_term_units hBad hp ht).2.1
  have hc : 0 ≤ v (c : K) := by
    dsimp only [c]
    rw [htOrder]
    cases derivative <;> simpa using hc0
  have hx : 0 < x := div_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  let cut := armModeRankMove M 1-armModeRankMove M (1/2)+(1/2 : ℚ)*x
  have hcutMem : armHigherResidue x cut = 0 ∨
      armHigherResidue x cut ∈ armHigherResidueCuts D M x := by
    have hh := armHigherPrefixThreshold_cut D M 1 (by decide) hSupport x ht hx
    rw [hHalf, armHigherHalfPhase 1 (by decide)] at hh
    exact hh
  have hIbound := armHigherResidueCells_bounds D M u hx hI
  have hmidlo : I.lo < armHigherCellMid I := by
    dsimp only [armHigherCellMid]
    linarith only [hIbound.2.1]
  have hmidhi : armHigherCellMid I < I.hi := by
    dsimp only [armHigherCellMid]
    linarith only [hIbound.2.1]
  have hFloor := armHigherResidueCells_floor_const D M u hx hI hcutMem
    hlo hhi hmidlo hmidhi
  have hform (r : ℚ) :
      ((j : ℚ)*x+r-armModeRankMove M 1+armModeRankMove M (1/2))/x+1-(1/2 : ℚ) =
        (r-cut)/x+(((j : ℤ)+1 : ℤ) : ℚ) := by
    dsimp only [cut]
    push_cast
    field_simp [hx.ne']
    <;> ring
  have hCount : ⌊((j : ℚ)*x+(ω : ℚ)/n-armModeRankMove M 1+
      armModeRankMove M (1/2))/x+1-(1/2 : ℚ)⌋ = count := by
    dsimp only [count]
    rw [hform, hform, Int.floor_add_intCast, Int.floor_add_intCast, hFloor]
  have hcut (a : ℤ) : (p : ℚ)*((1/2 : ℚ)+a)-1/2 < -(m : ℚ) ↔ a < count := by
    have hh := armHigherNativePole_threshold D M hMode hSupport 1 (by decide)
      n p ω j deleted hn hp.pos hω hGood t ht a
    dsimp only at hh
    rw [hHalf, armHigherHalfPhase 1 (by decide), hCount] at hh
    have hzQ : (((j*p+ω : ℕ) : ℚ)-armModeMoveAt M n 1+armModeMoveAt M n (1/2)) =
        -(m : ℚ) := by
      have hzInt := hzabs
      dsimp only [z] at hzInt
      exact_mod_cast hzInt
    rw [hzQ] at hh
    exact hh
  have h := armHigherVirtualHalfPrefix_two_digits (v) p hp
    hpv hP c (if derivative then 1 else 0) m count hodd hc hArg hcut
  dsimp only [c] at h
  rw [htOrder] at h
  rw [hHalf, htOrder, hH]
  change (2 : WithTop ℤ) ≤ v
    ((p : K)^(2+if derivative then 1 else 0) *
      (translatedLownerPrefix (1/2) (if derivative then -(1 : ℚ)*t.2.2 else t.2.2)
        (1+if derivative then 1 else 0) z : K) -
      (p : K) *
        (translatedLownerPrefix (1/2) (if derivative then -(1 : ℚ)*t.2.2 else t.2.2)
          (1+if derivative then 1 else 0) count : K))
  rw [hzabs]
  exact h

theorem armHigherNativeVirtualHalf_digits (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (B : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p % armConductor D
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ (deleted : List ℕ) (I : ArmHigherResidueCell) (ω j : ℕ),
        I ∈ armHigherResidueCells D M u x → ω < p →
        (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted →
        I.lo < (ω : ℚ)/n → (ω : ℚ)/n < I.hi →
        j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
        ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n (1/2) < 0 →
        ∀ t ∈ D.collectedTerms, t.1 = 1/2 → ∀ derivative : Bool,
          let count := ⌊((j : ℚ)*x+armHigherCellMid I-armModeRankMove M 1+
            armModeRankMove M (1/2))/x+1-(1/2 : ℚ)⌋
          let c := if derivative then -(t.2.1 : ℚ)*t.2.2 else t.2.2
          (2 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
            ((p : GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0) *
              (translatedLownerPrefix t.1 c (t.2.1+if derivative then 1 else 0)
                (((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1) :
                GaussField.GaussK p Unit) -
              (p : GaussField.GaussK p Unit) *
                (translatedLownerPrefix (1/2) c (1+if derivative then 1 else 0) count :
                  GaussField.GaussK p Unit)) := by
  let L : ℝ := 2*(armModeRankMove M 1 : ℝ)+10
  have hMode : M.Covers D.shifts := hD.2.2.2.2.2 M hM
  have hg : (0 : ℝ) ≤ (armModeRankMove M 1 : ℝ) := by
    exact_mod_cast armModeRankMove_nonneg M hMode 1
  refine ⟨L, by dsimp [L]; positivity, ?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted I ω j hI hω hGood hlo hhi hSpan hVirtual t ht hHalf derivative
  have hp : p.Prime := Fact.out
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit) = 1 := by
    rw [(gaussVal_padicVal p Unit).nat p hp.pos, Nat.Prime.multiplicity_self]
    rfl
  exact armHigherNativeVirtualHalf_at (GaussField.gaussVal p Unit) D M hMode hSupport
    offset (armScale D k) p hp (gaussVal_padicVal p Unit) hP hn hLarge hBad
    deleted I ω j hI hω hGood hlo hhi hVirtual t ht hHalf derivative

set_option maxHeartbeats 800000 in
/-- Pointwise full-prefix estimate in the virtual negative-half range.
Every unit term is handled by the producer's positive-prefix theorem;
every half term is handled by the signed recurrence proved above. -/
theorem armHigherNativePrefix_virtual_at {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hMode : M.Covers D.shifts) (hSupport : armHigherStructuredSupport D)
    (offset n p B : ℕ) (hp : p.Prime) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (hn : 0 < n) (hBulk : (8*(armModePrimeEnd D M+B+2))^2*n < p^2)
    (hHalfBulk : (2*(armModeRankMove M 1 : ℝ)+10)*n < (p : ℝ)^2)
    (hConductor : p ∉ armConductorPrimes D) (hBad : p ∉ armHigherBad D M offset n)
    (deleted : List ℕ) (I : ArmHigherResidueCell) (ω j : ℕ)
    (hI : I ∈ armHigherResidueCells D M (p % armConductor D) ((p : ℚ)/n))
    (hω : ω < p) (hGood : (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted)
    (hlo : I.lo < (ω : ℚ)/n) (hhi : (ω : ℚ)/n < I.hi)
    (hSpan : j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p)
    (hVirtual : ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n (1/2) < 0)
    (derivative : Bool) :
    let u := p % armConductor D
    let x : ℚ := (p : ℚ)/n
    (2 : WithTop ℤ) ≤ v
      ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (j*p+ω) : K) -
        (armHigherPrefixDigit D M u x (armHigherCellMid I) j false derivative : K) -
        (p : K)*(armHigherPrefixDigit D M u x (armHigherCellMid I) j true derivative : K)) := by
  let u := p % armConductor D
  let x : ℚ := (p : ℚ)/n
  have hu : u.Coprime 2 := armHigherConductorClass_coprime_two D p hp hConductor
  have hTerm (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
      (2 : WithTop ℤ) ≤ v
        ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
          (armHigherNativePrefixTerm M n derivative (j*p+ω) t : K) -
          (armHigherPrefixTermDigit D M u x (armHigherCellMid I) j false derivative t : K) -
          (p : K)*(armHigherPrefixTermDigit D M u x (armHigherCellMid I) j true derivative t : K)) := by
    rcases hSupport.2.2 t ht with hUnit | ⟨hH, hHalf, hOrder⟩
    · have hEnd : 0 ≤ ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n t.1 := by
        rw [hUnit]
        omega
      have h := armHigherNativePositiveTerm_at v D M hMode hSupport n p ω j B deleted
        hn hp hpv hP hBulk hω hGood I hI hlo hhi hSpan t ht hEnd derivative
      simpa only [armHigherNativePrefixTerm, armHigherPrefixTermDigit_signed,
        Bool.false_eq_true, ite_false, Nat.sub_zero, Bool.true_eq, ite_true,
        apply_ite, Rat.cast_zero] using h
    · have h := armHigherNativeVirtualHalf_at v D M hMode hSupport offset n p hp hpv hP hn
        hHalfBulk hBad deleted I ω j hI hω hGood hlo hhi hVirtual t ht hHalf derivative
      have hzero : armHigherPrefixTermDigit D M u x (armHigherCellMid I) j false derivative t = 0 := by
        simpa only [Bool.false_eq_true, ite_false] using
          armHigherPrefixTermDigit_half D M u hu x (armHigherCellMid I) j false derivative
            t hHalf hOrder hH
      have hone := armHigherPrefixTermDigit_half D M u hu x (armHigherCellMid I) j true derivative
        t hHalf hOrder hH
      simp only [Bool.true_eq, ite_true] at hone
      rw [hzero, hone]
      simpa only [armHigherNativePrefixTerm, Rat.cast_zero, sub_zero] using h
  let f := armHigherNativePrefixTerm M n derivative (j*p+ω)
  let a := armHigherPrefixTermDigit D M u x (armHigherCellMid I) j false derivative
  let b := armHigherPrefixTermDigit D M u x (armHigherCellMid I) j true derivative
  let power : K := (p : K)^(armHigherOrder D+if derivative then 1 else 0)
  have hlin (xs : List (ℚ × ℕ × ℚ)) :
      power*((xs.map f).sum : K)-((xs.map a).sum : K)-(p : K)*((xs.map b).sum : K) =
        (xs.map fun t => power*(f t : K)-(a t : K)-(p : K)*(b t : K)).sum := by
    induction xs with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      rw [← ih]
      ring
  have hsum :
      (p : K)^(armHigherOrder D+if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (j*p+ω) : K) -
        (armHigherPrefixDigit D M u x (armHigherCellMid I) j false derivative : K) -
        (p : K)*(armHigherPrefixDigit D M u x (armHigherCellMid I) j true derivative : K) =
        (D.collectedTerms.map fun t => power*(f t : K)-(a t : K)-(p : K)*(b t : K)).sum := by
    rw [armHigherNativePrefix_sum_terms, armHigherPrefixDigit_sum_terms, armHigherPrefixDigit_sum_terms]
    exact hlin D.collectedTerms
  change (2 : WithTop ℤ) ≤ v
    ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
      (armHigherNativePrefix D M n derivative (j*p+ω) : K) -
      (armHigherPrefixDigit D M u x (armHigherCellMid I) j false derivative : K) -
      (p : K)*(armHigherPrefixDigit D M u x (armHigherCellMid I) j true derivative : K))
  rw [hsum]
  apply virtual_list_sum_bound v
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  exact hTerm t ht

/-- The full two-digit native prefix bound on the virtual negative-half
range, with exactly the original window hypotheses and no supplied estimate. -/
theorem armHigherNativePrefix_virtual_digits (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (B : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p % armConductor D
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ (deleted : List ℕ) (I : ArmHigherResidueCell) (ω j : ℕ),
        I ∈ armHigherResidueCells D M u x → ω < p →
        (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted →
        I.lo < (ω : ℚ)/n → (ω : ℚ)/n < I.hi →
        j*p+ω ≤ armModeMoveAt M n 1+n+2*armModeSuffixAt M n+B*p →
        ((j*p+ω : ℕ) : ℤ)-armModeMoveAt M n 1+armModeMoveAt M n (1/2) < 0 →
        ∀ derivative : Bool,
          (2 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
            ((p : GaussField.GaussK p Unit)^(armHigherOrder D+if derivative then 1 else 0) *
              (armHigherNativePrefix D M n derivative (j*p+ω) : GaussField.GaussK p Unit) -
              (armHigherPrefixDigit D M u x (armHigherCellMid I) j false derivative : GaussField.GaussK p Unit) -
              (p : GaussField.GaussK p Unit) *
                (armHigherPrefixDigit D M u x (armHigherCellMid I) j true derivative : GaussField.GaussK p Unit)) := by
  let C := (8*(armModePrimeEnd D M+B+2))^2
  let LH : ℝ := 2*(armModeRankMove M 1 : ℝ)+10
  let L : ℝ := max (C : ℝ) LH
  have hMode : M.Covers D.shifts := hD.2.2.2.2.2 M hM
  have hg : (0 : ℝ) ≤ (armModeRankMove M 1 : ℝ) := by
    exact_mod_cast armModeRankMove_nonneg M hMode 1
  have hLH : 0 < LH := by dsimp [LH]; positivity
  refine ⟨L, hLH.trans_le (le_max_right _ _), ?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted I ω j hI hω hGood hlo hhi hSpan hVirtual derivative
  have hp : p.Prime := Fact.out
  have hNat : C*armScale D k < p^2 := by
    have hR : (C : ℝ)*armScale D k < (p : ℝ)^2 :=
      (mul_le_mul_of_nonneg_right (le_max_left (C : ℝ) LH) (Nat.cast_nonneg _)).trans_lt hLarge
    exact_mod_cast hR
  have hHalf : LH*armScale D k < (p : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (le_max_right (C : ℝ) LH) (Nat.cast_nonneg _)).trans_lt hLarge
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit) = 1 := by
    rw [(gaussVal_padicVal p Unit).nat p hp.pos, Nat.Prime.multiplicity_self]
    rfl
  exact armHigherNativePrefix_virtual_at (GaussField.gaussVal p Unit) D M hMode hSupport
    offset (armScale D k) p B hp (gaussVal_padicVal p Unit) hP hn hNat hHalf hConductor hBad
    deleted I ω j hI hω hGood hlo hhi hSpan hVirtual derivative

#print axioms armHigherNativePrefix_virtual_at
#print axioms armHigherNativePrefix_virtual_digits

#print axioms armHigherNativeVirtualHalf_at

#print axioms armHigherNativeVirtualHalf_digits

#print axioms armHigherVirtualHalfPrefix_two_digits

#print axioms armHigherVirtualHalfPrefix_reflect
#print axioms armHigherNegativeHalfDigit_match

end CatalanCore.Uniform.Content.Generic.UR
