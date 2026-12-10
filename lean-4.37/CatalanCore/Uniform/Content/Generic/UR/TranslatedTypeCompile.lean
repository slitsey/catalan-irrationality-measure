module

public import CatalanCore.Uniform.Content.Generic.UR.TranslatedArmRank
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmMeasureNativeBase
public import Init.Data.Int.ToString
import all Init.Data.Repr

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL Filter

/-- CL04 T7. HOL's C5 compile of the design's own descriptor. -/
def _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign.compile
    (D : TranslatedArmDesign) : PointForm :=
  D.rankScheme.compile

/-- CL04 T7. The compile preserves the collected representation of the raw term list. -/
def _root_.CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign.canonical
    (D : TranslatedArmDesign) : TranslatedArmDesign :=
  { D with terms := D.collectedTerms }

private abbrev translatedTermKey (t : ℚ × ℕ × ℚ) : ℚ × ℕ := (t.1, t.2.1)

private theorem translatedEraseDups_distinct {α : Type*} [DecidableEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons]
    apply List.nodup_cons.mpr
    constructor
    · simp
    · exact translatedEraseDups_distinct (as.filter fun b => !(b == a))
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  
private theorem translatedEraseDups_fixed {α : Type*} [DecidableEq α] (xs : List α)
    (hxs : xs.Nodup) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs
    rw [List.eraseDups_cons]
    have hf : as.filter (fun b => !(b == a)) = as := by
      apply List.filter_eq_self.mpr
      intro b hb
      have hba : b ≠ a := by intro e; exact ha (e ▸ hb)
      simp [hba]
    rw [hf, ih htail]

private theorem translatedUniqueCoeff (ts : List (ℚ × ℕ × ℚ)) :
    (ts.map translatedTermKey).Nodup → ∀ t ∈ ts,
      ((ts.filter fun a => a.1 = t.1 ∧ a.2.1 = t.2.1).map fun a => a.2.2).sum = t.2.2 := by
  induction ts with
  | nil => simp
  | cons a as ih =>
    intro hkeys t ht
    have hn : translatedTermKey a ∉ as.map translatedTermKey ∧
        (as.map translatedTermKey).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using hkeys
    rcases List.mem_cons.mp ht with rfl | ht
    · have hf : as.filter (fun b => b.1 = t.1 ∧ b.2.1 = t.2.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have hne : ¬ (b.1 = t.1 ∧ b.2.1 = t.2.1) := by
          intro h
          exact hn.1 (List.mem_map.mpr ⟨b, hb,
            (show translatedTermKey b = translatedTermKey t from Prod.ext h.1 h.2)⟩)
        simpa only [decide_eq_true_eq] using hne
      simp only [List.filter_cons, and_self, decide_true, Bool.true_eq, if_true, List.map_cons,
        List.sum_cons, hf, List.map_nil, List.sum_nil, add_zero]
    · have hne : ¬ (a.1 = t.1 ∧ a.2.1 = t.2.1) := by
        intro h
        exact hn.1 (List.mem_map.mpr ⟨t, ht, (show translatedTermKey t = translatedTermKey a from Prod.ext h.1.symm h.2.symm)⟩)
      simpa [List.filter_cons, hne] using ih hn.2 t ht

private theorem translatedCollected_keys (D : TranslatedArmDesign) :
    (D.collectedTerms.map translatedTermKey).Nodup := by
  let keys := (D.terms.map translatedTermKey).eraseDups
  let emit := fun k : ℚ × ℕ => (k.1, k.2, D.toCauchy.netCoeff k.1 k.2)
  change (((keys.map emit).filter fun t => t.2.2 != 0).map translatedTermKey).Nodup
  rw [List.filter_map, List.map_map]
  change ((keys.filter fun k => (emit k).2.2 != 0).map id).Nodup
  rw [List.map_id]
  exact (translatedEraseDups_distinct _).filter _

/-- CL04 T7. Combining equal keys and removing zero coefficients is idempotent. -/
theorem translatedCanonical_collectedTerms (D : TranslatedArmDesign) :
    D.canonical.collectedTerms = D.collectedTerms := by
  let ts := D.collectedTerms
  have hn : (ts.map translatedTermKey).Nodup := translatedCollected_keys D
  have hcoeff : ∀ t ∈ ts, D.canonical.toCauchy.netCoeff t.1 t.2.1 = t.2.2 := by
    intro t ht
    exact translatedUniqueCoeff ts hn t ht
  change (((ts.map translatedTermKey).eraseDups.map fun key =>
    (key.1, key.2, D.canonical.toCauchy.netCoeff key.1 key.2)).filter fun t => t.2.2 != 0) = ts
  rw [translatedEraseDups_fixed _ hn, List.map_map]
  have hemit : ts.map (fun t =>
      (t.1, t.2.1, D.canonical.toCauchy.netCoeff t.1 t.2.1)) = ts := by
    conv_rhs => rw [← List.map_id ts]
    apply List.map_congr_left
    intro t ht
    dsimp only [id]
    rw [hcoeff t ht]
  change (ts.map (fun t => (t.1, t.2.1, D.canonical.toCauchy.netCoeff t.1 t.2.1))).filter (fun t => t.2.2 != 0) = ts
  rw [hemit]
  apply List.filter_eq_self.mpr
  intro t ht
  have hc : t.2.2 ≠ 0 := ((D.mem_collectedTerms_iff t.1 t.2.1 t.2.2).mp ht).2.2
  simpa only [bne_iff_ne] using hc


private def translatedDigitsValue : List Char → ℕ
  | [] => 0
  | c :: cs => (c.toNat - 48) * 10 ^ cs.length + translatedDigitsValue cs

private theorem translatedDigit_value (n : ℕ) (hn : n < 10) :
    (Nat.digitChar n).toNat - 48 = n := by
  interval_cases n <;> decide

private theorem translatedDigit_noSlash (n : ℕ) (hn : n < 10) :
    Nat.digitChar n ≠ '/' := by
  interval_cases n <;> decide

private theorem translatedDigitsCore_value (fuel n : ℕ) (ds : List Char) (hn : n < fuel) :
    translatedDigitsValue (Nat.toDigitsCore 10 fuel n ds) =
      n * 10 ^ ds.length + translatedDigitsValue ds := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.toDigitsCore]
    dsimp only
    by_cases hd : n / 10 = 0
    · rw [if_pos hd, translatedDigitsValue,
        translatedDigit_value _ (Nat.mod_lt _ (by decide))]
      have hs : n < 10 := by omega
      rw [Nat.mod_eq_of_lt hs]
    · have hnf : n / 10 < fuel := by
        have hlt := Nat.div_lt_self (by omega : 0 < n) (by decide : 1 < 10)
        omega
      rw [if_neg hd, ih _ _ hnf, translatedDigitsValue,
        translatedDigit_value _ (Nat.mod_lt _ (by decide))]
      simp only [List.length_cons, pow_succ]
      calc
        _ = (n / 10 * 10 + n % 10) * 10 ^ ds.length + translatedDigitsValue ds := by ring
        _ = _ := by rw [show n / 10 * 10 + n % 10 = n by omega]

private theorem translatedDigits_value (n : ℕ) :
    translatedDigitsValue (Nat.toDigits 10 n) = n := by
  simpa only [Nat.toDigits, translatedDigitsValue, List.length_nil, pow_zero, mul_one, add_zero]
    using translatedDigitsCore_value (n + 1) n [] (Nat.lt_succ_self n)

private theorem translatedDigits_inj {n m : ℕ}
    (h : Nat.toDigits 10 n = Nat.toDigits 10 m) : n = m := by
  have hv := congrArg translatedDigitsValue h
  simpa only [translatedDigits_value] using hv

private theorem translatedDigitsCore_noSlash (fuel n : ℕ) (ds : List Char)
    (hds : '/' ∉ ds) : '/' ∉ Nat.toDigitsCore 10 fuel n ds := by
  induction fuel generalizing n ds with
  | zero => exact hds
  | succ fuel ih =>
    rw [Nat.toDigitsCore]
    dsimp only
    have hd : Nat.digitChar (n % 10) ≠ '/' :=
      translatedDigit_noSlash _ (Nat.mod_lt _ (by decide))
    have hcons : '/' ∉ Nat.digitChar (n % 10) :: ds := by simp [hd.symm, hds]
    split
    · exact hcons
    · exact ih _ _ hcons

private theorem translatedDigits_noSlash (n : ℕ) : '/' ∉ Nat.toDigits 10 n :=
  translatedDigitsCore_noSlash (n + 1) n [] (by simp)

private theorem translatedDigits_take (n : ℕ) (cs : List Char) :
    (Nat.toDigits 10 n ++ '/' :: cs).takeWhile (fun c => c != '/') = Nat.toDigits 10 n := by
  rw [List.takeWhile_append_of_pos]
  · simp
  · intro c hc
    apply bne_iff_ne.mpr
    intro he
    exact translatedDigits_noSlash n (he ▸ hc)

private theorem translatedRat_chars (q : ℚ) (hq : 0 ≤ q) :
    (toString q).toList = if q.den = 1 then Nat.toDigits 10 q.num.toNat
      else Nat.toDigits 10 q.num.toNat ++ '/' :: Nat.toDigits 10 q.den := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hi : toString q.num = Nat.repr q.num.toNat := by
    rw [Int.toString_eq_repr, Int.repr_eq_ite, if_pos hn]
  change (if q.den = 1 then toString q.num
    else toString q.num ++ "/" ++ toString q.den).toList = _
  split_ifs with hd
  · simp only [hi, Nat.repr, String.toList_ofList]
  · have hnat : (toString q.den).toList = Nat.toDigits 10 q.den := by
      change (String.ofList (Nat.toDigits 10 q.den)).toList = _
      exact String.toList_ofList
    simp only [hi, Nat.repr, String.toList_append, String.toList_ofList, hnat,
      (show "/".toList = ['/'] by decide), List.append_assoc, List.singleton_append]

private theorem translatedRat_key_inj {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : toString a = toString b) : a = b := by
  have hc := congrArg String.toList hs
  rw [translatedRat_chars a ha, translatedRat_chars b hb] at hc
  have hpair : a.num.toNat = b.num.toNat ∧ a.den = b.den := by
    by_cases had : a.den = 1 <;> by_cases hbd : b.den = 1
    · simp only [had, hbd, if_true] at hc
      exact ⟨translatedDigits_inj hc, had.trans hbd.symm⟩
    · simp only [had, hbd, if_true, if_false] at hc
      have hslash : '/' ∈ Nat.toDigits 10 a.num.toNat := by rw [hc]; simp
      exact (translatedDigits_noSlash _ hslash).elim
    · simp only [had, hbd, if_true, if_false] at hc
      have hslash : '/' ∈ Nat.toDigits 10 b.num.toNat := by rw [← hc]; simp
      exact (translatedDigits_noSlash _ hslash).elim
    · simp only [had, hbd, if_false] at hc
      have ht := congrArg (List.takeWhile (fun c => c != '/')) hc
      rw [translatedDigits_take, translatedDigits_take] at ht
      have hn := translatedDigits_inj ht
      rw [ht] at hc
      have hd := (List.cons.inj (List.append_cancel_left hc)).2
      exact ⟨hn, translatedDigits_inj hd⟩
  have hnum : a.num = b.num := by
    calc
      a.num = (a.num.toNat : ℤ) := (Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)).symm
      _ = (b.num.toNat : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hpair.1
      _ = b.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hb)
  calc
    a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    _ = (b.num : ℚ) / (b.den : ℚ) := by rw [hnum, hpair.2]
    _ = b := Rat.num_div_den b


private def translatedMoveOfField? (shifts : List ℚ) (field : String × Param) : Option (ℚ × ℚ) := do
  let s ← shifts.find? fun q => toString q == field.1
  let g ← field.2.toRat?
  pure (s, g)

private def translatedModeOfParams? (shifts : List ℚ) (ps : List (String × Param)) :
    Option TranslatedArmMode := do
  let suffix ← lookupParam ps "a" >>= Param.toRat?
  let fields ← match lookupParam ps "arm_moves" with
    | some (.dict fields) => some fields
    | _ => none
  let moves ← fields.mapM (translatedMoveOfField? shifts)
  pure ⟨suffix, moves⟩

private def translatedModeOfParam? (shifts : List ℚ) : Param → Option TranslatedArmMode
  | .dict fields => translatedModeOfParams? shifts fields
  | _ => none

/-- CL04 T7. Recover the C5 design with collected terms, preserving the declared mode list. -/
def translatedDesignOfPoint? (P : PointForm) : Option TranslatedArmDesign := do
  let terms ← P.cauchyTerms
  let rule ← P.rules.find? fun r => r.rule == "loewner_cell"
  let shifts := (terms.map Prod.fst).eraseDups
  let first ← translatedModeOfParams? shifts rule.params
  let rest ← match lookupParam rule.params "modes" with
    | some (.list modes) => modes.mapM (translatedModeOfParam? shifts)
    | _ => none
  let stride ← lookupParam rule.params "stride" >>= Param.toNat?
  let depth ← lookupParam rule.params "depth" >>= Param.toNat?
  pure ⟨terms, first :: rest, stride, depth⟩

private theorem translatedShift_find (shifts : List ℚ) :
    (∀ q ∈ shifts, 0 ≤ q) → ∀ s ∈ shifts,
      shifts.find? (fun q => toString q == toString s) = some s := by
  induction shifts with
  | nil => simp
  | cons a as ih =>
    intro hpos s hs
    by_cases he : a = s
    · subst a
      simp
    · have hk : toString a ≠ toString s := fun h =>
        he (translatedRat_key_inj (hpos a List.mem_cons_self) (hpos s hs) h)
      have htail : s ∈ as := (List.mem_cons.mp hs).resolve_left (Ne.symm he)
      have hp : ∀ q ∈ as, 0 ≤ q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
      simpa [List.find?_cons, hk] using ih hp s htail

private theorem translatedMove_decode (shifts : List ℚ) (hpos : ∀ q ∈ shifts, 0 ≤ q)
    (a : ℚ × ℚ) (ha : a.1 ∈ shifts) :
    translatedMoveOfField? shifts (toString a.1, .rat a.2) = some a := by
  simp [translatedMoveOfField?, translatedShift_find shifts hpos a.1 ha, Param.toRat?]

private theorem translatedMoves_decode (shifts : List ℚ) (hpos : ∀ q ∈ shifts, 0 ≤ q)
    (moves : List (ℚ × ℚ)) :
    (∀ a ∈ moves, a.1 ∈ shifts) →
      (moves.map fun a => (toString a.1, Param.rat a.2)).mapM
        (translatedMoveOfField? shifts) = some moves := by
  induction moves with
  | nil => simp
  | cons a as ih =>
    intro hmem
    have ha := translatedMove_decode shifts hpos a (hmem a List.mem_cons_self)
    have ht := ih (fun b hb => hmem b (List.mem_cons_of_mem _ hb))
    simp [List.mapM_cons, ha, ht]

private theorem translatedMode_decode (shifts : List ℚ) (hpos : ∀ q ∈ shifts, 0 ≤ q)
    (M : TranslatedArmMode) (hM : M.Covers shifts) (extra : List (String × Param)) :
    translatedModeOfParams? shifts (M.holGeometry ++ extra) = some M := by
  have hm := translatedMoves_decode shifts hpos M.armMoves (fun a ha => (hM.2.2 a ha).1)
  simp [translatedModeOfParams?, TranslatedArmMode.holGeometry, lookupParam,
    Param.toRat?, hm]

private theorem translatedModes_decode (shifts : List ℚ) (hpos : ∀ q ∈ shifts, 0 ≤ q)
    (modes : List TranslatedArmMode) :
    (∀ M ∈ modes, M.Covers shifts) →
      (modes.map fun M => Param.dict M.holGeometry).mapM
        (translatedModeOfParam? shifts) = some modes := by
  induction modes with
  | nil => simp
  | cons M Ms ih =>
    intro hmem
    have hm := translatedMode_decode shifts hpos M (hmem M List.mem_cons_self) []
    have ht := ih (fun N hN => hmem N (List.mem_cons_of_mem _ hN))
    have hm' : translatedModeOfParams? shifts M.holGeometry = some M := by
      simpa only [List.append_nil] using hm
    simp [List.mapM_cons, translatedModeOfParam?, hm', ht]

/-- CL04 T7. The C5 descriptor determines the canonical collected design on the full guard. -/
theorem translatedDesignOfPoint?_compile (D : TranslatedArmDesign) (hD : D.Covers) :
    translatedDesignOfPoint? D.compile = some D.canonical := by
  have hpos : ∀ q ∈ D.shifts, 0 ≤ q := by
    intro q hq
    change q ∈ (D.collectedTerms.map Prod.fst).eraseDups at hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hq)
    exact (hD.2.2.2.1 t ht).1.le
  have hrest : ∀ modes, modes = D.modes.drop 1 →
      (modes.map fun M => Param.dict M.holGeometry).mapM
        (translatedModeOfParam? D.shifts) = some modes := by
    intro modes hm
    apply translatedModes_decode D.shifts hpos modes
    intro M hM
    apply hD.2.2.2.2.2 M
    rw [hm] at hM
    exact List.mem_of_mem_drop hM
  cases hm : D.modes with
  | nil => exact (hD.2.2.1 hm).elim
  | cons M Ms =>
    have hM : M.Covers D.shifts := hD.2.2.2.2.2 M (by simp [hm])
    have hfirst := translatedMode_decode D.shifts hpos M hM
      [("modes", .list (Ms.map fun N => Param.dict N.holGeometry)),
        ("stride", .int D.stride), ("depth", .int D.depth)]
    have htail := hrest Ms (by simp [hm])
    unfold translatedDesignOfPoint? TranslatedArmDesign.compile
      TranslatedArmDesign.rankScheme CauchyScheme.compile
    rw [cauchyTerms_cauchyFrame]
    simp [hm, cauchyFrame, lookupParam, TranslatedArmMode.holGeometry,
      Param.toNat?, TranslatedArmDesign.canonical, TranslatedArmDesign.shifts]
    simp [TranslatedArmDesign.shifts, TranslatedArmMode.holGeometry] at hfirst htail
    rw [hfirst, htail]
    rfl


/-- The class D members at size `n`: every mode and every legal paired deletion list. -/
def translatedMembers (D : TranslatedArmDesign) (n : ℕ) : List (TranslatedArmMode × List ℕ) :=
  D.modes.flatMap fun M =>
    ((List.range n).sublists.filter fun del => del.length ≤ D.depth).map fun del => (M, del)

/-- The least native determinant valuation over all members at size `n`. -/
noncomputable def translatedValuation (D : TranslatedArmDesign) (n p : ℕ) : WithTop ℤ :=
  (translatedMembers D n).foldr (fun m acc => min (armNativeValuation D m.1 n m.2 p) acc) ⊤

/-- The computable largest mode prime end, with the statement's positive default. -/
def translatedWindow (D : TranslatedArmDesign) : ℚ :=
  ((D.modes.map fun M => armModePrimeEnd D M).foldr max 1 : ℕ)

/-- CL04 T7. The assembly uses this as `translatedLaw.scale_tendsto`. -/
theorem translatedScale_tendsto (D : TranslatedArmDesign) (hD : D.Covers) :
    Tendsto (armScale D) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with k hk
  change b ≤ D.stride * (k + 1)
  exact hk.trans ((Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hD.1))

private theorem translatedFold_member_le {α : Type*} (f : α → WithTop ℤ) (xs : List α) :
    ∀ a ∈ xs, xs.foldr (fun b acc => min (f b) acc) ⊤ ≤ f a := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih a ha)

private theorem translatedNative_deletions (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (I J : List ℕ) (hmem : ∀ t, t ∈ I ↔ t ∈ J)
    {K : Type*} [Field K] (x : K) :
    armNativeFrame D M n I x = armNativeFrame D M n J x := by
  have hcore : coreSet n I = coreSet n J := by
    unfold coreSet
    congr 1
    apply Finset.filter_congr
    intro t _
    exact not_congr (hmem t)
  have hrows : rowSet n (armModeSuffixAt M n) I = rowSet n (armModeSuffixAt M n) J := by
    simp only [rowSet, hcore]
  have hcols : colSet n (armModeSuffixAt M n) I = colSet n (armModeSuffixAt M n) J := by
    simp only [colSet, hcore]
  let data := { st : Finset ℤ × Finset ℤ // st.2.card = st.1.card }
  let lift (a : data) : CauchyFrame K :=
    CauchyFrame.ofRat (RatData.ofTerms (armModeTermsAt D M n))
      (x - (armModeOffsetAt D M n : K)) 0 (fun _ => 1)
      (a.val.1.orderEmbOfFin (k := a.val.1.card) rfl)
      (a.val.2.orderEmbOfFin (k := a.val.1.card) a.property)
      (a.val.1.orderEmbOfFin (k := a.val.1.card) rfl).injective
      (a.val.2.orderEmbOfFin (k := a.val.1.card) a.property).injective
  let a : data := ⟨(rowSet n (armModeSuffixAt M n) I, colSet n (armModeSuffixAt M n) I),
    (colSet_card n (armModeSuffixAt M n) I).trans (rowSet_card n (armModeSuffixAt M n) I).symm⟩
  let b : data := ⟨(rowSet n (armModeSuffixAt M n) J, colSet n (armModeSuffixAt M n) J),
    (colSet_card n (armModeSuffixAt M n) J).trans (rowSet_card n (armModeSuffixAt M n) J).symm⟩
  have hab : a = b := Subtype.ext (Prod.ext hrows hcols)
  exact congrArg lift hab

/-- CL04 T8: the least-member valuation supplies CS12's coefficient score for every legal member. -/
theorem translated_family_score (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) (n : ℕ) (deleted : List ℕ) (hlen : deleted.length ≤ D.depth)
    (hdel : ∀ t ∈ deleted, t < n) (p j : ℕ) (hp : p.Prime)
    (hj : (armMemberPolynomial D M n deleted).coeff j ≠ 0) :
    translatedValuation D n p ≤
      (padicValRat p ((armMemberPolynomial D M n deleted).coeff j) : WithTop ℤ) := by
  let J := (List.range n).filter fun t => t ∈ deleted
  have hmem : ∀ t, t ∈ J ↔ t ∈ deleted := by
    intro t
    simp only [J, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun ht => ⟨hdel t ht, ht⟩⟩
  have hnodup : J.Nodup := List.nodup_range.filter _
  have hsets : J.toFinset = deleted.toFinset := by
    ext t
    simpa only [List.mem_toFinset] using hmem t
  have hlength : J.length ≤ D.depth := by
    calc
      J.length = J.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ = deleted.toFinset.card := congrArg Finset.card hsets
      _ ≤ deleted.length := List.toFinset_card_le deleted
      _ ≤ D.depth := hlen
  have hmember : (M, J) ∈ translatedMembers D n := by
    apply List.mem_flatMap.mpr
    refine ⟨M, hM, List.mem_map.mpr ⟨J, ?_, rfl⟩⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_sublists.mpr List.filter_sublist, by simpa only [decide_eq_true_eq] using hlength⟩
  have hmin : translatedValuation D n p ≤ armNativeValuation D M n J p :=
    translatedFold_member_le (fun m : TranslatedArmMode × List ℕ =>
      armNativeValuation D m.1 n m.2 p) (translatedMembers D n) (M, J) hmember
  letI : Fact p.Prime := ⟨hp⟩
  have hframe := translatedNative_deletions D M n J deleted hmem (betaGaussX p)
  have hval : armNativeValuation D M n J p = armNativeValuation D M n deleted p := by
    simp only [armNativeValuation, dif_pos hp]
    rw [hframe]
  exact (hmin.trans_eq hval).trans (arm_member_coefficient_valuation D M n deleted p j hp hj)


end CatalanCore.Uniform.Content.Generic.UR
