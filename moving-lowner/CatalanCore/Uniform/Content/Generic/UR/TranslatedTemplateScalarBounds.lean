module

public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateCounted
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherCandidates
public import CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeDigitsRead
public import Mathlib.Topology.Instances.Rat
public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSupport
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprWindowRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprPrimeMatch
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSupport
import all CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmHigher

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL MeasureTheory Set
open scoped Classical

private theorem scalarNatFold_le_iff {α : Type*} (xs : List α) (f : α → ℕ) (a b : ℕ) :
    xs.foldl (fun n t => max n (f t)) a ≤ b ↔ a ≤ b ∧ ∀ t ∈ xs, f t ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons t ts ih => simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]; aesop

private theorem scalarOrder_member (D : TranslatedArmDesign) (t : ℚ × ℕ × ℚ)
    (ht : t ∈ D.collectedTerms) : t.2.1 ≤ armHigherOrder D := by
  exact ((scalarNatFold_le_iff D.collectedTerms (fun t => t.2.1) 0 _).mp le_rfl).2 t ht

private theorem scalarClass_depth (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    lownerTermDepth (lownerArmClass D M u).terms = armHigherOrder D := by
  let a := lownerArmClass D M u
  have hUpper : lownerTermDepth a.terms ≤ armHigherOrder D := by
    rw [lownerTermDepth_le_iff]
    intro src hs
    let pick (t : ℚ × ℕ × ℚ) : Option LownerHurwitzTerm :=
      (a.heads.find? fun h => h.shift == t.1).map fun h => ⟨h.label,h.phase,t.2.1,t.2.2⟩
    have he : a.terms = D.collectedTerms.filterMap pick := by
      dsimp only [a, pick]
      rw [lownerArmClass]
    rw [he] at hs
    obtain ⟨t,ht,hp⟩ := List.mem_filterMap.mp hs
    cases hf : a.heads.find? (fun h => h.shift == t.1) with
    | none => simp [pick,hf] at hp
    | some head =>
      have hsrc : (⟨head.label,head.phase,t.2.1,t.2.2⟩ : LownerHurwitzTerm) = src := by
        simpa only [pick,hf,Option.map_some,Option.some.injEq] using hp
      rw [← hsrc]
      exact scalarOrder_member D t ht
  apply le_antisymm hUpper
  change D.collectedTerms.foldl (fun n t => max n t.2.1) 0 ≤ lownerTermDepth a.terms
  rw [scalarNatFold_le_iff]
  exact ⟨Nat.zero_le _, fun t ht => armClass_collected_order_le D M u t ht⟩

private theorem scalarSimple_order (D : TranslatedArmDesign) (hD : D.Covers)
    (h : D.collectedTerms.all (fun t => t.2.1 == 1) = true) : armHigherOrder D = 1 := by
  have hs : ∀ t ∈ D.collectedTerms, t.2.1 = 1 := by
    intro t ht
    exact beq_iff_eq.mp ((List.all_eq_true.mp h) t ht)
  apply le_antisymm
  · unfold armHigherOrder
    rw [scalarNatFold_le_iff]
    exact ⟨by omega, fun t ht => (hs t ht).le⟩
  · obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil D.collectedTerms hD.2.1
    simpa only [hs t ht] using scalarOrder_member D t ht

private theorem scalarClass_lower (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    armModeRankSuffix M ≤ (lownerArmClass D M u).lowerEnd := by
  simp only [LownerArmClass.lowerEnd,lownerArmClass]
  exact max_foldl_ge_start _ _ _

private theorem scalarFold_member {α : Type*} (f : α → ℚ) (xs : List α) (b : ℚ)
    (t : α) (ht : t ∈ xs) : f t ≤ xs.foldl (fun n a => max n (f a)) b := by
  induction xs generalizing b with
  | nil => simp at ht
  | cons a xs ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (le_max_right _ _).trans (max_foldl_ge_start f xs (max b (f t)))
    · exact ih (max b (f a)) ht

private theorem scalarClass_upper (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) (u : ℕ) :
    armModeRankSuffix M ≤ (lownerArmClass D M u).upperEnd := by
  have hm := hD.2.2.2.2.2 M hM
  have hs := armModeRankSuffix_pos M hm
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil D.collectedTerms hD.2.1
  have hshift : t.1 ∈ D.shifts := by
    simp only [TranslatedArmDesign.shifts,List.mem_eraseDups,List.mem_map]
    exact ⟨t,ht,rfl⟩
  obtain ⟨i,hi⟩ := armHead_mem D M u t.1 hshift
  let head : LownerArmHead := ⟨i+2,t.1,(lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den,
    armModeRankMove M t.1⟩
  have hh : head ∈ (lownerArmClass D M u).heads := hi
  obtain ⟨hp,hq⟩ := lownerLambdaPoleIndex_bounds t.1 u
  have hd : (0 : ℚ) < t.1.den := by exact_mod_cast t.1.den_pos
  have hphase : 0 < head.phase := div_pos (by exact_mod_cast hp) hd
  have hphase1 : head.phase ≤ 1 := by
    change (lownerLambdaPoleIndex t.1 u : ℚ)/t.1.den ≤ 1
    apply (div_le_iff₀ hd).mpr
    simpa only [one_mul] using (show (lownerLambdaPoleIndex t.1 u : ℚ) ≤ t.1.den by exact_mod_cast hq)
  have hmove := armModeRankMove_nonneg M hm t.1
  have hle : armModeRankSuffix M ≤ ((lownerArmClass D M u).upper + head.move)/head.phase := by
    apply (le_div_iff₀ hphase).mpr
    have hmul := mul_le_of_le_one_right hs.le hphase1
    simp only [LownerArmClass.upper,lownerArmClass,head,armModeRankSuffix] at *
    linarith
  exact hle.trans (scalarFold_member _ _ 0 head hh)

private theorem scalarDensity_zero (ts : List GuardedAffineInterval) (x : ℝ)
    (h : ∀ t ∈ ts, x ≤ (t.lower : ℝ)) : guardedAffineDensity .direct ts x = 0 := by
  unfold guardedAffineDensity
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  have hn : x ∉ Ioo (t.lower : ℝ) (t.upper : ℝ) := fun hh => (not_lt_of_ge (h t ht)) hh.1
  simp [GuardedAffineInterval.density,GuardedCoordinate.physicalWindow,hn]

private theorem scalarLow_at (upper debit : ℚ) (x : ℝ) (hx : 0 < x)
    (hu : x < (upper : ℝ)) :
    (GuardedAffineInterval.mk 0 upper debit 0).density .direct x = (debit : ℝ) := by
  have hp : 0 < upper := Rat.cast_pos.mp (hx.trans hu)
  simp [GuardedAffineInterval.density,GuardedCoordinate.physicalWindow,hp,hx,hu]

private theorem scalarSimple_near (a : LownerArmClass) (x : ℝ) (hx : 0 < x)
    (hlo : x < (a.lowerEnd : ℝ)) :
    guardedAffineDensity .direct a.simpleTerms x = (-2*(1+a.sigma) : ℚ) := by
  unfold LownerArmClass.simpleTerms
  dsimp only
  rw [lownerArmIndicesTerms_eq_reference]
  change (GuardedAffineInterval.mk 0 a.lowerEnd (-2*(1+a.sigma)) 0).density .direct x +
    guardedAffineDensity .direct
      ((lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []).flatMap fun i =>
        lownerArmIndexTerms (-2*(1+a.sigma)) i i.groups a.periods
          (a.heads.map LownerArmHead.label) a.prefixes) x = _
  rw [scalarLow_at _ _ x hx hlo]
  suffices hz : guardedAffineDensity .direct
      ((lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []).flatMap fun i =>
        lownerArmIndexTerms (-2*(1+a.sigma)) i i.groups a.periods
          (a.heads.map LownerArmHead.label) a.prefixes) x = 0 by rw [hz,add_zero]
  apply scalarDensity_zero
  intro t ht
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
  have he := armIndexTerm_endpoints _ _ _ _ i hi _ _ _ _ _ t ht
  exact hlo.le.trans (Rat.cast_le.mpr he.1)

private theorem scalarHigher_near (a : LownerArmClass) (x : ℝ) (hx : 0 < x)
    (hlo : x < (a.lowerEnd : ℝ)) (hhi : x < (a.upperEnd : ℝ)) :
    guardedAffineDensity .direct a.higherTerms x =
      (-((lownerTermDepth a.terms : ℚ)+1)*(1+a.sigma) : ℚ) := by
  rw [a.higherTerms_eq_reference]
  unfold LownerArmClass.higherTermsReference
  dsimp only
  change (GuardedAffineInterval.mk 0 (min a.lowerEnd a.upperEnd)
      (-((lownerTermDepth a.terms:ℚ)+1)*(1+a.sigma)) 0).density .direct x + _ = _
  rw [scalarLow_at _ _ x hx (by simpa only [Rat.cast_min] using lt_min hlo hhi)]
  rw [add_eq_left]
  apply scalarDensity_zero
  intro t ht
  obtain ⟨⟨mask,js⟩,hg,ht⟩ := List.mem_flatMap.mp ht
  dsimp only at ht
  split at ht
  · simp at ht
  · obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
    have him := lownerReachGroups_mem _ (mask,js) i hg hi
    obtain ⟨hv,hLow,_,_⟩ := lownerLiveIndices_band_bounds _ _ _ _ i him
    unfold lownerArmIndexTerms at ht
    have hb := lownerWinningTerms_bounds i.band _ hv t ht
    exact hlo.le.trans (Rat.cast_le.mpr (hLow.trans hb.1))

private theorem scalarCounted_near (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) (u : ℕ) (x : ℝ)
    (hx : 0 < x) (hsmall : x < (armModeRankSuffix M : ℝ)) :
    armModeDensity D M (u : ZMod (armConductor D)) x =
      -(((armHigherOrder D : ℝ)+1)*(1+(armModeRankSuffix M : ℝ))) := by
  let v := (u : ZMod (armConductor D)).val
  have hlo := hsmall.trans_le (Rat.cast_le.mpr (scalarClass_lower D M v))
  have hhi := hsmall.trans_le (Rat.cast_le.mpr (scalarClass_upper D hD M hM v))
  unfold armModeDensity armModeClassTerms
  dsimp only
  split
  · rename_i hs
    have h := scalarSimple_near (lownerArmClass D M v) x hx hlo
    rw [scalarSimple_order D hD hs]
    simpa only [v,lownerArmClass,armModeRankSuffix,Rat.cast_mul,Rat.cast_neg,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one, Nat.cast_one,neg_mul,one_add_one_eq_two] using h
  · have h := scalarHigher_near (lownerArmClass D M v) x hx hlo hhi
    rw [scalarClass_depth D M v] at h
    simpa only [v,lownerArmClass,armModeRankSuffix,Rat.cast_mul,Rat.cast_neg,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,neg_mul] using h

private theorem scalarWeighted_floor (debit : ℚ) (cs : List LownerArmWindowCount)
    (count : LownerArmWindowCount → ℕ) (x : ℝ)
    (hw : ∀ c ∈ cs, 0 ≤ (c.weight.u : ℝ) + (c.weight.v : ℝ)*x) :
    (debit : ℝ) ≤ ((lownerArmWeighted debit cs count).u : ℝ) +
      ((lownerArmWeighted debit cs count).v : ℝ)*x := by
  have h (xs : List LownerArmWindowCount) (a : Form)
      (hx : ∀ c ∈ xs, 0 ≤ (c.weight.u : ℝ) + (c.weight.v : ℝ)*x) :
      (a.u : ℝ)+(a.v : ℝ)*x ≤
        ((xs.foldl (fun total c =>
          (⟨total.u+(count c:ℚ)*c.weight.u,total.v+(count c:ℚ)*c.weight.v⟩ : Form)) a).u : ℝ) +
        ((xs.foldl (fun total c =>
          (⟨total.u+(count c:ℚ)*c.weight.u,total.v+(count c:ℚ)*c.weight.v⟩ : Form)) a).v : ℝ)*x := by
    induction xs generalizing a with
    | nil => exact le_rfl
    | cons c xs ih =>
      rw [List.foldl_cons]
      have hNext := ih (⟨a.u+(count c:ℚ)*c.weight.u,a.v+(count c:ℚ)*c.weight.v⟩ : Form)
        (fun d hd => hx d (List.mem_cons_of_mem _ hd))
      have hPos := mul_nonneg (show (0:ℝ) ≤ (count c : ℝ) by positivity)
        (hx c List.mem_cons_self)
      push_cast at hNext ⊢
      nlinarith
  simpa only [lownerArmWeighted,Rat.cast_zero,mul_zero,zero_mul,add_zero] using h cs ⟨debit,0⟩ hw

private theorem scalarRetained_mem (fs xs : List Form) (f : Form)
    (hf : f ∈ xs.foldl (fun acc g => if acc.any (lownerSameForm g) then acc else g::acc) fs) :
    f ∈ fs ∨ f ∈ xs := by
  induction xs generalizing fs with
  | nil => exact Or.inl hf
  | cons g xs ih =>
    rw [List.foldl_cons] at hf
    rcases ih _ hf with h | h
    · split at h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem scalarCandidate_floor (debit : ℚ) (cs : List LownerArmWindowCount)
    (x : ℝ) (hw : ∀ c ∈ cs, 0 ≤ (c.weight.u : ℝ)+(c.weight.v : ℝ)*x)
    (f : Form) (hf : f ∈ lownerArmCandidateForms debit cs) :
    (debit : ℝ) ≤ (f.u : ℝ)+(f.v : ℝ)*x := by
  unfold lownerArmCandidateForms at hf
  have h := (scalarRetained_mem [] _ f (List.mem_reverse.mp hf)).resolve_left (by simp)
  rcases List.mem_cons.mp h with rfl | h
  · exact scalarWeighted_floor debit cs _ x hw
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact scalarWeighted_floor debit cs _ x hw
    · split at h
      · rw [List.mem_singleton] at h
        subst h
        exact scalarWeighted_floor debit cs _ x hw
      · simp at h

private theorem scalarGoodRat (S : Finset ℚ) (U : Set ℝ) (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ q : ℚ, q ∉ S ∧ (q : ℝ) ∈ U := by
  classical
  have hd : Dense (Set.range (fun q : ℚ => (q : ℝ)) \ (S.image (fun q : ℚ => (q : ℝ)) : Set ℝ)) :=
    Rat.denseRange_cast.sdiff_finset _
  obtain ⟨y, ⟨⟨q,rfl⟩,hq⟩,hy⟩ := hd.exists_mem_open hU hne
  refine ⟨q,fun h => hq ?_,hy⟩
  exact Finset.mem_image.mpr ⟨q,h,rfl⟩

private theorem scalarActiveOpen (ts : List GuardedAffineInterval) :
    IsOpen {x : ℝ | ∀ t ∈ ts, (t.lower : ℝ) < x ∧ x < (t.upper : ℝ)} := by
  induction ts with
  | nil => simpa using isOpen_univ
  | cons t ts ih =>
    simpa only [List.forall_mem_cons,Set.inter_def,Set.mem_Ioo,Set.mem_setOf_eq] using (isOpen_Ioo.inter ih)

private theorem scalarFilterMono {α : Type*} (xs : List α) (p q : α → Bool)
    (h : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at ha ⊢ <;> omega

private theorem scalarActive_real_le_one (ts : List GuardedAffineInterval) (S : Finset ℚ)
    (hr : ∀ q : ℚ, 0 < q → q ∉ S →
      (ts.filter (fun t => decide (t.lower < q ∧ q < t.upper))).length ≤ 1)
    (x : ℝ) (hx : 0 < x) :
    (ts.filter (fun t => decide ((t.lower : ℝ) < x ∧ x < (t.upper : ℝ)))).length ≤ 1 := by
  classical
  let active := ts.filter fun t => decide ((t.lower : ℝ) < x ∧ x < (t.upper : ℝ))
  let U := {y : ℝ | 0 < y ∧ ∀ t ∈ active, (t.lower : ℝ) < y ∧ y < (t.upper : ℝ)}
  have hU : IsOpen U := isOpen_Ioi.inter (scalarActiveOpen active)
  have hAt : x ∈ U := ⟨hx,fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2⟩
  obtain ⟨q,hq,hAtq⟩ := scalarGoodRat S U hU ⟨x,hAt⟩
  have hLen := hr q (Rat.cast_pos.mp hAtq.1) hq
  apply le_trans (scalarFilterMono ts _ _ ?_) hLen
  intro t ht hp
  have h := hAtq.2 t (List.mem_filter.mpr ⟨ht,hp⟩)
  exact decide_eq_true (by exact_mod_cast h)

private theorem scalarAffine_real_floor (ts : List GuardedAffineInterval) (S : Finset ℚ)
    (L : ℝ)
    (hr : ∀ q : ℚ, 0 < q → q ∉ S → ∀ t ∈ ts, t.lower < q → q < t.upper →
      L ≤ (t.intercept : ℝ) + (t.slope : ℝ)*(q : ℝ))
    (x : ℝ) (hx : 0 < x) (t : GuardedAffineInterval) (ht : t ∈ ts)
    (hl : (t.lower : ℝ) < x) (hu : x < (t.upper : ℝ)) :
    L ≤ (t.intercept : ℝ)+(t.slope : ℝ)*x := by
  classical
  by_contra! hn
  let U := {y : ℝ | 0 < y ∧ ((t.lower : ℝ) < y ∧ y < (t.upper : ℝ)) ∧
    (t.intercept : ℝ)+(t.slope : ℝ)*y < L}
  have hf : Continuous (fun y : ℝ => (t.intercept : ℝ)+(t.slope : ℝ)*y) := by fun_prop
  have hU : IsOpen U := isOpen_Ioi.inter (isOpen_Ioo.inter (isOpen_lt hf continuous_const))
  obtain ⟨q,hq,hAtq⟩ := scalarGoodRat S U hU ⟨x,hx,⟨hl,hu⟩,hn⟩
  have h := hr q (Rat.cast_pos.mp hAtq.1) hq t ht
    (Rat.cast_lt.mp hAtq.2.1.1) (Rat.cast_lt.mp hAtq.2.1.2)
  exact (not_lt_of_ge h) hAtq.2.2

private theorem scalarFilterUnique {α : Type*} (xs : List α) (hn : xs.Nodup)
    (p : α → Bool)
    (hu : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a = b) :
    (xs.filter p).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hna,hn⟩ := List.nodup_cons.mp hn
    have ht := ih hn (fun b hb c hc => hu b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))
    cases hp : p a with
    | false => simpa [hp] using ht
    | true =>
      have hz : xs.filter p = [] := List.filter_eq_nil_iff.mpr (fun b hb hpb => by
        have he := hu a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hp hpb
        exact hna (he ▸ hb))
      simp [hp,hz]

private theorem scalarFilterMapCount {α β : Type*} (xs : List α) (f : α → Option β)
    (p : α → Bool) (q : β → Bool)
    (h : ∀ a ∈ xs, ∀ b, f a = some b → q b = true → p a = true) :
    ((xs.filterMap f).filter q).length ≤ (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hf : f a with
    | none =>
      cases hp : p a <;> simp [hf,hp] at * <;> omega
    | some b =>
      have ha := h a List.mem_cons_self b hf
      cases hq : q b <;> cases hp : p a <;> simp [hf,hq,hp] at * <;> omega

private theorem scalarWinnerEmit_data (b : LownerIndexBand) (hb : b.Valid)
    (fs : List Form) (a : ℕ × Form) (x : ℝ) (t : GuardedAffineInterval)
    (he : armWinnerEmit b fs a = some t)
    (hx : (t.lower : ℝ) < x ∧ x < (t.upper : ℝ)) :
    armBandAt b x ∧ armWinnerLaw fs x a ∧
      t.intercept = a.2.u ∧ t.slope = a.2.v := by
  unfold armWinnerEmit at he
  cases hw : lownerWinningBand a.1 a.2 b (armOrderedForms fs) with
  | none => simp [hw] at he
  | some active =>
    have ht : (⟨active.interval.lower.toRat,active.interval.upper.toRat,a.2.u,a.2.v⟩ : GuardedAffineInterval) = t := by
      simpa [hw] using he
    subst t
    have h := (armWinnerBand_at a.1 a.2 x (armOrderedForms fs) b hb).mp ⟨active,hw,hx⟩
    refine ⟨h.1,?_,rfl,rfl⟩
    intro other ho hne
    simpa only [decide_eq_true_eq] using (armLessForm_holds other.2 a.2 (decide (other.1<a.1)) x).mp
      (armScaledInterior_holds _ _ (h.2 other ho hne))

private theorem scalarWinner_active_one (b : LownerIndexBand) (hb : b.Valid)
    (fs : List Form) (x : ℝ) :
    ((lownerWinningTerms b fs).filter
      (fun t => decide ((t.lower : ℝ) < x ∧ x < (t.upper : ℝ)))).length ≤ 1 := by
  classical
  have he : lownerWinningTerms b fs = (armOrderedForms fs).filterMap (armWinnerEmit b fs) := by
    rw [lownerWinningTerms]
    congr 1
  rw [he]
  let p := fun a => decide (armBandAt b x ∧ armWinnerLaw fs x a)
  apply le_trans (scalarFilterMapCount (armOrderedForms fs) (armWinnerEmit b fs) p _ ?_) ?_
  · intro a ha t ht hAt
    have h := scalarWinnerEmit_data b hb fs a x t ht (of_decide_eq_true hAt)
    exact decide_eq_true ⟨h.1,h.2.1⟩
  · have hn : (armOrderedForms fs).Nodup := by
      apply List.Nodup.of_map (f := Prod.fst)
      simpa only [armOrderedForms,List.map_map,Function.comp_def] using List.nodup_zipIdx_map_snd fs
    apply scalarFilterUnique _ hn p
    intro a ha c hc hpa hpc
    exact armWinnerLaw_unique ha hc (of_decide_eq_true hpa).2 (of_decide_eq_true hpc).2

private theorem scalarWinner_floor (b : LownerIndexBand) (hb : b.Valid)
    (fs : List Form) (L x : ℝ)
    (hfs : ∀ f ∈ fs, L ≤ (f.u : ℝ)+(f.v : ℝ)*x)
    (t : GuardedAffineInterval) (ht : t ∈ lownerWinningTerms b fs)
    (hx : (t.lower : ℝ)<x ∧ x<(t.upper : ℝ)) :
    L ≤ (t.intercept : ℝ)+(t.slope : ℝ)*x := by
  have he : lownerWinningTerms b fs = (armOrderedForms fs).filterMap (armWinnerEmit b fs) := by
    rw [lownerWinningTerms]
    congr 1
  rw [he] at ht
  obtain ⟨a,ha,hat⟩ := List.mem_filterMap.mp ht
  have h := scalarWinnerEmit_data b hb fs a x t hat hx
  rw [h.2.2.1,h.2.2.2]
  exact hfs a.2 (List.mem_of_getElem? ((armOrderedForms_mem fs a.1 a.2).mp ha))

private theorem scalarDensity_if (t : GuardedAffineInterval) (x : ℝ) :
    t.density .direct x = if (t.lower : ℝ)<x ∧ x<(t.upper : ℝ)
      then (t.intercept : ℝ)+(t.slope : ℝ)*x else 0 := by
  classical
  by_cases hl : t.lower < t.upper
  · simp only [GuardedAffineInterval.density,hl,ite_true,GuardedCoordinate.physicalWindow]
    by_cases hx : (t.lower : ℝ)<x ∧ x<(t.upper : ℝ) <;> simp [hx]
  · have hn : ¬((t.lower : ℝ)<x ∧ x<(t.upper : ℝ)) := by
      intro h
      exact hl (Rat.cast_lt.mp (h.1.trans h.2))
    simp [GuardedAffineInterval.density,hl,hn]

private theorem scalarDensity_filter (ts : List GuardedAffineInterval) (x : ℝ) :
    guardedAffineDensity .direct ts x =
      ((ts.filter fun t => decide ((t.lower : ℝ)<x ∧ x<(t.upper : ℝ))).map
        fun t => (t.intercept : ℝ)+(t.slope : ℝ)*x).sum := by
  classical
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.density .direct x + guardedAffineDensity .direct ts x = _
    rw [scalarDensity_if,ih]
    split_ifs with ht <;> simp [ht]

private theorem scalarDensity_floor_of_rat (ts : List GuardedAffineInterval) (S : Finset ℚ)
    (L : ℝ) (hL : L ≤ 0)
    (hcount : ∀ q : ℚ, 0<q → q∉S →
      (ts.filter (fun t => decide (t.lower<q ∧ q<t.upper))).length ≤ 1)
    (hvalue : ∀ q : ℚ, 0<q → q∉S → ∀ t∈ts, t.lower<q → q<t.upper →
      L ≤ (t.intercept : ℝ)+(t.slope : ℝ)*(q : ℝ))
    (x : ℝ) (hx : 0<x) : L ≤ guardedAffineDensity .direct ts x := by
  classical
  rw [scalarDensity_filter]
  have hLen := scalarActive_real_le_one ts S hcount x hx
  cases he : ts.filter (fun t => decide ((t.lower : ℝ)<x ∧ x<(t.upper : ℝ))) with
  | nil => simpa only [he,List.map_nil,List.sum_nil] using hL
  | cons t rest =>
    have hz : rest=[] := List.eq_nil_of_length_eq_zero (by
      simp only [he,List.length_cons] at hLen
      omega)
    subst rest
    have ht : t ∈ ts ∧ ((t.lower : ℝ)<x ∧ x<(t.upper : ℝ)) := by
      have hm : t ∈ ts.filter (fun t => decide ((t.lower : ℝ)<x ∧ x<(t.upper : ℝ))) := he.symm ▸ List.mem_cons_self
      simpa only [List.mem_filter,decide_eq_true_eq] using hm
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      scalarAffine_real_floor ts S L hvalue x hx t ht.1 ht.2.1 ht.2.2

private theorem scalarLive_ordered (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hm : M.Covers D.shifts) (tests : List RootAtom) (q : ℚ) (hq : 0<q)
    (hCut : q ∉ armClassCutTieSites (lownerArmClass D M u))
    (hOff : ∀ g ∈ tests, ∀ b : Bool, (q : ℝ) ≠ (armMatchSite (armSignedTest g b) : ℝ))
    (i : LownerFormulaIndex)
    (hi : i ∈ lownerLiveIndices (lownerArmClass D M u).lowerEnd (lownerArmClass D M u).upperEnd
      (lownerArmClass D M u).cuts tests) (hAt : i.band.Contains q) :
    (i.groups.bottom :: (i.groups.interior ++ [i.groups.top])).Pairwise
      (fun f g => f.form.eval q < g.form.eval q) := by
  let a := lownerArmClass D M u
  have hBounds := lownerLiveIndices_band_bounds _ _ _ _ i hi
  have hl : a.lowerEnd<q := hBounds.2.1.trans_lt hAt.1
  have hu : q<a.upperEnd := hAt.2.trans_le hBounds.2.2.2
  obtain ⟨fine,hr⟩ := armClassCutRead_at D M u q hm hl hu hCut
  obtain ⟨j,hj,hAtj,_,hGroups,_⟩ := armLiveIndex_refine a q fine hr tests hOff
  have hSingle := armLiveIndex_active_at a.lowerEnd a.upperEnd q a.cuts tests hq i hi hAt
  have hjm : j ∈ (lownerLiveIndices a.lowerEnd a.upperEnd a.cuts tests).filter
      (fun t => decide (t.band.Contains q)) := List.mem_filter.mpr ⟨hj,decide_eq_true hAtj⟩
  rw [hSingle,List.mem_singleton] at hjm
  subst j
  rw [hGroups]
  exact hr.ordered

private theorem scalarIndex_active_one (debit : ℚ) (i : LownerFormulaIndex)
    (view : LownerCutGroups) (periods : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (hb : i.band.Valid) (x : ℝ) :
    ((lownerArmIndexTerms debit i view periods heads sources).filter
      (fun t => decide ((t.lower : ℝ)<x ∧ x<(t.upper : ℝ)))).length ≤ 1 := by
  unfold lownerArmIndexTerms
  exact scalarWinner_active_one i.band hb _ x

private theorem scalarIndex_floor (debit : ℚ) (i : LownerFormulaIndex)
    (view : LownerCutGroups) (periods : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (hb : i.band.Valid) (q : ℚ)
    (hs : (view.bottom :: (view.interior ++ [view.top])).Pairwise
      (fun f g => f.form.eval q < g.form.eval q))
    (t : GuardedAffineInterval) (ht : t ∈ lownerArmIndexTerms debit i view periods heads sources)
    (hAt : t.lower<q ∧ q<t.upper) :
    (debit : ℝ) ≤ (t.intercept : ℝ)+(t.slope : ℝ)*(q : ℝ) := by
  unfold lownerArmIndexTerms at ht
  apply scalarWinner_floor i.band hb _ (debit : ℝ) (q : ℝ) ?_ t ht
    (by exact_mod_cast hAt)
  intro f hf
  apply scalarCandidate_floor debit _ (q : ℝ) ?_ f hf
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  have hWidth := (armCutWindow_endpoints view q w hs hw).2.2.le
  have hWeight : 0 ≤ w.weight.eval q := by
    rw [armCutWindow_weight]
    exact div_nonneg (sub_nonneg.mpr hWidth) (by norm_num)
  simpa only [lownerApplyWindowRead,Form.eval,Rat.cast_add,Rat.cast_mul] using
    (Rat.cast_nonneg.mpr hWeight : (0:ℝ) ≤ (w.weight.eval q : ℝ))

private theorem scalarFlatMapCount {α : Type*} (xs : List α)
    (f : α → List GuardedAffineInterval) (q : ℚ) :
    ((xs.flatMap f).filter (fun t => decide (t.lower<q ∧ q<t.upper))).length =
      (xs.map fun a => ((f a).filter (fun t => decide (t.lower<q ∧ q<t.upper))).length).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.filter_append,List.length_append,
      List.map_cons,List.sum_cons,ih]

private theorem scalarReach_sumNat (indices : List LownerFormulaIndex)
    (F : List Bool → LownerFormulaIndex → ℕ) :
    ((lownerReachGroups indices).map fun g => (g.2.map (F g.1)).sum).sum =
      (indices.map fun i => F i.reached i).sum := by
  let total (groups : List (List Bool × List LownerFormulaIndex)) :=
    (groups.map fun g => (g.2.map (F g.1)).sum).sum
  have hIns (i : LownerFormulaIndex) (groups : List (List Bool × List LownerFormulaIndex)) :
      total (insertReachGroup i groups) = F i.reached i + total groups := by
    induction groups with
    | nil => simp [insertReachGroup,total]
    | cons g groups ih =>
      rcases g with ⟨mask,js⟩
      by_cases he : mask=i.reached
      · simp [insertReachGroup,total,he,Nat.add_assoc]
      · change total (insertReachGroup i ((mask,js)::groups)) = _
        rw [insertReachGroup,if_neg he]
        change (js.map (F mask)).sum + total (insertReachGroup i groups) = _
        rw [ih]
        change _ = F i.reached i + ((js.map (F mask)).sum+total groups)
        omega
  change total (lownerReachGroups indices) = _
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change total (insertReachGroup i (lownerReachGroups indices)) = _
    rw [hIns,ih]
    rfl

private theorem scalarIndex_count (debit : ℚ) (i : LownerFormulaIndex)
    (view : LownerCutGroups) (periods : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (hb : i.band.Valid) (q : ℚ) :
    ((lownerArmIndexTerms debit i view periods heads sources).filter
      (fun t => decide (t.lower<q ∧ q<t.upper))).length ≤ if i.band.Contains q then 1 else 0 := by
  classical
  by_cases ha : i.band.Contains q
  · rw [if_pos ha]
    simpa only [Rat.cast_lt] using scalarIndex_active_one debit i view periods heads sources hb (q : ℝ)
  · rw [if_neg ha]
    have hz : (lownerArmIndexTerms debit i view periods heads sources).filter
        (fun t => decide (t.lower<q ∧ q<t.upper)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht hp
      unfold lownerArmIndexTerms at ht
      have hbnd := lownerWinningTerms_bounds i.band _ hb t ht
      have hq := of_decide_eq_true hp
      exact ha ⟨hbnd.1.trans_lt hq.1,hq.2.trans_le hbnd.2⟩
    rw [hz]
    exact Nat.zero_le _

private theorem scalarIndicatorSum (indices : List LownerFormulaIndex) (q : ℚ) :
    (indices.map fun i => if i.band.Contains q then 1 else 0).sum =
      (indices.filter fun i => decide (i.band.Contains q)).length := by
  classical
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    by_cases hi : i.band.Contains q <;> simp [hi,ih,Nat.add_comm]

private theorem scalarLow_count (upper lo debit : ℚ) (ts : List GuardedAffineInterval)
    (hUpper : upper≤lo) (hTs : ∀ t∈ts, lo≤t.lower)
    (q : ℚ) (hCount : (ts.filter (fun t => decide (t.lower<q ∧ q<t.upper))).length≤1) :
    (((⟨0,upper,debit,0⟩ : GuardedAffineInterval)::ts).filter
      (fun t => decide (t.lower<q ∧ q<t.upper))).length≤1 := by
  classical
  by_cases hq : 0<q ∧ q<upper
  · have hz : ts.filter (fun t => decide (t.lower<q ∧ q<t.upper)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht hp
      have h := (hTs t ht).trans_lt (of_decide_eq_true hp).1
      exact (not_lt_of_ge hUpper) (h.trans hq.2)
    simp only [List.filter_cons, show decide (0<q ∧ q<upper)=true from decide_eq_true hq,
      ite_true,hz,List.length_cons,List.length_nil,Nat.le_refl]
  · simpa [hq] using hCount

private theorem scalarSimple_floor (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hm : M.Covers D.shifts) (x : ℝ) (hx : 0<x) :
    ((-2*(1+(lownerArmClass D M u).sigma) : ℚ) : ℝ) ≤
      guardedAffineDensity .direct (lownerArmClass D M u).simpleTerms x := by
  classical
  let a := lownerArmClass D M u
  let debit : ℚ := -2*(1+a.sigma)
  let inds := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []
  let body := inds.flatMap fun i => lownerArmIndexTerms debit i i.groups a.periods
    (a.heads.map LownerArmHead.label) a.prefixes
  have hTerms : a.simpleTerms = (⟨0,a.lowerEnd,debit,0⟩ : GuardedAffineInterval)::body := by
    unfold LownerArmClass.simpleTerms
    dsimp only
    rw [lownerArmIndicesTerms_eq_reference]
  have hDebit : (debit : ℝ) ≤ 0 := by
    have hs : 0<a.sigma := by simpa only [a,lownerArmClass,armModeRankSuffix] using armModeRankSuffix_pos M hm
    dsimp only [debit]
    exact_mod_cast (show -2*(1+a.sigma)≤0 by linarith)
  have hEnds : ∀ t∈body, a.lowerEnd≤t.lower := by
    intro t ht
    obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
    exact (armIndexTerm_endpoints _ _ _ _ i hi _ _ _ _ _ t ht).1
  apply scalarDensity_floor_of_rat a.simpleTerms (armClassCutTieSites a) (debit : ℝ) hDebit ?_ ?_ x hx
  · intro q hq _
    rw [hTerms]
    apply scalarLow_count a.lowerEnd a.lowerEnd debit body le_rfl hEnds q
    rw [scalarFlatMapCount]
    calc
      _ ≤ (inds.map fun i => if i.band.Contains q then 1 else 0).sum := by
        apply List.sum_le_sum
        intro i hi
        exact scalarIndex_count debit i i.groups a.periods (a.heads.map LownerArmHead.label)
          a.prefixes (lownerLiveIndices_band_bounds _ _ _ _ i hi).1 q
      _ = (inds.filter fun i => decide (i.band.Contains q)).length := scalarIndicatorSum inds q
      _ ≤ 1 := armLiveIndex_active_one a.lowerEnd a.upperEnd q a.cuts [] hq
  · intro q hq hCut t ht hl hu
    rw [hTerms] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp only [Rat.cast_zero,zero_mul,add_zero,le_refl]
    · obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
      have hb := (lownerLiveIndices_band_bounds _ _ _ _ i hi).1
      have ht' := ht
      unfold lownerArmIndexTerms at ht'
      have he := lownerWinningTerms_bounds i.band _ hb t ht'
      have hAt : i.band.Contains q := ⟨he.1.trans_lt hl,hu.trans_le he.2⟩
      have hs := scalarLive_ordered D M u hm [] q hq hCut (by simp) i hi hAt
      exact scalarIndex_floor debit i i.groups a.periods (a.heads.map LownerArmHead.label)
        a.prefixes hb q hs t ht ⟨hl,hu⟩

private def scalarHigherSites (a : LownerArmClass) : Finset ℚ :=
  armClassCutTieSites a ∪ ((armHigherTests a).flatMap fun g =>
    [armMatchSite (armSignedTest g false),armMatchSite (armSignedTest g true)]).toFinset

private theorem scalarHigher_floor (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hm : M.Covers D.shifts) (x : ℝ) (hx : 0<x) :
    ((-((lownerTermDepth (lownerArmClass D M u).terms : ℚ)+1)*
      (1+(lownerArmClass D M u).sigma) : ℚ) : ℝ) ≤
      guardedAffineDensity .direct (lownerArmClass D M u).higherTerms x := by
  classical
  let a := lownerArmClass D M u
  let debit (d : ℕ) : ℚ := -((d:ℚ)+1)*(1+a.sigma)
  let inds := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts (armHigherTests a)
  let E (mask : List Bool) (i : LownerFormulaIndex) : List GuardedAffineInterval :=
    let reached := lownerReachedLabels (armHigherHeads a) mask
    let d := lownerReachedDepth a.terms reached
    if d=0 then [] else
      let view := lownerReachedCutView i.groups [0,1] reached
      lownerArmIndexTerms (debit d) {i with groups:=view} view a.periods reached
        (lownerDepthPrefixes a.prefixes reached d)
  let body := (lownerReachGroups inds).flatMap fun g => g.2.flatMap (E g.1)
  have hTerms : a.higherTerms =
      (⟨0,min a.lowerEnd a.upperEnd,debit (lownerTermDepth a.terms),0⟩ : GuardedAffineInterval)::body := by
    rw [a.higherTerms_eq_reference]
    unfold LownerArmClass.higherTermsReference
    dsimp only
    congr 1
    apply congrArg (fun f : (List Bool × List LownerFormulaIndex) → List GuardedAffineInterval =>
      (lownerReachGroups inds).flatMap f)
    funext g
    rcases g with ⟨mask,js⟩
    dsimp only [E]
    split <;> simp_all [debit,armHigherHeads]
  have hSigma : 0<a.sigma := by simpa only [a,lownerArmClass,armModeRankSuffix] using armModeRankSuffix_pos M hm
  have hDebit : (debit (lownerTermDepth a.terms) : ℝ) ≤ 0 := by
    dsimp only [debit]
    push_cast
    have hs : 0<(a.sigma:ℝ) := Rat.cast_pos.mpr hSigma
    have hp := mul_nonneg (show (0:ℝ)≤(lownerTermDepth a.terms:ℝ)+1 by positivity)
      (show (0:ℝ)≤1+(a.sigma:ℝ) by linarith)
    nlinarith
  have hEends (mask : List Bool) (i : LownerFormulaIndex) (hi : i∈inds)
      (t : GuardedAffineInterval) (ht : t∈E mask i) : a.lowerEnd≤t.lower := by
    dsimp only [E] at ht
    split at ht
    · simp at ht
    · unfold lownerArmIndexTerms at ht
      have hb := lownerLiveIndices_band_bounds _ _ _ _ i hi
      exact hb.2.1.trans (lownerWinningTerms_bounds i.band _ hb.1 t ht).1
  have hEnds : ∀ t∈body, a.lowerEnd≤t.lower := by
    intro t ht
    obtain ⟨g,hg,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
    exact hEends g.1 i (lownerReachGroups_mem inds g i hg hi) t ht
  apply scalarDensity_floor_of_rat a.higherTerms (scalarHigherSites a)
    (debit (lownerTermDepth a.terms) : ℝ) hDebit ?_ ?_ x hx
  · intro q hq _
    rw [hTerms]
    apply scalarLow_count _ a.lowerEnd _ body (min_le_left _ _) hEnds q
    have hCount : (body.filter (fun t => decide (t.lower<q ∧ q<t.upper))).length =
        ((lownerReachGroups inds).map fun g =>
          (g.2.map fun i => ((E g.1 i).filter (fun t => decide (t.lower<q ∧ q<t.upper))).length).sum).sum := by
      rw [scalarFlatMapCount]
      congr 1
      apply List.map_congr_left
      intro g hg
      exact scalarFlatMapCount g.2 (E g.1) q
    rw [hCount,scalarReach_sumNat inds (fun mask i =>
      ((E mask i).filter (fun t => decide (t.lower<q ∧ q<t.upper))).length)]
    calc
      _ ≤ (inds.map fun i => if i.band.Contains q then 1 else 0).sum := by
        apply List.sum_le_sum
        intro i hi
        dsimp only [E]
        split
        · simp
        · let reached := lownerReachedLabels (armHigherHeads a) i.reached
          let d := lownerReachedDepth a.terms reached
          let view := lownerReachedCutView i.groups [0,1] reached
          exact scalarIndex_count (debit d) {i with groups:=view} view a.periods reached
            (lownerDepthPrefixes a.prefixes reached d) (lownerLiveIndices_band_bounds _ _ _ _ i hi).1 q
      _ = (inds.filter fun i => decide (i.band.Contains q)).length := scalarIndicatorSum inds q
      _ ≤ 1 := armLiveIndex_active_one a.lowerEnd a.upperEnd q a.cuts (armHigherTests a) hq
  · intro q hq hSites t ht hl hu
    rw [hTerms] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp only [Rat.cast_zero,zero_mul,add_zero,le_refl]
    · obtain ⟨g,hg,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
      have him := lownerReachGroups_mem inds g i hg hi
      have hb := (lownerLiveIndices_band_bounds _ _ _ _ i him).1
      have hCut : q∉armClassCutTieSites a := fun h => hSites (Finset.mem_union_left _ h)
      have hOff : ∀ atom∈armHigherTests a, ∀ b : Bool,
          (q:ℝ)≠(armMatchSite (armSignedTest atom b):ℝ) := by
        intro atom ha b he
        apply hSites
        apply Finset.mem_union_right
        apply List.mem_toFinset.mpr
        apply List.mem_flatMap.mpr
        refine ⟨atom,ha,?_⟩
        have heq := Rat.cast_injective he
        rw [heq]
        cases b <;> simp
      dsimp only [E] at ht
      split at ht
      · simp at ht
      · rename_i hd
        let reached := lownerReachedLabels (armHigherHeads a) g.1
        let d := lownerReachedDepth a.terms reached
        let view := lownerReachedCutView i.groups [0,1] reached
        have ht' := ht
        unfold lownerArmIndexTerms at ht'
        have he := lownerWinningTerms_bounds i.band _ hb t ht'
        have hAt : i.band.Contains q := ⟨he.1.trans_lt hl,hu.trans_le he.2⟩
        have hs := scalarLive_ordered D M u hm (armHigherTests a) q hq hCut hOff i him hAt
        have hsView := armCutView_ordered i.groups
          (fun label => ([0,1] : List ℕ).contains label || reached.contains label) q hs
        have hv := scalarIndex_floor (debit d) {i with groups:=view} view a.periods reached
          (lownerDepthPrefixes a.prefixes reached d) hb q hsView t ht ⟨hl,hu⟩
        have hdle : d≤lownerTermDepth a.terms := by
          rw [lownerReachedDepth_le_iff]
          intro term hm _
          exact (lownerTermDepth_le_iff a.terms _).mp le_rfl term hm
        have hDebitLe : (debit (lownerTermDepth a.terms):ℝ) ≤ (debit d:ℝ) := by
          dsimp only [debit]
          push_cast
          have hdn : (d:ℝ)≤(lownerTermDepth a.terms:ℝ) := by exact_mod_cast hdle
          have hs0 : 0≤1+(a.sigma:ℝ) := by exact_mod_cast (show (0:ℚ)≤1+a.sigma by linarith)
          nlinarith
        exact hDebitLe.trans hv

/-- The counted formula never lies below the full descriptor debit. -/
theorem translatedCountedTemplate_floor
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (u : ℕ) (hu : u ∈ lownerArmUnits D.shifts)
    (x : ℝ) (hx : 0 < x) :
    -(((armHigherOrder D : ℝ) + 1) * (1 + (armModeRankSuffix M : ℝ))) ≤
      (translatedCountedTemplate D M u).cont x := by
  rw [translatedCountedTemplate_cont]
  let v := (u : ZMod (armConductor D)).val
  have hm := hD.2.2.2.2.2 M hM
  unfold armModeDensity armModeClassTerms
  dsimp only
  split
  · rename_i hs
    have h := scalarSimple_floor D M v hm x hx
    rw [scalarSimple_order D hD hs]
    simpa only [v,lownerArmClass,armModeRankSuffix,Rat.cast_mul,Rat.cast_neg,
      Rat.cast_add,Rat.cast_ofNat,Rat.cast_one,Nat.cast_one,neg_mul,one_add_one_eq_two] using h
  · have h := scalarHigher_floor D M v hm x hx
    rw [scalarClass_depth D M v] at h
    simpa only [v,lownerArmClass,armModeRankSuffix,Rat.cast_mul,Rat.cast_neg,
      Rat.cast_add,Rat.cast_natCast,Rat.cast_one,neg_mul] using h

#print axioms translatedCountedTemplate_floor

/-- The full scalar envelope has a descriptor-only constant germ at the origin. -/
theorem translatedScalarEnvelope_nearZero
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (u : ℕ) (hu : u ∈ lownerArmUnits D.shifts)
    (x : ℝ) (hx : 0 < x)
    (hsmall : x < (armModeRankSuffix M : ℝ) / 128) :
    armHigherDensity D M (u : ZMod (armConductor D)) x =
      -(((armHigherOrder D : ℝ) + 1) * (1 + (armModeRankSuffix M : ℝ))) := by
  classical
  have hm := hD.2.2.2.2.2 M hM
  have hs : 0 < (armModeRankSuffix M : ℝ) := Rat.cast_pos.mpr (armModeRankSuffix_pos M hm)
  have hxS : x < (armModeRankSuffix M : ℝ) := by linarith
  have hbase := scalarCounted_near D hD M hM u x hx hxS
  have hi (v : ℕ) : ¬armHigherImbalanceGuard D M v x := by
    rintro ⟨_,h⟩
    linarith
  have hf (v : ℕ) : ¬armHigherFoldGuard D M v x := by
    rintro ⟨_,_,h,_,_⟩
    linarith
  have hentry (v : ℕ) : armHigherEntry D M v x =
      -(((armHigherOrder D : ℝ)+1)*(1+(armModeRankSuffix M : ℝ))) := by simp only [armHigherEntry,neg_mul]
  have hpolar (v : ℕ) : armHigherPolar D M v x ≤
      -(((armHigherOrder D : ℝ)+1)*(1+(armModeRankSuffix M : ℝ))) := by
    have hg : 0 ≤ (armModeRankMove M 1 : ℝ) := Rat.cast_nonneg.mpr (armModeRankMove_nonneg M hm 1)
    have hy : max 0 (x-(armModeRankMove M 1 : ℝ)) ≤ x := max_le hx.le (by linarith)
    have hlen : 1+(armModeRankSuffix M : ℝ) ≤
        max 0 (1-max 0 (x-(armModeRankMove M 1 : ℝ))) +
        max 0 (1+2*(armModeRankSuffix M : ℝ)-max 0 (x-(armModeRankMove M 1 : ℝ))) := by
      have h1 := le_max_right 0 (1-max 0 (x-(armModeRankMove M 1 : ℝ)))
      have h2 := le_max_right 0 (1+2*(armModeRankSuffix M : ℝ)-max 0 (x-(armModeRankMove M 1 : ℝ)))
      linarith
    have hh : 0 ≤ (armHigherOrder D : ℝ)+1 := by positivity
    unfold armHigherPolar
    dsimp only
    split <;> push_cast
    · have hm0 := le_max_left 0
        (max 0 (1-max 0 (x/2-(armModeRankMove M (1/2) : ℝ))) +
          max 0 (1+2*(armModeRankSuffix M : ℝ)-max 0 (x/2-(armModeRankMove M (1/2) : ℝ))) -
          (max 0 (1-max 0 (x-(armModeRankMove M 1 : ℝ))) +
            max 0 (1+2*(armModeRankSuffix M : ℝ)-max 0 (x-(armModeRankMove M 1 : ℝ)))))
      nlinarith
    · nlinarith
  unfold armHigherDensity
  dsimp only
  rw [hbase]
  simp only [hi,hf,ite_false,hentry]
  split_ifs <;> simp_all only [max_self,max_eq_left (hpolar _),max_eq_right (hpolar _)]

#print axioms translatedScalarEnvelope_nearZero
end CatalanCore.Uniform.Content.Generic.UR















