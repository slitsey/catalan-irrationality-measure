module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity
private def translatedLine (a b : ℚ) : GExpr := .affine ⟨a, .constant 1⟩ ⟨b, .constant 1⟩
private def translatedSub (a b : GExpr) : GExpr := .add a (.scale (-1) b)

private theorem translatedLine_cont (a b : ℚ) (env : List ℤ) (x : ℝ) :
    (translatedLine a b).contAt env x = (a : ℝ) + (b : ℝ) * x := by
  simp [translatedLine, GExpr.contAt, Coeff.eval, ICoeff.eval]

private theorem translatedSub_cont (a b : GExpr) (env : List ℤ) (x : ℝ) :
    (translatedSub a b).contAt env x = a.contAt env x - b.contAt env x := by
  simp [translatedSub, GExpr.contAt, sub_eq_add_neg]

private def translatedBind (f : IExpr) (body : GExpr) : GExpr := .sum f f body

private theorem translated_indices_singleton (k : ℤ) : GExpr.indices k k = [k] := by
  simp [GExpr.indices, show k + 1 - k = 1 by omega]

private theorem translatedBind_cont (f : IExpr) (body : GExpr) (env : List ℤ) (x : ℝ) :
    (translatedBind f body).contAt env x = body.contAt (f.cont env x :: env) x := by
  simp [translatedBind, GExpr.contAt, translated_indices_singleton]

private theorem translatedBind_disc (f : IExpr) (body : GExpr) (env : List ℤ) (n p : ℕ) :
    (translatedBind f body).discAt env n p = body.discAt (f.disc env n p :: env) n p := by
  simp [translatedBind, GExpr.discAt, translated_indices_singleton]

private def translatedReciprocalFloor (a b : ℚ) : IExpr :=
  .floor ⟨.reciprocal, ⟨a, .constant 1⟩, ⟨b, .constant 1⟩, ⟨0, .constant 1⟩⟩

private theorem translatedReciprocalFloor_cont (a b : ℚ) (env : List ℤ) (x : ℝ) :
    (translatedReciprocalFloor a b).cont env x = ⌊(a : ℝ) + (b : ℝ) / x⌋ := by
  simp [translatedReciprocalFloor, IExpr.cont, Affine.cont, Coeff.eval, ICoeff.eval,
    div_eq_mul_inv]

private def translatedEntryExpr (D : TranslatedArmDesign) (M : TranslatedArmMode) : GExpr :=
  translatedLine (-((armHigherOrder D : ℚ) + 1) * (1 + armModeRankSuffix M)) 0

private theorem translatedEntryExpr_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (translatedEntryExpr D M).contAt env x = armHigherEntry D M u x := by
  simp [translatedEntryExpr, translatedLine_cont, armHigherEntry]

def translatedImbalanceExpr (D : TranslatedArmDesign) (M : TranslatedArmMode) : GExpr :=
  let s := armModeRankSuffix M
  let delta : GExpr := .affine ⟨s, .constant 1⟩ ⟨-1, .index 0⟩
  translatedBind (translatedReciprocalFloor (1/2) s)
    (.add (translatedEntryExpr D M) (.max delta (.scale (-1) delta)))

theorem translatedImbalanceExpr_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (translatedImbalanceExpr D M).contAt env x = armHigherImbalance D M u x := by
  simp only [translatedImbalanceExpr, translatedBind_cont, translatedReciprocalFloor_cont,
    GExpr.contAt, translatedEntryExpr, translatedLine_cont, Coeff.eval, ICoeff.eval]
  simp only [List.getElem?_cons_zero, Option.getD_some, Rat.cast_neg, Rat.cast_one,
    neg_mul, one_mul]
  rw [← abs_eq_max_neg]
  simp only [armHigherImbalance, armHigherEntry, sub_eq_add_neg]
  push_cast
  rw [show (1 / 2 : ℝ) + (armModeRankSuffix M : ℝ) / x =
      (armModeRankSuffix M : ℝ) / x + 1 / 2 by ring]
  congr 2 <;> ring

private def translatedFoldMass (lo hi left right : GExpr) : GExpr :=
  .max (translatedLine 0 0) (translatedSub (.min hi right) (.max lo left))

private theorem translatedFoldMass_cont (lo hi left right : GExpr) (env : List ℤ) (x : ℝ) :
    (translatedFoldMass lo hi left right).contAt env x =
      max 0 (min (hi.contAt env x) (right.contAt env x) -
        max (lo.contAt env x) (left.contAt env x)) := by
  simp [translatedFoldMass, GExpr.contAt, translatedLine_cont, translatedSub_cont]

private def translatedFoldEven : Guard := .and
  (.integer (.mod (.coefficient (.index 1)) 2) (.coefficient (.constant 0)) false)
  (.integer (.coefficient (.constant 0)) (.mod (.coefficient (.index 1)) 2) false)

private theorem translatedFoldEven_cont (k l : ℤ) (env : List ℤ) (x : ℝ) :
    translatedFoldEven.cont (l :: k :: env) x ↔ k % 2 = 0 := by
  change (k % 2 ≤ 0 ∧ 0 ≤ k % 2) ↔ k % 2 = 0
  exact le_antisymm_iff.symm

private def translatedFoldSmall (s : ℚ) : GExpr := .affine ⟨2*s, .constant 1⟩ ⟨-1, .index 1⟩

private theorem translatedFoldSmall_cont (s : ℚ) (k l : ℤ) (env : List ℤ) (x : ℝ) :
    (translatedFoldSmall s).contAt (l :: k :: env) x = 2*(s : ℝ) - (k : ℝ)*x := by
  simp [translatedFoldSmall, GExpr.contAt, Coeff.eval, ICoeff.eval]
  <;> ring

private def translatedFoldLo (s c : ℚ) : GExpr :=
  .choose translatedFoldEven (translatedLine c 0) (.add (translatedLine c 0) (translatedFoldSmall s))
private def translatedFoldHi (s c : ℚ) : GExpr :=
  .choose translatedFoldEven (.add (translatedLine c 0) (translatedFoldSmall s)) (translatedLine c 1)
private def translatedFoldStart : GExpr := .affine ⟨0, .constant 1⟩ ⟨1, .index 0⟩
private def translatedFoldShift (r : ℚ) : GExpr := .add translatedFoldStart (translatedLine 0 r)

private theorem translatedFoldLo_cont (s c : ℚ) (k l : ℤ) (env : List ℤ) (x : ℝ) :
    (translatedFoldLo s c).contAt (l :: k :: env) x =
      if k % 2 = 0 then (c : ℝ) else (c : ℝ) + (2*(s : ℝ) - (k : ℝ)*x) := by
  simp [translatedFoldLo, GExpr.contAt, translatedFoldEven_cont,
    translatedLine_cont, translatedFoldSmall_cont]
private theorem translatedFoldHi_cont (s c : ℚ) (k l : ℤ) (env : List ℤ) (x : ℝ) :
    (translatedFoldHi s c).contAt (l :: k :: env) x =
      if k % 2 = 0 then (c : ℝ) + (2*(s : ℝ) - (k : ℝ)*x) else (c : ℝ) + x := by
  simp [translatedFoldHi, GExpr.contAt, translatedFoldEven_cont,
    translatedLine_cont, translatedFoldSmall_cont]
private theorem translatedFoldStart_cont (k l : ℤ) (env : List ℤ) (x : ℝ) :
    translatedFoldStart.contAt (l :: k :: env) x = (l : ℝ)*x := by
  simp [translatedFoldStart, GExpr.contAt, Coeff.eval, ICoeff.eval]
private theorem translatedFoldShift_cont (r : ℚ) (k l : ℤ) (env : List ℤ) (x : ℝ) :
    (translatedFoldShift r).contAt (l :: k :: env) x = (l : ℝ)*x + (r : ℝ)*x := by
  simp [translatedFoldShift, GExpr.contAt, translatedFoldStart_cont, translatedLine_cont]

def translatedFoldExpr (D : TranslatedArmDesign) (M : TranslatedArmMode) : GExpr :=
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let c := 1 + g
  let lo := translatedFoldLo s c
  let hi := translatedFoldHi s c
  let start := translatedFoldStart
  let shifted := translatedFoldShift
  let m0 := translatedFoldMass lo hi start (shifted (1/2))
  let m1 := translatedFoldMass lo hi (shifted (1/2)) (shifted 1)
  let m2 := translatedFoldMass lo hi (shifted 1) (shifted (3/2))
  let m3 := translatedFoldMass lo hi (shifted (3/2)) (shifted 2)
  let first := GExpr.scale 2 (.add m0 m1)
  let last := GExpr.scale 2 (.add m2 m3)
  let folded := if D.shifts.contains (1/2) then
    GExpr.min (.add first (.min m2 m3))
      (.min (.add last (.min m0 m1)) (.add (.add (.add m0 m1) m2) m3))
    else GExpr.min first last
  translatedBind (translatedReciprocalFloor 0 (2*s))
    (translatedBind (translatedReciprocalFloor 0 c)
      (.scale (-1) (.add (translatedSub (translatedLine (3*(1+s+g)) 0)
        (.scale (3/2) (translatedSub hi lo))) folded)))

theorem translatedFoldExpr_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (translatedFoldExpr D M).contAt env x = armHigherFold D M u x := by
  cases hh : D.shifts.contains (1 / 2)
  all_goals
    simp_all [translatedFoldExpr, translatedBind_cont, translatedReciprocalFloor_cont,
      translatedFoldMass_cont, translatedLine_cont, translatedSub_cont, GExpr.contAt,
      translatedFoldLo_cont, translatedFoldHi_cont, translatedFoldStart_cont,
      translatedFoldShift_cont, armHigherFold]
    <;> ring_nf

private def TranslatedExact (E : GExpr) : Prop :=
  ∀ (env : List ℤ) (n p : ℕ), 0 < n →
    E.discAt env n p = (n : ℝ) * E.contAt env ((p : ℝ) / n)

private theorem translatedExact_affine (a b : Coeff) : TranslatedExact (.affine a b) := by
  intro env n p hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [GExpr.discAt, GExpr.contAt, Coeff.eval, ICoeff.eval, Rat.cast_zero,
    zero_mul, add_zero]
  field_simp
  <;> ring

private theorem translatedExact_add {a b : GExpr} (ha : TranslatedExact a)
    (hb : TranslatedExact b) : TranslatedExact (.add a b) := by
  intro env n p hn
  simp only [GExpr.discAt, GExpr.contAt, ha env n p hn, hb env n p hn, mul_add]

private theorem translatedExact_scale (c : ℚ) {a : GExpr} (ha : TranslatedExact a) :
    TranslatedExact (.scale c a) := by
  intro env n p hn
  simp only [GExpr.discAt, GExpr.contAt, ha env n p hn]
  ring

private theorem translatedExact_max {a b : GExpr} (ha : TranslatedExact a)
    (hb : TranslatedExact b) : TranslatedExact (.max a b) := by
  intro env n p hn
  simp only [GExpr.discAt, GExpr.contAt, ha env n p hn, hb env n p hn]
  exact (mul_max_of_nonneg _ _ (Nat.cast_nonneg n)).symm

private theorem translatedExact_min {a b : GExpr} (ha : TranslatedExact a)
    (hb : TranslatedExact b) : TranslatedExact (.min a b) := by
  intro env n p hn
  simp only [GExpr.discAt, GExpr.contAt, ha env n p hn, hb env n p hn]
  exact (mul_min_of_nonneg _ _ (Nat.cast_nonneg n)).symm

private theorem translatedExact_choose {g : Guard} {a b : GExpr}
    (hg : ∀ env n p, g.disc env n p ↔ g.cont env ((p : ℝ) / n))
    (ha : TranslatedExact a) (hb : TranslatedExact b) : TranslatedExact (.choose g a b) := by
  classical
  intro env n p hn
  simp only [GExpr.discAt, GExpr.contAt, hg env n p, ha env n p hn,
    hb env n p hn, mul_ite]

private theorem translatedReciprocalFloor_exact (a b : ℚ) (env : List ℤ) (n p : ℕ) :
    (translatedReciprocalFloor a b).disc env n p =
      (translatedReciprocalFloor a b).cont env ((p : ℝ) / n) := by
  simp [translatedReciprocalFloor, IExpr.disc, IExpr.cont, Affine.disc, Affine.cont,
    Coeff.eval, ICoeff.eval, inv_div, div_eq_mul_inv]

private theorem translatedExact_bind {f : IExpr} {body : GExpr}
    (hf : ∀ env n p, f.disc env n p = f.cont env ((p : ℝ) / n))
    (hb : TranslatedExact body) : TranslatedExact (translatedBind f body) := by
  intro env n p hn
  rw [translatedBind_disc, translatedBind_cont, hf env n p]
  exact hb _ n p hn

private theorem translatedEntryExpr_exact (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    TranslatedExact (translatedEntryExpr D M) := translatedExact_affine _ _

private theorem translatedImbalanceExpr_exact (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    TranslatedExact (translatedImbalanceExpr D M) := by
  unfold translatedImbalanceExpr
  apply translatedExact_bind (translatedReciprocalFloor_exact _ _)
  apply translatedExact_add (translatedEntryExpr_exact D M)
  exact translatedExact_max (translatedExact_affine _ _) (translatedExact_scale _ (translatedExact_affine _ _))

private theorem translatedFoldExpr_exact (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    TranslatedExact (translatedFoldExpr D M) := by
  unfold translatedFoldExpr
  split <;> simp only [translatedFoldMass, translatedFoldLo, translatedFoldHi,
    translatedFoldSmall, translatedFoldStart, translatedFoldShift, translatedSub, translatedLine]
  all_goals
    repeat first
    | exact translatedExact_affine _ _
    | exact translatedReciprocalFloor_exact _ _
    | apply translatedExact_bind
    | apply translatedExact_add
    | apply translatedExact_min
    | apply translatedExact_max
    | apply translatedExact_scale
    | apply translatedExact_choose (by intros; rfl)

private def translatedAtom (a b : ℚ) (strict : Bool) : Guard :=
  .affine ⟨.physical, ⟨a, .constant 1⟩, ⟨b, .constant 1⟩, ⟨0, .constant 1⟩⟩ strict

private def translatedStatic (b : Bool) : Guard :=
  .integer (.coefficient (.constant 0)) (.coefficient (.constant (if b then 1 else 0))) true

private theorem translatedAtom_cont (a b : ℚ) (strict : Bool) (env : List ℤ) (x : ℝ) :
    (translatedAtom a b strict).cont env x ↔
      if strict then 0 < (a : ℝ) + (b : ℝ)*x else 0 ≤ (a : ℝ) + (b : ℝ)*x := by
  simp [translatedAtom, Guard.cont, Affine.cont, Coeff.eval, ICoeff.eval]

private theorem translatedStatic_cont (b : Bool) (env : List ℤ) (x : ℝ) :
    (translatedStatic b).cont env x ↔ b = true := by
  cases b <;> simp [translatedStatic, Guard.cont, IExpr.cont, ICoeff.eval]

private def translatedStructured (D : TranslatedArmDesign) : Bool :=
  @decide (armHigherStructuredSupport D) (by unfold armHigherStructuredSupport; infer_instance)

private def translatedModeGuardBool (D : TranslatedArmDesign) (M : TranslatedArmMode) : Bool :=
  @decide (armHigherModeGuard D M) (by unfold armHigherModeGuard; infer_instance)

private def translatedPositiveWindow (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : Guard :=
  .and (translatedAtom 0 1 true) (translatedAtom (armHigherSupportEnd D M u) (-1) false)

private theorem translatedPositiveWindow_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (translatedPositiveWindow D M u).cont env x ↔
      0 < x ∧ x ≤ (armHigherSupportEnd D M u : ℝ) := by
  change ((translatedAtom 0 1 true).cont env x ∧
    (translatedAtom (armHigherSupportEnd D M u) (-1) false).cont env x) ↔ _
  rw [translatedAtom_cont, translatedAtom_cont]
  norm_num

private def translatedPolarGuardExpr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : Guard :=
  .and (translatedStatic (translatedStructured D))
    (.and (translatedStatic (translatedModeGuardBool D M)) (translatedPositiveWindow D M u))

private theorem translatedPolarGuardExpr_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (translatedPolarGuardExpr D M u).cont env x ↔ armHigherPolarGuard D M u x := by
  simp [translatedPolarGuardExpr, Guard.cont, translatedStatic_cont, translatedStructured,
    translatedModeGuardBool, translatedPositiveWindow_cont, armHigherPolarGuard]

def translatedImbalanceGuardExpr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : Guard :=
  .and (translatedPolarGuardExpr D M u) (translatedAtom (-(armModeRankSuffix M)/64) 1 true)

def translatedFoldGuardExpr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : Guard :=
  .and (translatedPolarGuardExpr D M u)
    (.and (translatedStatic (decide (armHigherOrder D = 2)))
      (.and (translatedAtom (-(armModeRankSuffix M)/9) 1 true)
        (.and (translatedAtom (2*armModeRankSuffix M) (-1) true)
          (translatedStatic (decide ((1/2 : ℚ) ∉ D.shifts ∨
            armModeRankMove M (1/2) = armModeRankMove M 1))))))

theorem translatedImbalanceGuardExpr_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (translatedImbalanceGuardExpr D M u).cont env x ↔ armHigherImbalanceGuard D M u x := by
  simp only [translatedImbalanceGuardExpr, Guard.cont, translatedPolarGuardExpr_cont,
    translatedAtom_cont, ↓reduceIte, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one,
    one_mul, armHigherImbalanceGuard]
  constructor <;> rintro ⟨hp,hx⟩ <;> exact ⟨hp,by linarith⟩

theorem translatedFoldGuardExpr_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (translatedFoldGuardExpr D M u).cont env x ↔ armHigherFoldGuard D M u x := by
  simp only [translatedFoldGuardExpr, Guard.cont, translatedPolarGuardExpr_cont,
    translatedStatic_cont, decide_eq_true_eq, translatedAtom_cont, ↓reduceIte,
    Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one, Rat.cast_mul,
    one_mul, neg_mul, armHigherFoldGuard]
  constructor <;> rintro ⟨hp,ho,hl,hh,hs⟩ <;> exact ⟨hp,ho,by linarith,by linarith,hs⟩


/-- Exact scaling with all live floor-bound indices in the supplied environment. -/
theorem translatedImbalanceExpr_scaled (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (env : List ℤ) (n p : ℕ) (hn : 0<n) :
    (translatedImbalanceExpr D M).discAt env n p=(n:ℝ)*(translatedImbalanceExpr D M).contAt env ((p:ℝ)/n) :=
  translatedImbalanceExpr_exact D M env n p hn

theorem translatedFoldExpr_scaled (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (env : List ℤ) (n p : ℕ) (hn : 0<n) :
    (translatedFoldExpr D M).discAt env n p=(n:ℝ)*(translatedFoldExpr D M).contAt env ((p:ℝ)/n) :=
  translatedFoldExpr_exact D M env n p hn

theorem translatedImbalanceExpr_disc (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u n p : ℕ) (hn : 0<n) :
    (translatedImbalanceExpr D M).disc n p=(n:ℝ)*armHigherImbalance D M u ((p:ℝ)/n) := by
  rw [GExpr.disc,translatedImbalanceExpr_scaled D M [] n p hn,translatedImbalanceExpr_cont D M u]

theorem translatedFoldExpr_disc (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u n p : ℕ) (hn : 0<n) :
    (translatedFoldExpr D M).disc n p=(n:ℝ)*armHigherFold D M u ((p:ℝ)/n) := by
  rw [GExpr.disc,translatedFoldExpr_scaled D M [] n p hn,translatedFoldExpr_cont D M u]

private theorem translatedAtom_disc (a b : ℚ) (strict : Bool) (env : List ℤ) (n p : ℕ) :
    (translatedAtom a b strict).disc env n p ↔ (translatedAtom a b strict).cont env ((p:ℝ)/n) := by
  simp [translatedAtom,Guard.disc,Guard.cont,Affine.disc,Affine.cont,Coeff.eval,ICoeff.eval]

private theorem translatedStatic_disc (b : Bool) (env : List ℤ) (n p : ℕ) :
    (translatedStatic b).disc env n p ↔ (translatedStatic b).cont env ((p:ℝ)/n) := by
  rfl

private theorem translatedPolarGuardExpr_disc (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (n p : ℕ) :
    (translatedPolarGuardExpr D M u).disc env n p ↔
      (translatedPolarGuardExpr D M u).cont env ((p:ℝ)/n) := by
  simp only [translatedPolarGuardExpr,translatedPositiveWindow,Guard.disc,Guard.cont,
    translatedAtom_disc,translatedStatic_disc]

theorem translatedImbalanceGuardExpr_disc (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (n p : ℕ) :
    (translatedImbalanceGuardExpr D M u).disc env n p ↔ armHigherImbalanceGuard D M u ((p:ℝ)/n) := by
  rw [← translatedImbalanceGuardExpr_cont D M u env ((p:ℝ)/n)]
  simp only [translatedImbalanceGuardExpr,Guard.disc,Guard.cont,translatedPolarGuardExpr_disc,translatedAtom_disc]

theorem translatedFoldGuardExpr_disc (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (n p : ℕ) :
    (translatedFoldGuardExpr D M u).disc env n p ↔ armHigherFoldGuard D M u ((p:ℝ)/n) := by
  rw [← translatedFoldGuardExpr_cont D M u env ((p:ℝ)/n)]
  simp only [translatedFoldGuardExpr,Guard.disc,Guard.cont,translatedPolarGuardExpr_disc,translatedAtom_disc,translatedStatic_disc]

#print axioms translatedImbalanceExpr_cont
#print axioms translatedFoldExpr_cont
#print axioms translatedImbalanceExpr_disc
#print axioms translatedFoldExpr_disc
#print axioms translatedImbalanceGuardExpr_disc
#print axioms translatedFoldGuardExpr_disc
end CatalanCore.Uniform.Content.Generic.UR
