module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompact
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityPartition

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

def GuardedDensity.ICoeff.bound (envB : ℕ) : ICoeff → ℕ
  | .constant z => z.natAbs
  | .index _ => envB
  | .add a b => a.bound envB + b.bound envB
  | .mul a b => a.bound envB * b.bound envB

def GuardedDensity.Coeff.bound (envB : ℕ) (c : Coeff) : ℚ := |c.factor| * (c.index.bound envB : ℚ)

/-- Bound on |a| over the compact head. -/
def GuardedDensity.Affine.valBound (envB : ℕ) (X U : ℚ) (a : Affine) : ℚ :=
  a.intercept.bound envB + a.slope.bound envB * max X U + a.offset.bound envB

/-- Bound on the number of jumps of the floor of `a` over the compact head. -/
def GuardedDensity.Affine.jumps (envB : ℕ) (X U : ℚ) (a : Affine) : ℕ :=
  ⌈2 * a.slope.bound envB * max X U⌉₊ + 1

def GuardedDensity.IExpr.bound (envB : ℕ) (X U : ℚ) : IExpr → ℕ
  | .coefficient c => c.bound envB
  | .floor a => ⌈a.valBound envB X U⌉₊ + 1
  | .add a b => a.bound envB X U + b.bound envB X U
  | .neg a => a.bound envB X U
  | .mul a b => a.bound envB X U * b.bound envB X U
  | .mod a m => a.bound envB X U + m   -- a % 0 = a, as in IExpr.valueBound (GuardedDensityCompact:48)


namespace GuardedDensity

private def EnvBound (B : ℕ) (env : List ℤ) : Prop :=
  ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)

private theorem icoeff_bound (c : ICoeff) (B : ℕ) (env : List ℤ) (he : EnvBound B env) :
    |(c.eval env : ℝ)| ≤ (c.bound B : ℝ) := by
  induction c with
  | constant z => simp [ICoeff.eval,ICoeff.bound]
  | index k =>
    simp only [ICoeff.eval,ICoeff.bound]
    cases hk : env[k]? with
    | none => simp
    | some z =>
      simpa only [Option.getD_some] using he z (List.mem_of_getElem? hk)
  | add a b ha hb =>
    simp only [ICoeff.eval,ICoeff.bound,Int.cast_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  | mul a b ha hb =>
    simp only [ICoeff.eval,ICoeff.bound,Int.cast_mul,Nat.cast_mul,abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (Nat.cast_nonneg _)

private theorem coeff_bound_nonneg (c : Coeff) (B : ℕ) : 0 ≤ c.bound B := by
  exact mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

private theorem coeff_bound (c : Coeff) (B : ℕ) (env : List ℤ) (he : EnvBound B env) :
    |(c.eval env : ℝ)| ≤ (c.bound B : ℝ) := by
  simp only [Coeff.eval,Coeff.bound,Rat.cast_mul,Rat.cast_abs,Rat.cast_natCast,
    Rat.cast_intCast,abs_mul]
  exact mul_le_mul_of_nonneg_left (icoeff_bound c.index B env he) (abs_nonneg _)

private theorem affine_bound_nonneg (a : Affine) (B : ℕ) (X U : ℚ)
    (hR : 0 ≤ max X U) : 0 ≤ a.valBound B X U := by
  exact add_nonneg (add_nonneg (coeff_bound_nonneg _ _)
    (mul_nonneg (coeff_bound_nonneg _ _) hR)) (coeff_bound_nonneg _ _)

private theorem affine_magnitude_bound (a : Affine) (B : ℕ) (X U : ℚ) (env : List ℤ)
    (he : EnvBound B env) (hR : 0 ≤ max X U) :
    a.magnitude (max X U : ℚ) env ≤ (a.valBound B X U : ℝ) := by
  have hi := coeff_bound a.intercept B env he
  have hs := coeff_bound a.slope B env he
  have ho : (0 : ℝ) ≤ (a.offset.bound B : ℚ) := Rat.cast_nonneg.mpr (coeff_bound_nonneg _ _)
  have hRR : (0 : ℝ) ≤ (max X U : ℚ) := Rat.cast_nonneg.mpr hR
  have hm := mul_le_mul_of_nonneg_right hs hRR
  simp only [Affine.magnitude,Affine.valBound,Rat.cast_add,Rat.cast_mul] at *
  linarith

private theorem iexpr_value_bound (a : IExpr) (B : ℕ) (X U : ℚ) (env : List ℤ)
    (he : EnvBound B env) (hR : 0 ≤ max X U) :
    a.valueBound (max X U : ℚ) env ≤ (a.bound B X U : ℝ) := by
  have hRR : (0 : ℝ) ≤ (max X U : ℚ) := Rat.cast_nonneg.mpr hR
  induction a with
  | coefficient c => exact icoeff_bound c B env he
  | floor a =>
    have hm := affine_magnitude_bound a B X U env he hR
    have hc : (a.valBound B X U : ℝ) ≤ (⌈a.valBound B X U⌉₊ : ℝ) := by
      exact_mod_cast Nat.le_ceil (a.valBound B X U)
    simp only [IExpr.valueBound,IExpr.bound,Nat.cast_add,Nat.cast_one]
    linarith
  | add a b ha hb =>
    simpa only [IExpr.valueBound,IExpr.bound,Nat.cast_add] using add_le_add ha hb
  | neg a ha => exact ha
  | mul a b ha hb =>
    simpa only [IExpr.valueBound,IExpr.bound,Nat.cast_mul] using
      mul_le_mul ha hb (b.valueBound_nonneg _ _ hRR) (Nat.cast_nonneg _)
  | mod a m ha =>
    simpa only [IExpr.valueBound,IExpr.bound,Nat.cast_add] using
      add_le_add ha (le_refl (m : ℝ))

private theorem iexpr_abs_bound (a : IExpr) (B : ℕ) (X U : ℚ) (env : List ℤ) (x : ℝ)
    (he : EnvBound B env) (hR : 0 ≤ max X U)
    (hcoord : |x| ≤ (max X U : ℚ) ∧ |x⁻¹| ≤ (max X U : ℚ)) :
    |(a.cont env x : ℝ)| ≤ (a.bound B X U : ℝ) :=
  (a.abs_cont_le (max X U : ℚ) env x (Rat.cast_nonneg.mpr hR) hcoord).trans
    (iexpr_value_bound a B X U env he hR)

def IExpr.headBoundSyntaxFloors (B : ℕ) (X U : ℚ) : IExpr → ℕ
  | .coefficient _ => 0
  | .floor a => (IExpr.floor a).bound B X U
  | .add a b => max (a.headBoundSyntaxFloors B X U) (b.headBoundSyntaxFloors B X U)
  | .neg a => a.headBoundSyntaxFloors B X U
  | .mul a b => max (a.headBoundSyntaxFloors B X U) (b.headBoundSyntaxFloors B X U)
  | .mod a _ => a.headBoundSyntaxFloors B X U

private theorem iexpr_floor_spec (a : IExpr) (B N : ℕ) (X U : ℚ) (env : List ℤ) (x : ℝ)
    (he : EnvBound B env) (hR : 0 ≤ max X U)
    (hcoord : |x| ≤ (max X U : ℚ) ∧ |x⁻¹| ≤ (max X U : ℚ))
    (hN : a.headBoundSyntaxFloors B X U ≤ N) : a.FloorBound N env x := by
  induction a with
  | coefficient _ => trivial
  | floor a =>
    have h := (iexpr_abs_bound (.floor a) B X U env x he hR hcoord).trans
      (show ((IExpr.floor a).bound B X U : ℝ) ≤ N by exact_mod_cast hN)
    have hZ : -(N : ℤ) ≤ (IExpr.floor a).cont env x ∧ (IExpr.floor a).cont env x ≤ N := by
      have hR := abs_le.mp h
      exact ⟨by exact_mod_cast hR.1,by exact_mod_cast hR.2⟩
    exact hZ
  | add a b ha hb =>
    exact ⟨ha (le_trans (Nat.le_max_left _ _) hN),hb (le_trans (Nat.le_max_right _ _) hN)⟩
  | neg a ha => exact ha hN
  | mul a b ha hb =>
    exact ⟨ha (le_trans (Nat.le_max_left _ _) hN),hb (le_trans (Nat.le_max_right _ _) hN)⟩
  | mod a _ ha => exact ha hN

def Guard.headBoundSyntaxFloors (B : ℕ) (X U : ℚ) : Guard → ℕ
  | .affine _ _ => 0
  | .integer a b _ => max (a.headBoundSyntaxFloors B X U) (b.headBoundSyntaxFloors B X U)
  | .and a b => max (a.headBoundSyntaxFloors B X U) (b.headBoundSyntaxFloors B X U)
  | .or a b => max (a.headBoundSyntaxFloors B X U) (b.headBoundSyntaxFloors B X U)
  | .not a => a.headBoundSyntaxFloors B X U

private theorem guard_floor_spec (g : Guard) (B N : ℕ) (X U : ℚ) (env : List ℤ) (x : ℝ)
    (he : EnvBound B env) (hR : 0 ≤ max X U)
    (hcoord : |x| ≤ (max X U : ℚ) ∧ |x⁻¹| ≤ (max X U : ℚ))
    (hN : g.headBoundSyntaxFloors B X U ≤ N) : g.FloorBound N env x := by
  induction g with
  | affine _ _ => trivial
  | integer a b _ =>
    exact ⟨iexpr_floor_spec a B N X U env x he hR hcoord ((Nat.le_max_left _ _).trans hN),
      iexpr_floor_spec b B N X U env x he hR hcoord ((Nat.le_max_right _ _).trans hN)⟩
  | and a b ha hb =>
    exact ⟨ha ((Nat.le_max_left _ _).trans hN),hb ((Nat.le_max_right _ _).trans hN)⟩
  | or a b ha hb =>
    exact ⟨ha ((Nat.le_max_left _ _).trans hN),hb ((Nat.le_max_right _ _).trans hN)⟩
  | not a ha => exact ha hN

private theorem env_cons (B C : ℕ) (env : List ℤ) (z : ℤ)
    (he : EnvBound B env) (hz : |(z : ℝ)| ≤ C) : EnvBound (max B C) (z::env) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hz.trans (by exact_mod_cast Nat.le_max_right B C)
  · exact (he w hw).trans (by exact_mod_cast Nat.le_max_left B C)

private theorem label_abs (order : List ℤ) (z : ℤ) (hz : z ∈ order) :
    |(z : ℝ)| ≤ (((order.map Int.natAbs).foldr Nat.max 0 : ℕ) : ℝ) := by
  suffices z.natAbs ≤ (order.map Int.natAbs).foldr Nat.max 0 by
    have hcast : (z.natAbs : ℝ) ≤ (((order.map Int.natAbs).foldr Nat.max 0 : ℕ) : ℝ) := by
      exact_mod_cast this
    simpa using hcast
  induction order with
  | nil => simp at hz
  | cons a as ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.le_max_left _ _
    · exact (ih hz).trans (Nat.le_max_right _ _)

end GuardedDensity
open GuardedDensity

def GExpr.HeadBound.syntaxFloorBound (B : ℕ) (X U : ℚ) : GExpr → ℕ
  | .affine _ _ _ => 0
  | .integer a => a.headBoundSyntaxFloors B X U
  | .add a b => Max.max (GExpr.HeadBound.syntaxFloorBound B X U a) (GExpr.HeadBound.syntaxFloorBound B X U b)
  | .scale _ a => GExpr.HeadBound.syntaxFloorBound B X U a
  | .indexScale _ a => GExpr.HeadBound.syntaxFloorBound B X U a
  | .choose g a b => Max.max (g.headBoundSyntaxFloors B X U)
      (Max.max (GExpr.HeadBound.syntaxFloorBound B X U a) (GExpr.HeadBound.syntaxFloorBound B X U b))
  | .min a b => Max.max (GExpr.HeadBound.syntaxFloorBound B X U a) (GExpr.HeadBound.syntaxFloorBound B X U b)
  | .max a b => Max.max (GExpr.HeadBound.syntaxFloorBound B X U a) (GExpr.HeadBound.syntaxFloorBound B X U b)
  | .sum lo hi body => Max.max (lo.headBoundSyntaxFloors B X U) (Max.max (hi.headBoundSyntaxFloors B X U)
      (GExpr.HeadBound.syntaxFloorBound (Max.max B (lo.bound B X U+hi.bound B X U)) X U body))
  | .labels order body => GExpr.HeadBound.syntaxFloorBound (Max.max B ((order.map Int.natAbs).foldr Nat.max 0)) X U body
  | .residue a => (IExpr.floor a.toAffine).headBoundSyntaxFloors B X U

private theorem syntax_floor_spec (E : GExpr) (B N : ℕ) (X U : ℚ) (env : List ℤ) (x : ℝ)
    (he : EnvBound B env) (hR : 0 ≤ Max.max X U)
    (hcoord : |x| ≤ (Max.max X U : ℚ) ∧ |x⁻¹| ≤ (Max.max X U : ℚ))
    (hN : GExpr.HeadBound.syntaxFloorBound B X U E ≤ N) : E.FloorBound N env x := by
  induction E generalizing B env with
  | affine _ _ _ => trivial
  | integer a => exact iexpr_floor_spec a B N X U env x he hR hcoord hN
  | add a b ha hb =>
    exact ⟨ha B env he ((Nat.le_max_left _ _).trans hN),hb B env he ((Nat.le_max_right _ _).trans hN)⟩
  | scale c a ha => exact ha B env he hN
  | indexScale c a ha => exact ha B env he hN
  | choose g a b ha hb =>
    refine ⟨guard_floor_spec g B N X U env x he hR hcoord ((Nat.le_max_left _ _).trans hN),?_⟩
    have hA := ha B env he ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hN))
    have hB := hb B env he ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hN))
    split <;> assumption
  | min a b ha hb =>
    exact ⟨ha B env he ((Nat.le_max_left _ _).trans hN),hb B env he ((Nat.le_max_right _ _).trans hN)⟩
  | max a b ha hb =>
    exact ⟨ha B env he ((Nat.le_max_left _ _).trans hN),hb B env he ((Nat.le_max_right _ _).trans hN)⟩
  | sum lo hi body ih =>
    refine ⟨iexpr_floor_spec lo B N X U env x he hR hcoord ((Nat.le_max_left _ _).trans hN),
      iexpr_floor_spec hi B N X U env x he hR hcoord
        ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hN)),?_⟩
    intro i hi'
    have hm := (mem_indices_iff _ _ _).mp hi'
    have hl := abs_le.mp (iexpr_abs_bound lo B X U env x he hR hcoord)
    have hh := abs_le.mp (iexpr_abs_bound hi B X U env x he hR hcoord)
    have hia : |(i : ℝ)| ≤ ((lo.bound B X U+hi.bound B X U : ℕ) : ℝ) := by
      have him : (lo.cont env x : ℝ) ≤ i ∧ (i : ℝ) ≤ hi.cont env x := by
        exact ⟨by exact_mod_cast hm.1,by exact_mod_cast hm.2⟩
      rw [Nat.cast_add]
      apply abs_le.mpr
      constructor <;> nlinarith only [hl.1,hh.2,him.1,him.2,Nat.cast_nonneg (α := ℝ) (lo.bound B X U),Nat.cast_nonneg (α := ℝ) (hi.bound B X U)]
    exact ih _ (i::env) (env_cons B _ env i he hia)
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hN))
  | labels order body ih =>
    intro i hi
    exact ih _ (i::env) (env_cons B _ env i he (label_abs order i hi)) hN
  | residue a => exact iexpr_floor_spec _ B N X U env x he hR hcoord hN

/-- CS01. Computable compact-head floor bound, with all index environments bounded syntactically. -/
def GExpr.headBoundC (E : GExpr) (X U : ℚ) : ℕ := GExpr.HeadBound.syntaxFloorBound 0 X U E

theorem GExpr.headBoundC_spec (E : GExpr) {X : ℚ} (h : E.WFCore X) {U : ℚ} (hU : 0 < U)
    (hUX : 1 / X ≤ U) :
    ∀ x : ℝ, (U : ℝ)⁻¹ ≤ x → x ≤ (X : ℝ) → E.FloorBound (E.headBoundC X U) [] x := by
  intro x hx hxX
  have hUR : (0 : ℝ)<U := Rat.cast_pos.mpr hU
  have hx0 : 0<x := (inv_pos.mpr hUR).trans_le hx
  have hc : |x| ≤ (Max.max X U : ℚ) ∧ |x⁻¹| ≤ (Max.max X U : ℚ) := by
    constructor
    · rw [abs_of_pos hx0]
      exact hxX.trans (by exact_mod_cast le_max_left X U)
    · rw [abs_of_pos (inv_pos.mpr hx0)]
      have hu : x⁻¹ ≤ (U : ℝ) := by
        simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hUR) hx
      exact hu.trans (by exact_mod_cast le_max_right X U)
  exact syntax_floor_spec E 0 _ X U [] x (by simp [EnvBound])
    (h.window_pos.le.trans (le_max_left _ _)) hc (le_refl _)

/-- Reusable coefficient bound for the head's jump-count proof. -/
theorem GExpr.HeadBound.coeff_abs_le (c : Coeff) (B : ℕ) (env : List ℤ)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    |(c.eval env : ℝ)| ≤ (c.bound B : ℝ) :=
  GuardedDensity.coeff_bound c B env he

/-- The existing syntax magnitude bound, exposed for the seam-count proof. -/
theorem GExpr.HeadBound.integer_abs_le (a : IExpr) (B : ℕ) (X U : ℚ)
    (env : List ℤ) (x : ℝ) (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ))
    (hR : 0 ≤ Max.max X U)
    (hcoord : |x| ≤ (Max.max X U : ℚ) ∧ |x⁻¹| ≤ (Max.max X U : ℚ)) :
    |(a.cont env x : ℝ)| ≤ (a.bound B X U : ℝ) :=
  GuardedDensity.iexpr_abs_bound a B X U env x he hR hcoord

theorem GExpr.HeadBound.label_abs_le (order : List ℤ) (z : ℤ) (hz : z ∈ order) :
    |(z : ℝ)| ≤ (((order.map Int.natAbs).foldr Nat.max 0 : ℕ) : ℝ) :=
  GuardedDensity.label_abs order z hz

theorem GExpr.HeadBound.env_cons_abs_le (B C : ℕ) (env : List ℤ) (z : ℤ)
    (he : ∀ w ∈ env, |(w : ℝ)| ≤ (B : ℝ)) (hz : |(z : ℝ)| ≤ (C : ℝ)) :
    ∀ w ∈ z::env, |(w : ℝ)| ≤ (Nat.max B C : ℝ) :=
  GuardedDensity.env_cons B C env z he hz

theorem GExpr.HeadBound.head_coordinates (X U : ℚ) (hU : 0 < U) (x : ℝ)
    (hx : ((1/U : ℚ) : ℝ) ≤ x) (hxX : x ≤ (X : ℝ)) :
    |x| ≤ (Max.max X U : ℚ) ∧ |x⁻¹| ≤ (Max.max X U : ℚ) := by
  have hUR : 0 < (U : ℝ) := Rat.cast_pos.mpr hU
  have hxU : (U : ℝ)⁻¹ ≤ x := by
    simpa only [Rat.cast_div,Rat.cast_one,one_div,Rat.cast_inv] using hx
  have hx0 : 0 < x := (inv_pos.mpr hUR).trans_le hxU
  constructor
  · rw [abs_of_pos hx0]
    exact hxX.trans (by exact_mod_cast le_max_left X U)
  · rw [abs_of_pos (inv_pos.mpr hx0)]
    have hu : x⁻¹ ≤ (U : ℝ) := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hUR) hxU
    exact hu.trans (by exact_mod_cast le_max_right X U)

#print axioms GExpr.headBoundC_spec
end CatalanCore.Uniform.Content.Generic.UR
