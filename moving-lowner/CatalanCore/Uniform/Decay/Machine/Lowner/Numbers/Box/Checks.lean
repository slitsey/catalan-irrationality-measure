module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Scalar
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.MappedSound

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.CurveSign
open SolveAux

/-- Finite rational interval tests, with integral values supplied as finitely
many independently certified leaves. No contour predicate occurs here. -/
inductive Relation where
  | positive | nonnegative | negative | nonpositive | nonzero | zero
  deriving DecidableEq

structure Guard (n m : ℕ) where
  expression : Expr n m
  relation : Relation

noncomputable def Relation.Holds (r : Relation) (x : ℝ) : Prop :=
  match r with
  | .positive => 0< x
  | .nonnegative => 0≤ x
  | .negative => x<0
  | .nonpositive => x≤0
  | .nonzero => x≠0
  | .zero => x=0

def Relation.check (r : Relation) (I : RatInterval) : Bool :=
  match r with
  | .positive => I.strictPositive
  | .nonnegative => decide (0≤ I.lo)
  | .negative => I.strictNegative
  | .nonpositive => decide (I.hi≤0)
  | .nonzero => I.excludesZero
  | .zero => decide (I.lo=0 ∧ I.hi=0)

 theorem Relation.check_sound (r : Relation) (I : RatInterval) {x : ℝ}
    (hx : I.Contains x) (h : r.check I= true) : r.Holds x := by
  cases r with
  | positive => exact RatInterval.pos_of_strictPositive h hx
  | negative => exact RatInterval.neg_of_strictNegative h hx
  | nonzero => exact RatInterval.ne_zero_of_excludesZero h hx
  | nonnegative =>
    have hh : (0 : ℚ)≤ I.lo := of_decide_eq_true h
    exact (Rat.cast_nonneg.mpr hh).trans hx.1
  | nonpositive =>
    have hh : I.hi≤(0 : ℚ) := of_decide_eq_true h
    exact hx.2.trans (Rat.cast_nonpos.mpr hh)
  | zero =>
    have hh : I.lo=0 ∧ I.hi=0 := of_decide_eq_true h
    apply le_antisymm
    · simpa only [hh.2,Rat.cast_zero] using hx.2
    · simpa only [hh.1,Rat.cast_zero] using hx.1

def Guard.enclosure {n m : ℕ} (g : Guard n m) (lo hi : Fin n→ℚ) (values : Fin m→RatInterval) : RatInterval :=
  (g.expression.jet (fun i=>⟨lo i,hi i⟩) values (fun _ _=> RatInterval.point 0)).value

def Guard.check {n m : ℕ} (g : Guard n m) (lo hi : Fin n→ℚ) (values : Fin m→RatInterval) : Bool :=
  g.relation.check (g.enclosure lo hi values)

noncomputable def Guard.Holds {n m : ℕ} (g : Guard n m) (x : Fin n→ℝ) (values : Fin m→ℝ) : Prop :=
  g.relation.Holds (g.expression.value x values)

 theorem Guard.check_sound {n m : ℕ} (g : Guard n m) (lo hi : Fin n→ℚ)
    (values : Fin m→RatInterval) {x : Fin n→ℝ} (hx : InBox lo hi x)
    {v : Fin m→ℝ} (hv : ∀ j,(values j).Contains (v j))
    (h : g.check lo hi values= true) : g.Holds x v := by
  apply Relation.check_sound _ (g.enclosure lo hi values) _ h
  exact (g.expression.jet_contains (fun i=> show (⟨lo i,hi i⟩ : RatInterval).Contains (x i) from hx i)
    hv (d := fun _ _=>0) (fun _ _=> by simpa only [Rat.cast_zero] using RatInterval.contains_point 0)).1

def checkAll {n m : ℕ} (guards : List (Guard n m)) (lo hi : Fin n→ℚ) (values : Fin m→RatInterval) : Bool :=
  guards.all (fun g=> g.check lo hi values)

 theorem checkAll_sound {n m : ℕ} (guards : List (Guard n m)) (lo hi : Fin n→ℚ)
    (values : Fin m→RatInterval) {x : Fin n→ℝ} (hx : InBox lo hi x)
    {v : Fin m→ℝ} (hv : ∀ j,(values j).Contains (v j)) (h : checkAll guards lo hi values= true) :
    ∀ g∈guards,g.Holds x v := by
  intro g hg
  exact g.check_sound lo hi values hx hv (List.all_eq_true.mp h g hg)

#print axioms checkAll_sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
