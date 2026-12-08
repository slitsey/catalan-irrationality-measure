module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Interval
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Row2.Value

/-- Extensions to the existing design-independent rational ball arithmetic. -/
def inverseBall (A : Ball) : Ball := ⟨1/A.c,A.r/((A.c-A.r)*A.c)⟩
def sqrtBall (lo hi : ℚ) : Ball := ⟨(lo+hi)/2,(hi-lo)/2⟩

theorem centered_bounds {lo hi : ℚ} {x : ℝ} (h : (sqrtBall lo hi).Holds x) :
    (lo:ℝ) ≤ x ∧ x ≤ hi := by
  unfold sqrtBall Ball.Holds at h
  push_cast at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem ball_bounds {A : Ball} {x : ℝ} (h : A.Holds x) :
    (A.c:ℝ)-A.r ≤ x ∧ x ≤ (A.c:ℝ)+A.r := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem inverseBall_sound {A : Ball} {x : ℝ} (hx : A.Holds x)
    (h : A.r < A.c) : (inverseBall A).Holds (1/x) := by
  have hr : (0:ℝ) ≤ A.r := (abs_nonneg _).trans hx
  have hc : (A.r:ℝ) < A.c := by exact_mod_cast h
  have hcp : (0:ℝ) < A.c := by linarith
  have hlo := (ball_bounds hx).1
  have hxp : 0 < x := by linarith
  change |1/x-((1/A.c:ℚ):ℝ)| ≤ ((A.r/((A.c-A.r)*A.c):ℚ):ℝ)
  push_cast
  calc
    |1/x-1/(A.c:ℝ)| = |x-(A.c:ℝ)|/(x*(A.c:ℝ)) := by
      rw [show 1/x-1/(A.c:ℝ) = -(x-A.c)/(x*(A.c:ℝ)) by field_simp; ring]
      rw [abs_div,abs_neg,abs_of_pos (mul_pos hxp hcp)]
    _ ≤ (A.r:ℝ)/(((A.c:ℝ)-A.r)*A.c) := by
      gcongr
      exact hx

theorem sqrtBall_sound {A : Ball} {x : ℝ} {lo hi : ℚ} (hx : A.Holds x)
    (hl : 0 ≤ lo) (hu : lo ≤ hi)
    (hlo : lo^2 ≤ A.c-A.r) (hhi : A.c+A.r ≤ hi^2) :
    (sqrtBall lo hi).Holds (Real.sqrt x) := by
  have hb := ball_bounds hx
  have hl' : (0:ℝ) ≤ lo := by exact_mod_cast hl
  have hu' : (lo:ℝ) ≤ hi := by exact_mod_cast hu
  have hlo' : (lo:ℝ)^2 ≤ (A.c:ℝ)-A.r := by exact_mod_cast hlo
  have hhi' : (A.c:ℝ)+A.r ≤ (hi:ℝ)^2 := by exact_mod_cast hhi
  have hx0 : 0 ≤ x := by nlinarith [sq_nonneg (lo:ℝ)]
  have hs := Real.sq_sqrt hx0
  have hsn := Real.sqrt_nonneg x
  unfold Ball.Holds sqrtBall
  push_cast
  apply abs_le.mpr
  constructor <;> nlinarith

theorem recenter_sound {A : Ball} {x : ℝ} {lo hi : ℚ} (hx : A.Holds x)
    (hl : lo ≤ A.c-A.r) (hu : A.c+A.r ≤ hi) : (sqrtBall lo hi).Holds x := by
  have hb := ball_bounds hx
  have hl' : (lo:ℝ) ≤ (A.c:ℝ)-A.r := by exact_mod_cast hl
  have hu' : (A.c:ℝ)+A.r ≤ (hi:ℝ) := by exact_mod_cast hu
  unfold Ball.Holds sqrtBall
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

def absoluteBall (A : Ball) : Ball := ⟨|A.c|,A.r⟩
theorem absoluteBall_sound {A : Ball} {x : ℝ} (h : A.Holds x) : (absoluteBall A).Holds |x| := by
  unfold Ball.Holds absoluteBall at *
  push_cast
  exact (abs_abs_sub_abs_le_abs_sub x (A.c:ℝ)).trans h

inductive NumericExpr (n : ℕ) where
  | lit : ℚ → NumericExpr n
  | var : Fin n → NumericExpr n
  | add : NumericExpr n → NumericExpr n → NumericExpr n
  | neg : NumericExpr n → NumericExpr n
  | mul : NumericExpr n → NumericExpr n → NumericExpr n
  | inv : NumericExpr n → NumericExpr n
  | abs : NumericExpr n → NumericExpr n
  | sqrt : NumericExpr n → ℚ → ℚ → NumericExpr n
  | cut : NumericExpr n → ℚ → ℚ → NumericExpr n

noncomputable def NumericExpr.eval {n : ℕ} (xs : Fin n → ℝ) : NumericExpr n → ℝ
  | .lit q => q
  | .var i => xs i
  | .add a b => a.eval xs+b.eval xs
  | .neg a => -a.eval xs
  | .mul a b => a.eval xs*b.eval xs
  | .inv a => 1/a.eval xs
  | .abs a => |a.eval xs|
  | .sqrt a _ _ => Real.sqrt (a.eval xs)
  | .cut a _ _ => a.eval xs

def NumericExpr.enclose {n : ℕ} (xs : Fin n → Ball) : NumericExpr n → Ball
  | .lit q => ⟨q,0⟩
  | .var i => xs i
  | .add a b => (a.enclose xs).add (b.enclose xs)
  | .neg a => (a.enclose xs).neg
  | .mul a b => (a.enclose xs).mul (b.enclose xs)
  | .inv a => inverseBall (a.enclose xs)
  | .abs a => absoluteBall (a.enclose xs)
  | .sqrt _ lo hi => sqrtBall lo hi
  | .cut _ lo hi => sqrtBall lo hi

def NumericExpr.Valid {n : ℕ} (xs : Fin n → Ball) : NumericExpr n → Prop
  | .lit _ => True
  | .var _ => True
  | .add a b => a.Valid xs ∧ b.Valid xs
  | .neg a => a.Valid xs
  | .abs a => a.Valid xs
  | .mul a b => a.Valid xs ∧ b.Valid xs
  | .inv a => a.Valid xs ∧ (a.enclose xs).r < (a.enclose xs).c
  | .sqrt a lo hi => a.Valid xs ∧ 0 ≤ lo ∧ lo ≤ hi ∧
      lo^2 ≤ (a.enclose xs).c-(a.enclose xs).r ∧
      (a.enclose xs).c+(a.enclose xs).r ≤ hi^2

  | .cut a lo hi => a.Valid xs ∧ lo ≤ (a.enclose xs).c-(a.enclose xs).r ∧
      (a.enclose xs).c+(a.enclose xs).r ≤ hi

def NumericExpr.validDecidable {n : ℕ} (xs : Fin n → Ball) (e : NumericExpr n) : Decidable (e.Valid xs) :=
  match e with
  | .lit _ => by unfold Valid; infer_instance
  | .var _ => by unfold Valid; infer_instance
  | .add a b => by
    letI := a.validDecidable xs
    letI := b.validDecidable xs
    unfold Valid
    infer_instance
  | .neg a => a.validDecidable xs
  | .abs a => a.validDecidable xs
  | .mul a b => by
    letI := a.validDecidable xs
    letI := b.validDecidable xs
    unfold Valid
    infer_instance
  | .inv a => by
    letI := a.validDecidable xs
    unfold Valid
    infer_instance
  | .sqrt a lo hi => by
    letI := a.validDecidable xs
    unfold Valid
    infer_instance
  | .cut a lo hi => by
    letI := a.validDecidable xs
    unfold Valid
    infer_instance
instance {n : ℕ} (xs : Fin n → Ball) (e : NumericExpr n) : Decidable (e.Valid xs) := e.validDecidable xs
theorem NumericExpr.sound {n : ℕ} {xs : Fin n → ℝ} {bs : Fin n → Ball}
    (h : ∀ i, (bs i).Holds (xs i)) (e : NumericExpr n) (hv : e.Valid bs) :
    (e.enclose bs).Holds (e.eval xs) := by
  induction e with
  | lit q => simp [enclose,eval,Ball.Holds]
  | var i => exact h i
  | add a b ha hb => exact Ball.add_sound (ha hv.1) (hb hv.2)
  | neg a ha => exact Ball.neg_sound (ha hv)
  | abs a ha => exact absoluteBall_sound (ha hv)
  | mul a b ha hb => exact Ball.mul_sound (ha hv.1) (hb hv.2)
  | inv a ha => exact inverseBall_sound (ha hv.1) hv.2
  | sqrt a lo hi ha => exact sqrtBall_sound (ha hv.1) hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
  | cut a lo hi ha => exact recenter_sound (ha hv.1) hv.2.1 hv.2.2
#print axioms NumericExpr.sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple






