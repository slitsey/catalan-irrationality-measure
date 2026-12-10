module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Log
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Row2.Value

/-- Logarithmic leaves carry two rational endpoint certificates. -/
inductive ValueExpr (n : ℕ) where
  | algebraic : NumericExpr n → ValueExpr n
  | log (a : NumericExpr n) (lo hi : ℚ) (lc : LogBound lo) (hc : LogBound hi)
  | add : ValueExpr n → ValueExpr n → ValueExpr n
  | neg : ValueExpr n → ValueExpr n
  | mul : ValueExpr n → ValueExpr n → ValueExpr n

noncomputable def ValueExpr.eval {n : ℕ} (xs : Fin n → ℝ) : ValueExpr n → ℝ
  | .algebraic a => a.eval xs
  | .log a _ _ _ _ => Real.log (a.eval xs)
  | .add a b => a.eval xs+b.eval xs
  | .neg a => -a.eval xs
  | .mul a b => a.eval xs*b.eval xs

def logEndpoints {lo hi : ℚ} (lc : LogBound lo) (hc : LogBound hi) : Ball :=
  sqrtBall (lc.enclose.c-lc.enclose.r) (hc.enclose.c+hc.enclose.r)

def ValueExpr.enclose {n : ℕ} (xs : Fin n → Ball) : ValueExpr n → Ball
  | .algebraic a => a.enclose xs
  | .log _ _ _ lc hc => logEndpoints lc hc
  | .add a b => (a.enclose xs).add (b.enclose xs)
  | .neg a => (a.enclose xs).neg
  | .mul a b => (a.enclose xs).mul (b.enclose xs)

def ValueExpr.Valid {n : ℕ} (xs : Fin n → Ball) : ValueExpr n → Prop
  | .algebraic a => a.Valid xs
  | .log a lo hi _ _ => a.Valid xs ∧ 0 < lo ∧
      lo ≤ (a.enclose xs).c-(a.enclose xs).r ∧ (a.enclose xs).c+(a.enclose xs).r ≤ hi
  | .add a b => a.Valid xs ∧ b.Valid xs
  | .neg a => a.Valid xs
  | .mul a b => a.Valid xs ∧ b.Valid xs

def ValueExpr.validDecidable {n : ℕ} (xs : Fin n → Ball) (e : ValueExpr n) : Decidable (e.Valid xs) :=
  match e with
  | .algebraic a => a.validDecidable xs
  | .log a lo hi lc hc => by
    letI := a.validDecidable xs
    unfold Valid
    infer_instance
  | .add a b => by
    letI := a.validDecidable xs
    letI := b.validDecidable xs
    unfold Valid
    infer_instance
  | .neg a => a.validDecidable xs
  | .mul a b => by
    letI := a.validDecidable xs
    letI := b.validDecidable xs
    unfold Valid
    infer_instance
instance {n : ℕ} (xs : Fin n → Ball) (e : ValueExpr n) : Decidable (e.Valid xs) := e.validDecidable xs

theorem logEndpoints_sound {lo hi : ℚ} {x : ℝ} (lc : LogBound lo) (hc : LogBound hi)
    (hl : 0 < lo) (hx : (lo:ℝ) ≤ x ∧ x ≤ hi) : (logEndpoints lc hc).Holds (Real.log x) := by
  have hlo : (0:ℝ) < lo := by exact_mod_cast hl
  have hx0 := hlo.trans_le hx.1
  have h1 := (ball_bounds lc.sound).1
  have h2 := (ball_bounds hc.sound).2
  have h3 := Real.log_le_log hlo hx.1
  have h4 := Real.log_le_log hx0 hx.2
  unfold logEndpoints sqrtBall Ball.Holds
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

theorem ValueExpr.sound {n : ℕ} {xs : Fin n → ℝ} {bs : Fin n → Ball}
    (h : ∀ i, (bs i).Holds (xs i)) (e : ValueExpr n) (hv : e.Valid bs) :
    (e.enclose bs).Holds (e.eval xs) := by
  induction e with
  | algebraic a => exact NumericExpr.sound h a hv
  | log a lo hi lc hc =>
    have ha := ball_bounds (NumericExpr.sound h a hv.1)
    have hl : (lo:ℝ) ≤ ((a.enclose bs).c:ℝ)-(a.enclose bs).r := by exact_mod_cast hv.2.2.1
    have hu : ((a.enclose bs).c:ℝ)+(a.enclose bs).r ≤ (hi:ℝ) := by exact_mod_cast hv.2.2.2
    exact logEndpoints_sound lc hc hv.2.1 ⟨hl.trans ha.1,ha.2.trans hu⟩
  | add a b ha hb => exact Ball.add_sound (ha hv.1) (hb hv.2)
  | neg a ha => exact Ball.neg_sound (ha hv)
  | mul a b ha hb => exact Ball.mul_sound (ha hv.1) (hb hv.2)
#print axioms ValueExpr.sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple

