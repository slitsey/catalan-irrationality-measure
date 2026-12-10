module
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedInv
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RankExpression
open CatalanCore.Uniform.Decay.Machine.Eval
deriving instance DecidableEq for FBall
inductive Expr (n : ℕ) where
  | var : Fin n → Expr n
  | rat : ℤ → ℕ → Expr n
  | add : Expr n → Expr n → Expr n
  | sub : Expr n → Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  | pow : Expr n → ℕ → Expr n
  | inv : Expr n → Expr n

noncomputable def eval {n : ℕ} (x : Fin n → ℂ) : Expr n → ℂ
  | .var i => x i
  | .rat a b => (a : ℂ)/(b : ℂ)
  | .add a b => eval x a+eval x b
  | .sub a b => eval x a-eval x b
  | .mul a b => eval x a*eval x b
  | .pow a k => eval x a^k
  | .inv a => (eval x a)⁻¹

noncomputable def realEval {n : ℕ} (x : Fin n → ℝ) : Expr n → ℝ
  | .var i => x i
  | .rat a b => (a : ℝ)/(b : ℝ)
  | .add a b => realEval x a+realEval x b
  | .sub a b => realEval x a-realEval x b
  | .mul a b => realEval x a*realEval x b
  | .pow a k => realEval x a^k
  | .inv a => (realEval x a)⁻¹

theorem eval_cast {n : ℕ} (x : Fin n → ℝ) (e : Expr n) :
    eval (fun i => (x i : ℂ)) e = (realEval x e : ℂ) := by
  induction e <;> simp_all [eval,realEval]

def ballEval {n : ℕ} (S : ℕ) (x : Fin n → FBall) : Expr n → Option FBall
  | .var i => some (x i)
  | .rat a b => if b=0 then none else some (FBall.ofFrac S a b)
  | .add a b => do return FBall.add (← ballEval S x a) (← ballEval S x b)
  | .sub a b => do return FBall.sub (← ballEval S x a) (← ballEval S x b)
  | .mul a b => do return FBall.mul S (← ballEval S x a) (← ballEval S x b)
  | .pow a k => do return FBall.pow S (← ballEval S x a) k
  | .inv a => do FBall.inv? S (← ballEval S x a)

theorem ballEval_sound {n S : ℕ} (hS : 0 < S) (x : Fin n → FBall)
    (z : Fin n → ℂ) (hx : ∀ i, (x i).Contains S (z i)) (e : Expr n)
    {b : FBall} (hb : ballEval S x e = some b) : b.Contains S (eval z e) := by
  induction e generalizing b with
  | var i =>
    simp only [ballEval,Option.some.injEq] at hb
    subst b
    exact hx i
  | rat a d =>
    by_cases hd : d=0
    · simp [ballEval,hd] at hb
    · have he : b = FBall.ofFrac S a d := by simpa [ballEval,hd] using hb.symm
      subst b
      exact FBall.ofFrac_sound hS a (Nat.pos_of_ne_zero hd)
  | add a c ha hc =>
    change (ballEval S x a).bind (fun u => (ballEval S x c).bind (fun v => some (FBall.add u v))) = some b at hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨u,hu,v,hv,rfl⟩ := hb
    exact FBall.add_sound (ha hu) (hc hv)
  | sub a c ha hc =>
    change (ballEval S x a).bind (fun u => (ballEval S x c).bind (fun v => some (FBall.sub u v))) = some b at hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨u,hu,v,hv,rfl⟩ := hb
    exact FBall.sub_sound (ha hu) (hc hv)
  | mul a c ha hc =>
    change (ballEval S x a).bind (fun u => (ballEval S x c).bind (fun v => some (FBall.mul S u v))) = some b at hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨u,hu,v,hv,rfl⟩ := hb
    exact FBall.mul_sound hS (ha hu) (hc hv)
  | pow a k ha =>
    change (ballEval S x a).bind (fun u => some (FBall.pow S u k)) = some b at hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨u,hu,rfl⟩ := hb
    exact FBall.pow_sound hS (ha hu) k
  | inv a ha =>
    change (ballEval S x a).bind (fun u => FBall.inv? S u) = some b at hb
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨u,hu,hb⟩ := hb
    exact (FBall.inv?_sound hS (ha hu) hb).2

theorem real_contains_iff {S : ℕ} (b : FBall) (x : ℝ) (him : b.im=0) :
    b.Contains S (x : ℂ) ↔ |x-(b.re : ℝ)/S| ≤ (b.rad : ℝ)/S := by
  have hc : b.cen S = (((b.re : ℝ)/S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [FBall.cen,him]
  simp only [FBall.Contains,hc,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem ballEval_real_sound {n S : ℕ} (hS : 0 < S) (x : Fin n → FBall)
    (z : Fin n → ℝ) (hx : ∀ i, (x i).Contains S (z i : ℂ)) (e : Expr n)
    {b : FBall} (hb : ballEval S x e = some b) : b.Contains S (realEval z e : ℂ) := by
  simpa only [eval_cast] using ballEval_sound hS x (fun i => (z i : ℂ)) hx e hb

theorem evalVector_sound {n m S : ℕ} (hS : 0 < S) (x : Fin n → FBall)
    (z : Fin n → ℝ) (hx : ∀ i, (x i).Contains S (z i : ℂ))
    (es : Fin m → Expr n) (out : Fin m → FBall) (values : Fin m → ℝ)
    (hmeaning : ∀ i, realEval z (es i) = values i)
    (hchecked : ∀ i, ballEval S x (es i) = some (out i)) :
    ∀ i, (out i).Contains S (values i : ℂ) := by
  intro i
  rw [← hmeaning i]
  exact ballEval_real_sound hS x z hx (es i) (hchecked i)

theorem real_pos_of_contains {S : ℕ} (hS : 0 < S) (b : FBall) (x : ℝ)
    (hx : b.Contains S (x : ℂ)) (hpos : 0 < b.re-(b.rad : ℤ)) : 0 < x := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hp : (b.rad : ℝ) < (b.re : ℝ) := by exact_mod_cast (sub_pos.mp hpos)
  have hr := (Complex.abs_re_le_norm ((x : ℂ)-b.cen S)).trans hx
  simp only [Complex.sub_re,Complex.ofReal_re,FBall.cen_re] at hr
  have hh := (abs_le.mp hr).1
  have ht : (b.rad : ℝ)/S < (b.re : ℝ)/S := div_lt_div_of_pos_right hp hs
  linarith

#print axioms ballEval_sound
end CatalanCore.Uniform.Root.G239.Curve.RankExpression
