module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Data
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal
open SolveAux

theorem coefficientAdd_eval {n : ℕ} (a b : Scalar n) (x : Fin n→ℝ) :
    (coefficientAdd a b).eval x=a.eval x+b.eval x := by
  cases a <;> cases b <;> simp [coefficientAdd,Scalar.eval,Expr.value]
  all_goals exact Fin.elim0 (by assumption)

theorem coefficientMul_eval {n : ℕ} (a b : Scalar n) (x : Fin n→ℝ) :
    (coefficientMul a b).eval x=a.eval x*b.eval x := by
  cases a <;> cases b <;> simp [coefficientMul,Scalar.eval,Expr.value]
  all_goals exact Fin.elim0 (by assumption)

theorem coefficientNeg_eval {n : ℕ} (a : Scalar n) (x : Fin n→ℝ) :
    (coefficientNeg a).eval x= -a.eval x := by
  cases a <;> simp [coefficientNeg,Scalar.eval,Expr.value]
  all_goals exact Fin.elim0 (by assumption)

theorem monomialInsert_value {m : ℕ} (i : Fin m) (is : List (Fin m)) (v : Fin m→ℝ) :
    ((monomialInsert i is).map v).prod=v i*(is.map v).prod := by
  induction is with
  | nil => simp [monomialInsert]
  | cons j js ih =>
    by_cases h : i.val≤j.val
    · simp [monomialInsert,h]
    · simp [monomialInsert,h,ih]
      ring

theorem monomialSort_value {m : ℕ} (is : List (Fin m)) (v : Fin m→ℝ) :
    ((monomialSort is).map v).prod=(is.map v).prod := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [monomialSort,monomialInsert_value,ih,List.map_cons,List.prod_cons]

theorem monomialMul_value {m : ℕ} (a b : List (Fin m)) (v : Fin m→ℝ) :
    ((monomialMul a b).map v).prod=(a.map v).prod*(b.map v).prod := by
  simp only [monomialMul,monomialSort_value,List.map_append,List.prod_append]

theorem value_nil {n m : ℕ} (x : Fin n→ℝ) (v : Fin m→ℝ) : value ([]:Form n m) x v=0 := rfl

theorem value_cons {n m : ℕ} (t : Term n m) (ts : Form n m) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (t::ts) x v=t.1.eval x*(t.2.map v).prod+value ts x v := rfl

theorem insert_value {n m : ℕ} (t : Term n m) (p : Form n m) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (insert t p) x v=t.1.eval x*(t.2.map v).prod+value p x v := by
  induction p with
  | nil => simp [insert,value]
  | cons u us ih =>
    by_cases he : t.2=u.2
    · rw [insert,if_pos he,value_cons,value_cons,coefficientAdd_eval,he]
      ring
    · rw [insert,if_neg he,value_cons,ih,value_cons]
      ring

theorem add_value {n m : ℕ} (a b : Form n m) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (add a b) x v=value a x v+value b x v := by
  induction a with
  | nil => simp [add,value]
  | cons t ts ih =>
    change value (insert t (add ts b)) x v=value (t::ts) x v+value b x v
    rw [insert_value,ih,value_cons]
    ring

theorem neg_value {n m : ℕ} (a : Form n m) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (neg a) x v= -value a x v := by
  induction a with
  | nil => simp [neg,value]
  | cons t ts ih =>
    change value ((coefficientNeg t.1,t.2)::neg ts) x v= -value (t::ts) x v
    rw [value_cons,ih,value_cons,coefficientNeg_eval]
    ring

theorem termMul_value {n m : ℕ} (t : Term n m) (p : Form n m) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (termMul t p) x v=t.1.eval x*(t.2.map v).prod*value p x v := by
  induction p with
  | nil => simp [termMul,value]
  | cons u us ih =>
    change value (insert (coefficientMul t.1 u.1,monomialMul t.2 u.2) (termMul t us)) x v=
      t.1.eval x*(t.2.map v).prod*value (u::us) x v
    rw [insert_value,ih,value_cons]
    simp only [Prod.fst,Prod.snd,coefficientMul_eval,monomialMul_value]
    ring

theorem mul_value {n m : ℕ} (a b : Form n m) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (mul a b) x v=value a x v*value b x v := by
  induction a with
  | nil => simp [mul,value]
  | cons t ts ih =>
    change value (add (termMul t b) (mul ts b)) x v=value (t::ts) x v*value b x v
    rw [add_value,termMul_value,ih,value_cons]
    ring

theorem normalize_value {n m : ℕ} (e : Expr n m) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (normalize e) x v=e.value x v := by
  induction e with
  | const q => simp [normalize,value,Scalar.eval,Expr.value]
  | param i => simp [normalize,value,Scalar.eval,Expr.value]
  | integral i => simp [normalize,value,Scalar.eval,Expr.value]
  | add a b ha hb => simpa only [normalize,add_value,Expr.value,ha,hb]
  | mul a b ha hb => simpa only [normalize,mul_value,Expr.value,ha,hb]
  | neg a ha => simpa only [normalize,neg_value,Expr.value,ha]

#print axioms normalize_value
end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal
