module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Algebra
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner
open SolveAux
open CatalanCore.Uniform.Decay.CurveSign

inductive Tree (n m : ℕ) where
  | zero : Tree n m
  | coefficient : Scalar n → Tree n m
  | node : Fin m → Tree n m → Tree n m → Tree n m

def term {n m : ℕ} (c : Scalar n) : List (Fin m) → Tree n m
  | [] => .coefficient c
  | i::is => .node i (term c is) .zero

def insert {n m : ℕ} (c : Scalar n) (is : List (Fin m)) : Tree n m → Tree n m
  | .zero => term c is
  | .coefficient d => match is with
    | [] => .coefficient (coefficientAdd c d)
    | i::js => .node i (term c js) (.coefficient d)
  | .node j a b => match is with
    | [] => .node j a (insert c [] b)
    | i::js => if i=j then .node j (insert c js a) b else .node j a (insert c (i::js) b)

def ofForm {n m : ℕ} (p : Form n m) : Tree n m := p.foldr (fun t acc=>insert t.1 t.2 acc) .zero

noncomputable def value {n m : ℕ} : Tree n m → (Fin n→ℝ) → (Fin m→ℝ) → ℝ
  | .zero,_,_ => 0
  | .coefficient c,x,_ => c.eval x
  | .node i a b,x,v => v i*value a x v+value b x v

def interval {n m : ℕ} : Tree n m → (Fin n→ℚ) → (Fin n→ℚ) → (Fin m→RatInterval) → RatInterval
  | .zero,_,_,_ => RatInterval.point 0
  | .coefficient c,lo,hi,_ => (c.enclosure lo hi).value
  | .node i a b,lo,hi,v => ((v i).mul (interval a lo hi v)).add (interval b lo hi v)

def enclosure {n m : ℕ} (p : Form n m) (lo hi : Fin n→ℚ) (v : Fin m→RatInterval) : RatInterval :=
  interval (ofForm p) lo hi v

theorem term_value {n m : ℕ} (c : Scalar n) (is : List (Fin m)) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (term c is) x v=c.eval x*(is.map v).prod := by
  induction is with
  | nil => simp [term,value]
  | cons i is ih =>
    change v i*value (term c is) x v+0=c.eval x*(v i*(is.map v).prod)
    rw [ih]
    ring

theorem insert_value {n m : ℕ} (c : Scalar n) (is : List (Fin m)) (t : Tree n m)
    (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (insert c is t) x v=c.eval x*(is.map v).prod+value t x v := by
  induction t generalizing c is with
  | zero => simp only [insert,term_value,value,add_zero]
  | coefficient d =>
    cases is with
    | nil => simpa only [insert,value,List.map_nil,List.prod_nil,mul_one] using coefficientAdd_eval c d x
    | cons i is =>
      change v i*value (term c is) x v+d.eval x=c.eval x*(v i*(is.map v).prod)+d.eval x
      rw [term_value]
      ring
  | node j a b iha ihb =>
    cases is with
    | nil =>
      change v j*value a x v+value (insert c [] b) x v=c.eval x*1+(v j*value a x v+value b x v)
      rw [ihb]
      simp only [List.map_nil,List.prod_nil]
      ring
    | cons i is =>
      by_cases he : i=j
      · subst i
        simp only [insert,if_pos rfl]
        change v j*value (insert c is a) x v+value b x v=c.eval x*(v j*(is.map v).prod)+(v j*value a x v+value b x v)
        rw [iha]
        ring
      · simp only [insert,if_neg he]
        change v j*value a x v+value (insert c (i::is) b) x v=c.eval x*(v i*(is.map v).prod)+(v j*value a x v+value b x v)
        rw [ihb]
        simp only [List.map_cons,List.prod_cons]
        ring

theorem ofForm_value {n m : ℕ} (p : Form n m) (x : Fin n→ℝ) (v : Fin m→ℝ) :
    value (ofForm p) x v=RateNormal.value p x v := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change value (insert t.1 t.2 (ofForm ts)) x v=RateNormal.value (t::ts) x v
    rw [insert_value,ih,RateNormal.value_cons]

theorem interval_contains {n m : ℕ} (t : Tree n m) (lo hi : Fin n→ℚ) (V : Fin m→RatInterval)
    (x : Fin n→ℝ) (v : Fin m→ℝ) (hx : InBox lo hi x) (hv : ∀i,(V i).Contains (v i)) :
    (interval t lo hi V).Contains (value t x v) := by
  induction t with
  | zero => simpa only [interval,value,Rat.cast_zero] using RatInterval.contains_point 0
  | coefficient c => exact (Scalar.enclosure_contains c lo hi hx).1
  | node i a b iha ihb => exact RatInterval.contains_add (RatInterval.contains_mul (hv i) iha) ihb

theorem enclosure_contains {n m : ℕ} (p : Form n m) (lo hi : Fin n→ℚ) (V : Fin m→RatInterval)
    (x : Fin n→ℝ) (v : Fin m→ℝ) (hx : InBox lo hi x) (hv : ∀i,(V i).Contains (v i)) :
    (enclosure p lo hi V).Contains (RateNormal.value p x v) := by
  rw [←ofForm_value]
  exact interval_contains (ofForm p) lo hi V x v hx hv

def guardCheck {n m : ℕ} (e : Expr n m) (relation : Lowner.Numbers.Box.Relation) (lo hi : Fin n→ℚ)
    (V : Fin m→RatInterval) : Bool := relation.check (enclosure (normalize e) lo hi V)

theorem guardCheck_sound {n m : ℕ} (e : Expr n m) (relation : Lowner.Numbers.Box.Relation) (lo hi : Fin n→ℚ)
    (V : Fin m→RatInterval) (x : Fin n→ℝ) (v : Fin m→ℝ)
    (hx : InBox lo hi x) (hv : ∀i,(V i).Contains (v i))
    (hc : guardCheck e relation lo hi V=true) : relation.Holds (e.value x v) := by
  apply Lowner.Numbers.Box.Relation.check_sound relation _ _ hc
  rw [←normalize_value e x v]
  exact enclosure_contains (normalize e) lo hi V x v hx hv

#print axioms guardCheck_sound
#print axioms ofForm_value
#print axioms enclosure_contains
end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner
