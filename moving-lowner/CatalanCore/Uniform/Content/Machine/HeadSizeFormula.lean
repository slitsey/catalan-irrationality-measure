module

public import CatalanCore.Uniform.Content.Machine.HeadCompilePrimitives

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

namespace GExpr.HeadCompile.PieceBound

/-- The floor-free value syntax used only in the seam-count proof. -/
inductive BinOp where
  | add | min | max

noncomputable def BinOp.eval : BinOp → ℝ → ℝ → ℝ
  | .add, a, b => a+b
  | .min, a, b => Min.min a b
  | .max, a, b => Max.max a b

inductive Formula where
  | affine (a : Form)
  | scale (c : ℚ) (f : Formula)
  | binary (op : BinOp) (f g : Formula)

namespace Formula

def leaves : Formula → ℕ
  | .affine _ => 1
  | .scale _ f => leaves f
  | .binary _ f g => leaves f+leaves g

noncomputable def value : Formula → ℝ → ℝ
  | .affine a, x => formValue a x
  | .scale c f, x => (c : ℝ)*value f x
  | .binary op f g, x => op.eval (value f x) (value g x)

def NonzeroScales : Formula → Prop
  | .affine _ => True
  | .scale c f => c ≠ 0 ∧ NonzeroScales f
  | .binary _ f g => NonzeroScales f ∧ NonzeroScales g

def prune : Formula → Formula
  | .affine a => .affine a
  | .scale c f => if c=0 then .affine ⟨0,0⟩ else .scale c (prune f)
  | .binary op f g => .binary op (prune f) (prune g)

theorem leaves_pos (f : Formula) : 0 < f.leaves := by
  induction f with
  | affine a => simp [leaves]
  | scale c f ih => exact ih
  | binary op f g ihf ihg => simp only [leaves]; omega

theorem prune_leaves_le (f : Formula) : f.prune.leaves ≤ f.leaves := by
  induction f with
  | affine a => exact le_refl _
  | scale c f ih =>
    by_cases hc : c=0
    · simp only [prune,if_pos hc,leaves]
      exact Nat.succ_le_iff.mpr (leaves_pos f)
    · simpa only [prune,if_neg hc,leaves] using ih
  | binary op f g ihf ihg => exact Nat.add_le_add ihf ihg

theorem prune_nonzero (f : Formula) : f.prune.NonzeroScales := by
  induction f with
  | affine a => trivial
  | scale c f ih =>
    by_cases hc : c=0
    · simp only [prune,if_pos hc,NonzeroScales]
    · simpa only [prune,if_neg hc,NonzeroScales] using And.intro hc ih
  | binary op f g ihf ihg => exact ⟨ihf,ihg⟩

theorem prune_value (f : Formula) (x : ℝ) : f.prune.value x = f.value x := by
  induction f with
  | affine a => rfl
  | scale c f ih =>
    by_cases hc : c=0
    · subst c
      simp [prune,value,formValue]
    · simp only [prune,if_neg hc,value,ih]
  | binary op f g ihf ihg => simp only [prune,value,ihf,ihg]

theorem affine_of_one_leaf (f : Formula) (h : f.leaves=1) :
    ∃ a : Form, ∀ x : ℝ, f.value x = formValue a x := by
  induction f with
  | affine a => exact ⟨a,fun _ => rfl⟩
  | scale c f ih =>
    obtain ⟨a,ha⟩ := ih h
    exact ⟨scaleForm c a,fun x => by simp only [value,formValue_scale,ha]⟩
  | binary op f g ihf ihg =>
    have hf := leaves_pos f
    have hg := leaves_pos g
    simp only [leaves] at h
    omega

end Formula

/-- A syntactic context with exactly one distinguished subtree slot. -/
inductive Context where
  | hole
  | scale (c : ℚ) (k : Context)
  | left (op : BinOp) (k : Context) (g : Formula)
  | right (op : BinOp) (f : Formula) (k : Context)

namespace Context

def plug : Context → Formula → Formula
  | .hole, f => f
  | .scale c k, f => .scale c (plug k f)
  | .left op k g, f => .binary op (plug k f) g
  | .right op g k, f => .binary op g (plug k f)

def leaves : Context → ℕ
  | .hole => 0
  | .scale _ k => leaves k
  | .left _ k g => leaves k+g.leaves
  | .right _ f k => f.leaves+leaves k

def NonzeroScales : Context → Prop
  | .hole => True
  | .scale c k => c ≠ 0 ∧ NonzeroScales k
  | .left _ k g => NonzeroScales k ∧ g.NonzeroScales
  | .right _ f k => f.NonzeroScales ∧ NonzeroScales k

noncomputable def value (x : ℝ) : Context → ℝ → ℝ
  | .hole, y => y
  | .scale c k, y => (c : ℝ)*value x k y
  | .left op k g, y => op.eval (value x k y) (g.value x)
  | .right op f k, y => op.eval (f.value x) (value x k y)

theorem plug_leaves (k : Context) (f : Formula) : (k.plug f).leaves = k.leaves+f.leaves := by
  induction k <;> simp only [plug,leaves,Formula.leaves, *] <;> omega

theorem plug_value (k : Context) (f : Formula) (x : ℝ) :
    (k.plug f).value x = k.value x (f.value x) := by
  induction k <;> simp only [plug,value,Formula.value, *]

end Context

/-- Descend the heavier child until its leaf count lies between one and two thirds
of the original count. The result is an exact syntactic single-hole factorisation. -/
theorem find_balanced (f : Formula) (hf : f.NonzeroScales) (m : ℕ) (hm : 2 ≤ m)
    (hlo : m ≤ 3*f.leaves) (hhi : f.leaves ≤ m) :
    ∃ g : Formula, ∃ k : Context, f = k.plug g ∧ m ≤ 3*g.leaves ∧
      3*g.leaves ≤ 2*m ∧ g.NonzeroScales ∧ k.NonzeroScales := by
  induction f generalizing m with
  | affine a =>
    refine ⟨.affine a,.hole,rfl,hlo,?_,hf,trivial⟩
    simp only [Formula.leaves]
    omega
  | scale c f ih =>
    by_cases hs : 3*f.leaves ≤ 2*m
    · exact ⟨.scale c f,.hole,rfl,hlo,hs,hf,trivial⟩
    · obtain ⟨g,k,he,hgl,hgh,hg,hk⟩ := ih hf.2 m hm hlo hhi
      refine ⟨g,.scale c k,?_,hgl,hgh,hg,hf.1,hk⟩
      exact congrArg (Formula.scale c) he
  | binary op a b iha ihb =>
    have hpA := Formula.leaves_pos a
    have hpB := Formula.leaves_pos b
    simp only [Formula.leaves] at hlo hhi
    by_cases hs : 3*(a.leaves+b.leaves) ≤ 2*m
    · exact ⟨.binary op a b,.hole,rfl,hlo,hs,hf,trivial⟩
    · by_cases hab : b.leaves ≤ a.leaves
      · obtain ⟨g,k,he,hgl,hgh,hg,hk⟩ := iha hf.1 m hm (by omega) (by omega)
        refine ⟨g,.left op k b,?_,hgl,hgh,hg,hk,hf.2⟩
        exact congrArg (fun e => Formula.binary op e b) he
      · obtain ⟨g,k,he,hgl,hgh,hg,hk⟩ := ihb hf.2 m hm (by omega) (by omega)
        refine ⟨g,.right op a k,?_,hgl,hgh,hg,hf.1,hk⟩
        exact congrArg (Formula.binary op a) he

/-- The elementary sixth-power inequality used by the balanced context induction. -/
theorem balanced_sixth (u v : ℕ) (hu : u ≤ 2*v) (hv : v ≤ 2*u) :
    3*(u^6+3*v^6) ≤ (u+v)^6 := by
  let m := u+v
  have hu' : 3*u ≤ 2*m := by dsimp [m]; omega
  have hv' : 3*v ≤ 2*m := by dsimp [m]; omega
  have hu5 := Nat.pow_le_pow_left hu' 5
  have hv5 := Nat.pow_le_pow_left hv' 5
  have hu6 : 243*u^6 ≤ 32*u*m^5 := by
    convert Nat.mul_le_mul_left u hu5 using 1 <;> ring
  have hv6 : 243*v^6 ≤ 32*v*m^5 := by
    convert Nat.mul_le_mul_left v hv5 using 1 <;> ring
  have hlin : 3*(u+3*v) ≤ 7*m := by dsimp [m]; omega
  have hsum : 729*(u^6+3*v^6) ≤ 224*m^6 := by
    calc
      _ = 3*(243*u^6+3*(243*v^6)) := by ring
      _ ≤ 3*(32*u*m^5+3*(32*v*m^5)) :=
        Nat.mul_le_mul_left 3 (Nat.add_le_add hu6 (Nat.mul_le_mul_left 3 hv6))
      _ = (3*(u+3*v))*(32*m^5) := by ring
      _ ≤ (7*m)*(32*m^5) := Nat.mul_le_mul_right _ hlin
      _ = _ := by ring
  change 3*(u^6+3*v^6) ≤ m^6
  omega

noncomputable def optionalValue : Option Formula → ℝ → ℝ
  | none, _ => 0
  | some f, x => f.value x

def optionalLeaves : Option Formula → ℕ
  | none => 0
  | some f => f.leaves

def optionalNonzero : Option Formula → Prop
  | none => True
  | some f => f.NonzeroScales

def optionalAdd (b : Option Formula) (f : Formula) : Option Formula :=
  match b with | none => some f | some g => some (.binary .add g f)

def optionalScale (c : ℚ) (b : Option Formula) : Option Formula := b.map (.scale c)

theorem optionalAdd_leaves (b : Option Formula) (f : Formula) :
    optionalLeaves (optionalAdd b f) = optionalLeaves b+f.leaves := by
  cases b <;> simp [optionalLeaves,optionalAdd,Formula.leaves]

theorem optionalScale_leaves (c : ℚ) (b : Option Formula) :
    optionalLeaves (optionalScale c b) = optionalLeaves b := by
  cases b <;> rfl

theorem optionalAdd_value (b : Option Formula) (f : Formula) (x : ℝ) :
    optionalValue (optionalAdd b f) x = optionalValue b x+f.value x := by
  cases b <;> simp [optionalValue,optionalAdd,Formula.value,BinOp.eval]

theorem optionalScale_value (c : ℚ) (b : Option Formula) (x : ℝ) :
    optionalValue (optionalScale c b) x = (c : ℝ)*optionalValue b x := by
  cases b <;> simp [optionalValue,optionalScale,Formula.value]

/-- Infinite endpoints are represented by absent bounds, avoiding arithmetic at infinity. -/
inductive Bounds where
  | none
  | lower (l : Formula)
  | upper (u : Formula)
  | both (l u : Formula)

namespace Bounds

def leaves : Bounds → ℕ
  | .none => 0
  | .lower l => l.leaves
  | .upper u => u.leaves
  | .both l u => Max.max l.leaves u.leaves

def NonzeroScales : Bounds → Prop
  | .none => True
  | .lower l => l.NonzeroScales
  | .upper u => u.NonzeroScales
  | .both l u => l.NonzeroScales ∧ u.NonzeroScales

def Ordered (b : Bounds) (x : ℝ) : Prop :=
  match b with | .both l u => l.value x ≤ u.value x | _ => True

noncomputable def clip (x : ℝ) : Bounds → ℝ → ℝ
  | .none, z => z
  | .lower l, z => Max.max (l.value x) z
  | .upper u, z => Min.min (u.value x) z
  | .both l u, z => Max.max (l.value x) (Min.min (u.value x) z)

def addFormula : Bounds → Formula → Bounds
  | .none, _ => .none
  | .lower l, f => .lower (.binary .add l f)
  | .upper u, f => .upper (.binary .add u f)
  | .both l u, f => .both (.binary .add l f) (.binary .add u f)

def scaleBy (c : ℚ) (b : Bounds) : Bounds :=
  if 0 ≤ c then
    match b with
    | .none => .none
    | .lower l => .lower (.scale c l)
    | .upper u => .upper (.scale c u)
    | .both l u => .both (.scale c l) (.scale c u)
  else
    match b with
    | .none => .none
    | .lower l => .upper (.scale c l)
    | .upper u => .lower (.scale c u)
    | .both l u => .both (.scale c u) (.scale c l)

def minFormula : Bounds → Formula → Bounds
  | .none, f => .upper f
  | .lower l, f => .both (.binary .min l f) f
  | .upper u, f => .upper (.binary .min u f)
  | .both l u, f => .both (.binary .min l f) (.binary .min u f)

def maxFormula : Bounds → Formula → Bounds
  | .none, f => .lower f
  | .lower l, f => .lower (.binary .max l f)
  | .upper u, f => .both f (.binary .max u f)
  | .both l u, f => .both (.binary .max l f) (.binary .max u f)

theorem addFormula_leaves (b : Bounds) (f : Formula) :
    (b.addFormula f).leaves ≤ b.leaves+f.leaves := by
  cases b <;> simp only [addFormula,leaves,Formula.leaves] <;> omega

theorem scaleBy_leaves (c : ℚ) (b : Bounds) : (b.scaleBy c).leaves = b.leaves := by
  cases b <;> by_cases hc : 0 ≤ c <;> simp [scaleBy,hc,leaves,Formula.leaves,max_comm]

theorem minFormula_leaves (b : Bounds) (f : Formula) :
    (b.minFormula f).leaves ≤ b.leaves+f.leaves := by
  cases b <;> simp only [minFormula,leaves,Formula.leaves] <;> omega

theorem maxFormula_leaves (b : Bounds) (f : Formula) :
    (b.maxFormula f).leaves ≤ b.leaves+f.leaves := by
  cases b <;> simp only [maxFormula,leaves,Formula.leaves] <;> omega

theorem clip_addFormula (b : Bounds) (g : Formula) (x z : ℝ) :
    (b.addFormula g).clip x (z+g.value x) = b.clip x z+g.value x := by
  cases b <;> simp [addFormula,clip,Formula.value,BinOp.eval,max_add_add_right,min_add_add_right]

theorem clip_minFormula (b : Bounds) (g : Formula) (x z : ℝ) :
    (b.minFormula g).clip x z = Min.min (b.clip x z) (g.value x) := by
  cases b <;> simp [minFormula,clip,Formula.value,BinOp.eval,
    min_max_distrib_right,min_max_distrib_left,min_assoc,min_left_comm,min_comm]

theorem clip_maxFormula (b : Bounds) (g : Formula) (x z : ℝ) :
    (b.maxFormula g).clip x z = Max.max (b.clip x z) (g.value x) := by
  cases b <;> simp [maxFormula,clip,Formula.value,BinOp.eval,
    max_min_distrib_right,max_min_distrib_left,max_assoc,max_left_comm,max_comm]

theorem ordered_addFormula (b : Bounds) (g : Formula) (x : ℝ) (h : b.Ordered x) :
    (b.addFormula g).Ordered x := by
  cases b <;> simp_all [addFormula,Ordered,Formula.value,BinOp.eval]

theorem ordered_minFormula (b : Bounds) (g : Formula) (x : ℝ) (h : b.Ordered x) :
    (b.minFormula g).Ordered x := by
  cases b with
  | none => trivial
  | lower l => exact min_le_right _ _
  | upper u => trivial
  | both l u => exact min_le_min_right _ h

theorem ordered_maxFormula (b : Bounds) (g : Formula) (x : ℝ) (h : b.Ordered x) :
    (b.maxFormula g).Ordered x := by
  cases b with
  | none => trivial
  | lower l => trivial
  | upper u => exact le_max_right _ _
  | both l u => exact max_le_max_right _ h

theorem nonzero_addFormula (b : Bounds) (g : Formula)
    (hb : b.NonzeroScales) (hg : g.NonzeroScales) : (b.addFormula g).NonzeroScales := by
  cases b <;> simp_all [addFormula,NonzeroScales,Formula.NonzeroScales]

theorem nonzero_minFormula (b : Bounds) (g : Formula)
    (hb : b.NonzeroScales) (hg : g.NonzeroScales) : (b.minFormula g).NonzeroScales := by
  cases b <;> simp_all [minFormula,NonzeroScales,Formula.NonzeroScales]

theorem nonzero_maxFormula (b : Bounds) (g : Formula)
    (hb : b.NonzeroScales) (hg : g.NonzeroScales) : (b.maxFormula g).NonzeroScales := by
  cases b <;> simp_all [maxFormula,NonzeroScales,Formula.NonzeroScales]

theorem ordered_scaleBy (c : ℚ) (b : Bounds) (x : ℝ) (h : b.Ordered x) :
    (b.scaleBy c).Ordered x := by
  cases b with
  | none => by_cases hc : 0 ≤ c <;> simp [scaleBy,hc,Ordered]
  | lower l => by_cases hc : 0 ≤ c <;> simp [scaleBy,hc,Ordered]
  | upper u => by_cases hc : 0 ≤ c <;> simp [scaleBy,hc,Ordered]
  | both l u =>
    by_cases hc : 0 ≤ c
    · simpa only [scaleBy,if_pos hc,Ordered,Formula.value] using
        mul_le_mul_of_nonneg_left h (show 0 ≤ (c : ℝ) by exact_mod_cast hc)
    · have hn : (c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
      simpa only [scaleBy,if_neg hc,Ordered,Formula.value] using mul_le_mul_of_nonpos_left h hn

theorem nonzero_scaleBy (c : ℚ) (b : Bounds) (hc : c ≠ 0)
    (hb : b.NonzeroScales) : (b.scaleBy c).NonzeroScales := by
  unfold scaleBy
  split <;> cases b <;> simp_all [NonzeroScales,Formula.NonzeroScales]

theorem clip_scaleBy (c : ℚ) (b : Bounds) (x z : ℝ) (h : b.Ordered x) :
    (b.scaleBy c).clip x ((c : ℝ)*z) = (c : ℝ)*b.clip x z := by
  by_cases hc : 0 ≤ c
  · have hp : 0 ≤ (c : ℝ) := by exact_mod_cast hc
    cases b <;> simp [scaleBy,hc,clip,Formula.value,mul_max_of_nonneg,mul_min_of_nonneg,hp]
  · have hn : (c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
    have hm (a b : ℝ) : (c : ℝ)*Max.max a b = Min.min ((c : ℝ)*a) ((c : ℝ)*b) :=
      (antitone_mul_left hn).map_max
    have hi (a b : ℝ) : (c : ℝ)*Min.min a b = Max.max ((c : ℝ)*a) ((c : ℝ)*b) :=
      (antitone_mul_left hn).map_min
    cases b with
    | none => simp [scaleBy,hc,clip]
    | lower l =>
      simpa only [scaleBy,if_neg hc,clip,Formula.value] using (hm (a := l.value x) (b := z)).symm
    | upper u =>
      simpa only [scaleBy,if_neg hc,clip,Formula.value] using (hi (a := u.value x) (b := z)).symm
    | both l u =>
      simp only [scaleBy,if_neg hc,clip,Formula.value]
      rw [hm,hi,max_min_distrib_left,max_eq_right (mul_le_mul_of_nonpos_left h hn)]

end Bounds

structure NormalContext where
  slope : ℚ
  offset : Option Formula
  bounds : Bounds

def normalBinary (op : BinOp) (n : NormalContext) (g : Formula) : NormalContext :=
  match op with
  | .add => ⟨n.slope,optionalAdd n.offset g,n.bounds.addFormula g⟩
  | .min => ⟨n.slope,n.offset,n.bounds.minFormula g⟩
  | .max => ⟨n.slope,n.offset,n.bounds.maxFormula g⟩

def Context.normal : Context → NormalContext
  | .hole => ⟨1,none,.none⟩
  | .scale c k =>
      let n := k.normal
      ⟨c*n.slope,optionalScale c n.offset,n.bounds.scaleBy c⟩
  | .left op k g => normalBinary op k.normal g
  | .right op f k => normalBinary op k.normal f

theorem BinOp.eval_comm (op : BinOp) (a b : ℝ) : op.eval a b = op.eval b a := by
  cases op <;> simp [BinOp.eval,add_comm,min_comm,max_comm]

theorem normalBinary_leaves (op : BinOp) (n : NormalContext) (g : Formula) (m : ℕ)
    (ho : optionalLeaves n.offset ≤ m) (hb : n.bounds.leaves ≤ m) :
    optionalLeaves (normalBinary op n g).offset ≤ m+g.leaves ∧
      (normalBinary op n g).bounds.leaves ≤ m+g.leaves := by
  cases op with
  | add =>
    exact ⟨by simpa only [normalBinary,optionalAdd_leaves] using Nat.add_le_add_right ho g.leaves,
      (Bounds.addFormula_leaves n.bounds g).trans (Nat.add_le_add_right hb g.leaves)⟩
  | min =>
    exact ⟨ho.trans (Nat.le_add_right _ _),
      (Bounds.minFormula_leaves n.bounds g).trans (Nat.add_le_add_right hb g.leaves)⟩
  | max =>
    exact ⟨ho.trans (Nat.le_add_right _ _),
      (Bounds.maxFormula_leaves n.bounds g).trans (Nat.add_le_add_right hb g.leaves)⟩

theorem Context.normal_leaves (k : Context) :
    optionalLeaves k.normal.offset ≤ k.leaves ∧ k.normal.bounds.leaves ≤ k.leaves := by
  induction k with
  | hole => simp [normal,leaves,optionalLeaves,Bounds.leaves]
  | scale c k ih =>
    simpa only [normal,leaves,optionalScale_leaves,Bounds.scaleBy_leaves] using ih
  | left op k g ih => exact normalBinary_leaves op k.normal g k.leaves ih.1 ih.2
  | right op g k ih =>
    simpa only [normal,leaves,Nat.add_comm] using normalBinary_leaves op k.normal g k.leaves ih.1 ih.2

theorem normalBinary_ordered (op : BinOp) (n : NormalContext) (g : Formula) (x : ℝ)
    (h : n.bounds.Ordered x) : (normalBinary op n g).bounds.Ordered x := by
  cases op with
  | add => exact Bounds.ordered_addFormula n.bounds g x h
  | min => exact Bounds.ordered_minFormula n.bounds g x h
  | max => exact Bounds.ordered_maxFormula n.bounds g x h

theorem Context.normal_ordered (k : Context) (x : ℝ) : k.normal.bounds.Ordered x := by
  induction k with
  | hole => trivial
  | scale c k ih => exact Bounds.ordered_scaleBy c k.normal.bounds x ih
  | left op k g ih => exact normalBinary_ordered op k.normal g x ih
  | right op g k ih => exact normalBinary_ordered op k.normal g x ih

theorem normalBinary_value (op : BinOp) (n : NormalContext) (g : Formula) (x y : ℝ) :
    (normalBinary op n g).bounds.clip x
        (((normalBinary op n g).slope : ℝ)*y+optionalValue (normalBinary op n g).offset x) =
      op.eval (n.bounds.clip x ((n.slope : ℝ)*y+optionalValue n.offset x)) (g.value x) := by
  cases op with
  | add =>
    simp only [normalBinary,optionalAdd_value,BinOp.eval]
    rw [← add_assoc,Bounds.clip_addFormula]
  | min => exact Bounds.clip_minFormula n.bounds g x _
  | max => exact Bounds.clip_maxFormula n.bounds g x _

theorem Context.normal_value (k : Context) (x y : ℝ) :
    k.value x y = k.normal.bounds.clip x ((k.normal.slope : ℝ)*y+optionalValue k.normal.offset x) := by
  induction k with
  | hole => simp [value,normal,Bounds.clip,optionalValue]
  | scale c k ih =>
    simp only [value,normal,optionalScale_value,Rat.cast_mul]
    rw [mul_assoc,← mul_add,Bounds.clip_scaleBy c k.normal.bounds x _ (k.normal_ordered x),← ih]
  | left op k g ih =>
    rw [value,normal,normalBinary_value,← ih]
  | right op g k ih =>
    rw [value,normal,normalBinary_value,← ih,BinOp.eval_comm]

#print axioms Context.normal_value
#print axioms Context.normal_leaves
#print axioms find_balanced
#print axioms balanced_sixth
end GExpr.HeadCompile.PieceBound

end CatalanCore.Uniform.Content.Generic.UR
