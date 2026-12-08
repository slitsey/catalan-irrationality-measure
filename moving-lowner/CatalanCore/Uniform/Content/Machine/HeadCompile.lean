module

public import CatalanCore.Uniform.Content.Machine.HeadCompilePartition
public import CatalanCore.Uniform.Content.BankShared.Check.StructuralSort

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile



/-- A nonparallel affine pair has one rational meeting point. Coincident affine
forms require no seam, since their values agree throughout the live range. -/
def crossing (a b : Form) : Option ℚ :=
  if a.v = b.v then none else some ((b.u-a.u)/(a.v-b.v))

theorem crossing_unique (a b : Form) (hv : a.v ≠ b.v) (x y : ℝ)
    (hx : (a.u : ℝ) + (a.v : ℝ)*x = (b.u : ℝ) + (b.v : ℝ)*x)
    (hy : (a.u : ℝ) + (a.v : ℝ)*y = (b.u : ℝ) + (b.v : ℝ)*y) : x = y := by
  have hvR : (a.v : ℝ) - (b.v : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hv)
  have hprod : ((a.v : ℝ)-(b.v : ℝ))*(x-y) = 0 := by nlinarith only [hx,hy]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hvR)

/-- The compiler invariant is local to a *pair of affine live pieces*. It does not
claim that two arbitrary syntax subexpressions cross only once between floor jumps. -/
theorem at_most_one_crossing (a b : Run Form) (hv : a.value.v ≠ b.value.v) :
    ∀ x y : ℝ,
      (a.value.u : ℝ)+(a.value.v : ℝ)*x = (b.value.u : ℝ)+(b.value.v : ℝ)*x →
      (a.value.u : ℝ)+(a.value.v : ℝ)*y = (b.value.u : ℝ)+(b.value.v : ℝ)*y → x=y :=
  fun x y hx hy => crossing_unique a.value b.value hv x y hx hy

open GuardedDensity

/-- A constant payload on an actual live interval. -/
def single {α : Type} (lo hi : ℚ) (v : α) : List (Run α) :=
  if lo < hi then [⟨lo,hi,v⟩] else []

/-- Reuse the generic exact guard clipper, rather than introducing a second
inequality solver. The zero payload is irrelevant; only its clipped support is used. -/
def clipped {α : Type} (lo hi : ℚ) (gs : List RootAtom) (v : α) : List (Run α) :=
  match (GuardedAffineTerm.mk gs ⟨0,0⟩).emit lo hi with
  | none => []
  | some t => [⟨t.lower,t.upper,v⟩]

def affineQ (a : Affine) (env : List ℤ) (x : ℚ) : ℚ :=
  a.intercept.eval env + a.slope.eval env *
    (match a.coord with | .physical => x | .reciprocal => x⁻¹)

/-- Only the monotone affine form's own endpoint floor range is enumerated.
A large constant intercept therefore does not enlarge this enumeration. -/
def floorRuns (env : List ℤ) (lo hi : ℚ) (a : Affine) : List (Run ℤ) :=
  let l : ℤ := ⌊affineQ a env lo⌋
  let r : ℤ := ⌊affineQ a env hi⌋
  let ks := GExpr.indices (Min.min l r) (Max.max l r)
  (ks.flatMap fun k => clipped lo hi
    [a.threshold env k false,negateAtom (a.threshold env (k+1) false)] k).mergeSort -- kernel-ok: plain reference; Kernel.floorRuns uses sufficient-length structural sort, proved equal.
      (fun a b => decide (a.lower ≤ b.lower))

def integerRuns (env : List ℤ) (lo hi : ℚ) : IExpr → List (Run ℤ)
  | .coefficient c => single lo hi (c.eval env)
  | .floor a => floorRuns env lo hi a
  | .add a b => Run.overlay (·+·) (integerRuns env lo hi a) (integerRuns env lo hi b)
  | .neg a => (integerRuns env lo hi a).map (Run.map (-·))
  | .mul a b => Run.overlay (·*·) (integerRuns env lo hi a) (integerRuns env lo hi b)
  | .mod a m => (integerRuns env lo hi a).map (Run.map (· % (m : ℤ)))

def atomRuns (lo hi : ℚ) (g : RootAtom) : List (Run Bool) :=
  (clipped lo hi [g] true ++ clipped lo hi [negateAtom g] false).mergeSort -- kernel-ok: plain reference; Kernel.atomRuns uses sufficient-length structural sort, proved equal.
    (fun a b => decide (a.lower ≤ b.lower))

def guardRuns (env : List ℤ) (lo hi : ℚ) : Guard → List (Run Bool)
  | .affine a strict => atomRuns lo hi (a.threshold env 0 strict)
  | .integer a b strict => Run.overlay
      (fun k j => if strict then decide (k<j) else decide (k≤j))
      (integerRuns env lo hi a) (integerRuns env lo hi b)
  | .and a b => Run.overlay (· && ·) (guardRuns env lo hi a) (guardRuns env lo hi b)
  | .or a b => Run.overlay (· || ·) (guardRuns env lo hi a) (guardRuns env lo hi b)
  | .not a => (guardRuns env lo hi a).map (Run.map (!·))

def formQ (f : Form) (x : ℚ) : ℚ := f.u+f.v*x

def pick (isMin : Bool) (a b : Form) (x : ℚ) : Form :=
  if (if isMin then formQ a x ≤ formQ b x else formQ b x ≤ formQ a x) then a else b

/-- Each overlapping affine pair is split at its one possible crossing.
The midpoint only selects which of the two known affine forms owns each side. -/
def extremumRun (isMin : Bool) (p : Run (Form × Form)) : List (Run Form) :=
  let a := p.value.1
  let b := p.value.2
  match crossing a b with
  | none => single p.lower p.upper (pick isMin a b ((p.lower+p.upper)/2))
  | some c =>
      if p.lower < c ∧ c < p.upper then
        [⟨p.lower,c,pick isMin a b ((p.lower+c)/2)⟩,
         ⟨c,p.upper,pick isMin a b ((c+p.upper)/2)⟩]
      else single p.lower p.upper (pick isMin a b ((p.lower+p.upper)/2))

def extrema (isMin : Bool) (as bs : List (Run Form)) : List (Run Form) :=
  (Run.overlay Prod.mk as bs).flatMap (extremumRun isMin)

/-- Syntax recursion only. Bound-index bodies are compiled on the actual live
ranges of their bounds; the merge never forms branch-list cross products. -/
def compileAt (env : List ℤ) (lo hi : ℚ) : GExpr → List (Run Form)
  | .affine a b _ => single lo hi ⟨a.eval env,b.eval env⟩
  | .integer a => (integerRuns env lo hi a).map (Run.map fun k : ℤ => ⟨(k : ℚ),0⟩)
  | .add a b => Run.overlay addForms (compileAt env lo hi a) (compileAt env lo hi b)
  | .scale c a => (compileAt env lo hi a).map (Run.map (scaleForm c))
  | .indexScale c a => (compileAt env lo hi a).map (Run.map (scaleForm (c.eval env)))
  | .choose g a b =>
      (guardRuns env lo hi g).flatMap fun p =>
        if p.value then compileAt env p.lower p.upper a else compileAt env p.lower p.upper b
  | .min a b => extrema true (compileAt env lo hi a) (compileAt env lo hi b)
  | .max a b => extrema false (compileAt env lo hi a) (compileAt env lo hi b)
  | .sum l h body =>
      (Run.overlay Prod.mk (integerRuns env lo hi l) (integerRuns env lo hi h)).flatMap fun p =>
        (GExpr.indices p.value.1 p.value.2).foldl
          (fun acc i => Run.overlay addForms acc (compileAt (i::env) p.lower p.upper body))
          (single p.lower p.upper ⟨0,0⟩)
  | .labels order body => order.foldl
      (fun acc i => Run.overlay addForms acc (compileAt (i::env) lo hi body))
      (single lo hi ⟨0,0⟩)
  | .residue a => (floorRuns env lo hi a.toAffine).map
      (Run.map fun k : ℤ => ⟨a.slope.eval env,a.intercept.eval env-(k : ℚ)⟩)

/-- Head compilation is used only on a positive reciprocal-safe window. -/
def runs (E : GExpr) (X U : ℚ) : List (Run Form) :=
  if 0 < U ∧ 1/U < X then compileAt [] (1/U) X E else []

def term (p : Run Form) : GuardedAffineTerm :=
  ⟨[⟨1,-p.lower,true⟩,⟨-1,p.upper,true⟩],p.value⟩

/-! The evaluator below is separate from the fuel-free mathematical compiler.
Its only fuel is the exact list length passed to the existing structural sort;
`sortFuel_eq_mergeSort` proves that quantity sufficient and that evaluation is exact. -/
namespace Kernel
open CatalanCore.Uniform.Content.BankShared.Check

def floorRuns (env : List ℤ) (lo hi : ℚ) (a : Affine) : List (Run ℤ) :=
  let l : ℤ := ⌊affineQ a env lo⌋
  let r : ℤ := ⌊affineQ a env hi⌋
  let ks := GExpr.indices (Min.min l r) (Max.max l r)
  let runs := ks.flatMap fun k => clipped lo hi
    [a.threshold env k false,negateAtom (a.threshold env (k+1) false)] k
  sortFuel (fun a b => decide (a.lower ≤ b.lower)) runs.length runs

theorem floorRuns_eq (env : List ℤ) (lo hi : ℚ) (a : Affine) :
    floorRuns env lo hi a = GExpr.HeadCompile.floorRuns env lo hi a := by
  unfold floorRuns GExpr.HeadCompile.floorRuns
  apply sortFuel_eq_mergeSort
  exact le_refl _

def integerRuns (env : List ℤ) (lo hi : ℚ) : IExpr → List (Run ℤ)
  | .coefficient c => single lo hi (c.eval env)
  | .floor a => floorRuns env lo hi a
  | .add a b => Run.overlay (·+·) (integerRuns env lo hi a) (integerRuns env lo hi b)
  | .neg a => (integerRuns env lo hi a).map (Run.map (-·))
  | .mul a b => Run.overlay (·*·) (integerRuns env lo hi a) (integerRuns env lo hi b)
  | .mod a m => (integerRuns env lo hi a).map (Run.map (· % (m : ℤ)))

theorem integerRuns_eq (env : List ℤ) (lo hi : ℚ) (a : IExpr) :
    integerRuns env lo hi a = GExpr.HeadCompile.integerRuns env lo hi a := by
  induction a <;> simp only [integerRuns,GExpr.HeadCompile.integerRuns,floorRuns_eq, *]

def atomRuns (lo hi : ℚ) (g : RootAtom) : List (Run Bool) :=
  let runs := clipped lo hi [g] true ++ clipped lo hi [negateAtom g] false
  sortFuel (fun a b => decide (a.lower ≤ b.lower)) runs.length runs

theorem atomRuns_eq (lo hi : ℚ) (g : RootAtom) : atomRuns lo hi g = GExpr.HeadCompile.atomRuns lo hi g := by
  unfold atomRuns GExpr.HeadCompile.atomRuns
  apply sortFuel_eq_mergeSort
  exact le_refl _

def guardRuns (env : List ℤ) (lo hi : ℚ) : Guard → List (Run Bool)
  | .affine a strict => atomRuns lo hi (a.threshold env 0 strict)
  | .integer a b strict => Run.overlay
      (fun k j => if strict then decide (k<j) else decide (k≤j))
      (integerRuns env lo hi a) (integerRuns env lo hi b)
  | .and a b => Run.overlay (· && ·) (guardRuns env lo hi a) (guardRuns env lo hi b)
  | .or a b => Run.overlay (· || ·) (guardRuns env lo hi a) (guardRuns env lo hi b)
  | .not a => (guardRuns env lo hi a).map (Run.map (!·))

theorem guardRuns_eq (env : List ℤ) (lo hi : ℚ) (g : Guard) :
    guardRuns env lo hi g = GExpr.HeadCompile.guardRuns env lo hi g := by
  induction g <;> simp only [guardRuns,GExpr.HeadCompile.guardRuns,atomRuns_eq,integerRuns_eq, *]

def compileAt (env : List ℤ) (lo hi : ℚ) : GExpr → List (Run Form)
  | .affine a b _ => single lo hi ⟨a.eval env,b.eval env⟩
  | .integer a => (integerRuns env lo hi a).map (Run.map fun k : ℤ => ⟨(k : ℚ),0⟩)
  | .add a b => Run.overlay addForms (compileAt env lo hi a) (compileAt env lo hi b)
  | .scale c a => (compileAt env lo hi a).map (Run.map (scaleForm c))
  | .indexScale c a => (compileAt env lo hi a).map (Run.map (scaleForm (c.eval env)))
  | .choose g a b =>
      (guardRuns env lo hi g).flatMap fun p =>
        if p.value then compileAt env p.lower p.upper a else compileAt env p.lower p.upper b
  | .min a b => extrema true (compileAt env lo hi a) (compileAt env lo hi b)
  | .max a b => extrema false (compileAt env lo hi a) (compileAt env lo hi b)
  | .sum l h body =>
      (Run.overlay Prod.mk (integerRuns env lo hi l) (integerRuns env lo hi h)).flatMap fun p =>
        (GExpr.indices p.value.1 p.value.2).foldl
          (fun acc i => Run.overlay addForms acc (compileAt (i::env) p.lower p.upper body))
          (single p.lower p.upper ⟨0,0⟩)
  | .labels order body => order.foldl
      (fun acc i => Run.overlay addForms acc (compileAt (i::env) lo hi body)) (single lo hi ⟨0,0⟩)
  | .residue a => (floorRuns env lo hi a.toAffine).map
      (Run.map fun k : ℤ => ⟨a.slope.eval env,a.intercept.eval env-(k : ℚ)⟩)

theorem compileAt_eq (E : GExpr) (env : List ℤ) (lo hi : ℚ) :
    compileAt env lo hi E = GExpr.HeadCompile.compileAt env lo hi E := by
  induction E generalizing env lo hi <;>
    simp only [compileAt,GExpr.HeadCompile.compileAt,integerRuns_eq,guardRuns_eq,floorRuns_eq, *]

def runs (E : GExpr) (X U : ℚ) : List (Run Form) :=
  if 0 < U ∧ 1/U < X then compileAt [] (1/U) X E else []

theorem runs_eq (E : GExpr) (X U : ℚ) : runs E X U = GExpr.HeadCompile.runs E X U := by
  simp only [runs,GExpr.HeadCompile.runs,compileAt_eq]

end Kernel

#print axioms Kernel.compileAt_eq
#print axioms Run.overlay_length
#print axioms at_most_one_crossing
end CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile

namespace CatalanCore.Uniform.Content.Generic.UR

def GExpr.headSeams (E : GExpr) (X U : ℚ) : List ℚ :=
  ((GExpr.HeadCompile.Kernel.runs E X U).drop 1).map (fun p => p.lower)

def GExpr.compileHead (E : GExpr) (X U : ℚ) : List GuardedAffineTerm :=
  (GExpr.HeadCompile.Kernel.runs E X U).map GExpr.HeadCompile.term

end CatalanCore.Uniform.Content.Generic.UR

namespace CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile.Kernel

def compileHead (E : GExpr) (X U : ℚ) : List GuardedAffineTerm := (runs E X U).map term

theorem compileHead_eq (E : GExpr) (X U : ℚ) : compileHead E X U = E.compileHead X U := by
  rfl

def headSeams (E : GExpr) (X U : ℚ) : List ℚ := ((runs E X U).drop 1).map (fun p => p.lower)

theorem headSeams_eq (E : GExpr) (X U : ℚ) : headSeams E X U = E.headSeams X U := by
  rfl

#print axioms compileHead_eq
#print axioms headSeams_eq
end CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile.Kernel
