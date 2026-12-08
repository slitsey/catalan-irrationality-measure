module

public import CatalanCore.Uniform.Content.Machine.HeadCompileCorrectness

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity
namespace GExpr.SharedBounds

private def sameIndex : ICoeff → ICoeff → Bool
  | .constant a, .constant b => decide (a=b)
  | .index a, .index b => decide (a=b)
  | .add a b, .add c d | .mul a b, .mul c d => sameIndex a c && sameIndex b d
  | _,_ => false
termination_by structural a => a -- kernel-ok: structural comparison of input coefficient syntax

private theorem sameIndex_sound (left right : ICoeff) (h : sameIndex left right=true) : left=right := by
  induction left generalizing right with
  | constant z => cases right <;> simp_all [sameIndex]
  | index i => cases right <;> simp_all [sameIndex]
  | add a b ia ib =>
    cases right with
    | add c d =>
      have hh : sameIndex a c=true ∧ sameIndex b d=true := by simpa [sameIndex] using h
      exact congrArg₂ ICoeff.add (ia c hh.1) (ib d hh.2)
    | _ => simp [sameIndex] at h
  | mul a b ia ib =>
    cases right with
    | mul c d =>
      have hh : sameIndex a c=true ∧ sameIndex b d=true := by simpa [sameIndex] using h
      exact congrArg₂ ICoeff.mul (ia c hh.1) (ib d hh.2)
    | _ => simp [sameIndex] at h

private theorem sameIndex_self (a : ICoeff) : sameIndex a a=true := by
  induction a <;> simp [sameIndex, *]

private def sameCoeff (a b : Coeff) : Bool :=
  decide (a.factor=b.factor) && sameIndex a.index b.index

private theorem sameCoeff_sound (a b : Coeff) (h : sameCoeff a b=true) : a=b := by
  have hh : a.factor=b.factor ∧ sameIndex a.index b.index=true := by
    simpa only [sameCoeff,Bool.and_eq_true,decide_eq_true_eq] using h
  have hi := sameIndex_sound a.index b.index hh.2
  cases a; cases b
  simp_all

private theorem sameCoeff_self (a : Coeff) : sameCoeff a a=true := by
  simp [sameCoeff,sameIndex_self]

private def sameAffine (a b : Affine) : Bool :=
  decide (a.coord=b.coord) && (sameCoeff a.intercept b.intercept &&
    (sameCoeff a.slope b.slope && sameCoeff a.offset b.offset))

private theorem sameAffine_sound (a b : Affine) (h : sameAffine a b=true) : a=b := by
  have hh : a.coord=b.coord ∧ sameCoeff a.intercept b.intercept=true ∧
      sameCoeff a.slope b.slope=true ∧ sameCoeff a.offset b.offset=true := by
    simpa only [sameAffine,Bool.and_eq_true,decide_eq_true_eq] using h
  have hi := sameCoeff_sound a.intercept b.intercept hh.2.1
  have hs := sameCoeff_sound a.slope b.slope hh.2.2.1
  have ho := sameCoeff_sound a.offset b.offset hh.2.2.2
  cases a; cases b
  simp_all

private theorem sameAffine_self (a : Affine) : sameAffine a a=true := by
  simp [sameAffine,sameCoeff_self]

private def sameInteger : IExpr → IExpr → Bool
  | .coefficient a, .coefficient b => sameIndex a b
  | .floor a, .floor b => sameAffine a b
  | .add a b, .add c d | .mul a b, .mul c d => sameInteger a c && sameInteger b d
  | .neg a, .neg b => sameInteger a b
  | .mod a m, .mod b n => decide (m=n) && sameInteger a b
  | _,_ => false
termination_by structural a => a -- kernel-ok: structural comparison of input integer syntax

private theorem sameInteger_sound (left right : IExpr) (h : sameInteger left right=true) : left=right := by
  induction left generalizing right with
  | coefficient c =>
    cases right with
    | coefficient d => exact congrArg IExpr.coefficient (sameIndex_sound c d h)
    | _ => simp [sameInteger] at h
  | floor c =>
    cases right with
    | floor d => exact congrArg IExpr.floor (sameAffine_sound c d h)
    | _ => simp [sameInteger] at h
  | add a b ia ib =>
    cases right with
    | add c d =>
      have hh : sameInteger a c=true ∧ sameInteger b d=true := by simpa [sameInteger] using h
      exact congrArg₂ IExpr.add (ia c hh.1) (ib d hh.2)
    | _ => simp [sameInteger] at h
  | neg a ia =>
    cases right with
    | neg b => exact congrArg IExpr.neg (ia b h)
    | _ => simp [sameInteger] at h
  | mul a b ia ib =>
    cases right with
    | mul c d =>
      have hh : sameInteger a c=true ∧ sameInteger b d=true := by simpa [sameInteger] using h
      exact congrArg₂ IExpr.mul (ia c hh.1) (ib d hh.2)
    | _ => simp [sameInteger] at h
  | mod a m ia =>
    cases right with
    | mod b n =>
      have hh : m=n ∧ sameInteger a b=true := by simpa [sameInteger] using h
      obtain ⟨hm,hab⟩ := hh
      subst n
      exact congrArg (fun x => IExpr.mod x m) (ia b hab)
    | _ => simp [sameInteger] at h

private theorem sameInteger_self (a : IExpr) : sameInteger a a=true := by
  induction a <;> simp [sameInteger,sameIndex_self,sameAffine_self, *]

private def diagonal {α : Type} (r : HeadCompile.Run α) : HeadCompile.Run (α × α) :=
  ⟨r.lower,r.upper,(r.value,r.value)⟩

private theorem overlay_self {α : Type} (rs : List (HeadCompile.Run α))
    (h : ∀ r ∈ rs, r.lower<r.upper) :
    HeadCompile.Run.overlay Prod.mk rs rs=rs.map diagonal := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht : ∀ r ∈ as, r.lower<r.upper := fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp [HeadCompile.Run.overlay,HeadCompile.Run.sweepOne,HeadCompile.Run.overlap,
      diagonal,ha,ih ht]

private def bounds (env : List ℤ) (lo hi : ℚ) (a b : IExpr) :
    List (HeadCompile.Run (ℤ × ℤ)) :=
  if 0<lo then
    if sameInteger a b then (HeadCompile.Kernel.integerRuns env lo hi a).map diagonal
    else HeadCompile.Run.overlay Prod.mk (HeadCompile.Kernel.integerRuns env lo hi a)
      (HeadCompile.Kernel.integerRuns env lo hi b)
  else HeadCompile.Run.overlay Prod.mk (HeadCompile.Kernel.integerRuns env lo hi a)
    (HeadCompile.Kernel.integerRuns env lo hi b)

private theorem bounds_eq (env : List ℤ) (lo hi : ℚ) (a b : IExpr) :
    bounds env lo hi a b=HeadCompile.Run.overlay Prod.mk
      (HeadCompile.Kernel.integerRuns env lo hi a) (HeadCompile.Kernel.integerRuns env lo hi b) := by
  by_cases hlo : 0<lo
  · by_cases hab : sameInteger a b=true
    · have he := sameInteger_sound a b hab
      subst b
      have hp : HeadCompile.Run.Partition lo hi (HeadCompile.Kernel.integerRuns env lo hi a) := by
        rw [HeadCompile.Kernel.integerRuns_eq]
        exact HeadCompile.integerRuns_partition env lo hi a hlo
      simp only [bounds,if_pos hlo,hab,ite_true]
      exact (overlay_self _ (fun r hr => (hp.bounds r hr).2.1)).symm
    · simp [bounds,hlo,hab]
  · simp [bounds,hlo]

private def compileAt (env : List ℤ) (lo hi : ℚ) : GExpr → List (HeadCompile.Run Form)
  | .affine a b _ => HeadCompile.single lo hi ⟨a.eval env,b.eval env⟩
  | .integer a => (HeadCompile.Kernel.integerRuns env lo hi a).map
      (HeadCompile.Run.map fun k : ℤ => ⟨(k:ℚ),0⟩)
  | .add a b => HeadCompile.Run.overlay GuardedDensity.addForms (compileAt env lo hi a) (compileAt env lo hi b)
  | .scale c a => (compileAt env lo hi a).map (HeadCompile.Run.map (GuardedDensity.scaleForm c))
  | .indexScale c a => (compileAt env lo hi a).map (HeadCompile.Run.map (GuardedDensity.scaleForm (c.eval env)))
  | .choose g a b =>
      (HeadCompile.Kernel.guardRuns env lo hi g).flatMap fun p =>
        if p.value then compileAt env p.lower p.upper a else compileAt env p.lower p.upper b
  | .min a b => HeadCompile.extrema true (compileAt env lo hi a) (compileAt env lo hi b)
  | .max a b => HeadCompile.extrema false (compileAt env lo hi a) (compileAt env lo hi b)
  | .sum l h body => (bounds env lo hi l h).flatMap fun p =>
      (GExpr.indices p.value.1 p.value.2).foldl
        (fun acc i => HeadCompile.Run.overlay GuardedDensity.addForms acc
          (compileAt (i::env) p.lower p.upper body)) (HeadCompile.single p.lower p.upper ⟨0,0⟩)
  | .labels order body => order.foldl
      (fun acc i => HeadCompile.Run.overlay GuardedDensity.addForms acc (compileAt (i::env) lo hi body))
      (HeadCompile.single lo hi ⟨0,0⟩)
  | .residue a => (HeadCompile.Kernel.floorRuns env lo hi a.toAffine).map
      (HeadCompile.Run.map fun k : ℤ => ⟨a.slope.eval env,a.intercept.eval env-(k:ℚ)⟩)
termination_by structural E => E -- kernel-ok: structural recursion on the input score syntax

private theorem compileAt_eq (E : GExpr) (env : List ℤ) (lo hi : ℚ) :
    compileAt env lo hi E=HeadCompile.Kernel.compileAt env lo hi E := by
  induction E generalizing env lo hi <;>
    simp only [compileAt,HeadCompile.Kernel.compileAt,bounds_eq, *]

end GExpr.SharedBounds

/-- Shared singleton-bound evaluation, with exact reference output. -/
def GExpr.compileHeadBoundShared (E : GExpr) (X U : ℚ) : List GuardedAffineTerm :=
  if 0<U ∧ 1/U<X then
    (GExpr.SharedBounds.compileAt [] (1/U) X E).map GExpr.HeadCompile.term
  else []

theorem GExpr.compileHeadBoundShared_eq (E : GExpr) (X U : ℚ) :
    E.compileHeadBoundShared X U=E.compileHead X U := by
  by_cases hw : 0<U ∧ 1/U<X
  · simp only [GExpr.compileHeadBoundShared,GExpr.compileHead,HeadCompile.Kernel.runs,
      GExpr.SharedBounds.compileAt_eq,if_pos hw]
  · simp only [GExpr.compileHeadBoundShared,GExpr.compileHead,HeadCompile.Kernel.runs,
      GExpr.SharedBounds.compileAt_eq,if_neg hw,List.map_nil]

#print axioms GExpr.compileHeadBoundShared_eq
end CatalanCore.Uniform.Content.Generic.UR
