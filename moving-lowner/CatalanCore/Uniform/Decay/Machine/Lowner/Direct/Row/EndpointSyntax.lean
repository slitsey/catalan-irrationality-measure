module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.EndpointCode
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseManifest
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class
open Set
namespace EndpointSyntax

def headsCheck {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (c : EndpointCode D leaves J) : Bool :=
  (List.finRange c.headCount).all (fun i => Signs.expressionEq
    (c.points (c.heads i)).q (.const (-(D.pole (c.helperIndex.symm i).1).headRate)))

theorem heads_sound {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (c : EndpointCode D leaves J) (hc : headsCheck c=true) (x : Fin n → ℝ) :
    ∀ h : Helper D,(c.points (c.heads (c.helperIndex h))).q.eval x = -((D.pole h.1).headRate : ℝ) := by
  intro h
  have he := Signs.expressionEq_sound
    (List.all_eq_true.mp hc (c.helperIndex h) (List.mem_finRange _))
  rw [he,c.helperIndex.symm_apply_apply]
  simp only [Scalar.eval,Expr.value,Rat.cast_neg]

def oldEndpoint {n : ℕ} (f : AlgebraicFamily n) (q : Scalar n) : Bool :=
  Signs.expressionEq q f.coordinates.oldLeft || Signs.expressionEq q f.coordinates.oldR

theorem oldEndpoint_mem {n : ℕ} {D : ClassDRationalDesign} (f : AlgebraicFamily n)
    (a : NumbersAlgebra D) (x : Fin n → ℝ) (hm : Phase.Matches f a x)
    (q : Scalar n) (hc : oldEndpoint f q=true) : q.eval x ∈ Icc a.old.1 a.old.2 := by
  have he : Signs.expressionEq q f.coordinates.oldLeft=true ∨ Signs.expressionEq q f.coordinates.oldR=true := by
    simpa only [oldEndpoint,Bool.or_eq_true] using hc
  rcases he with he|he
  · have hq := Signs.expressionEq_sound he
    rw [hq]
    have hleft : f.coordinates.oldLeft.eval x=a.old.1 := congrArg Prod.fst hm.old.symm
    rw [hleft]
    exact ⟨le_rfl,a.old_order⟩
  · have hq := Signs.expressionEq_sound he
    rw [hq]
    have hright : f.coordinates.oldR.eval x=a.old.2 := congrArg Prod.snd hm.old.symm
    rw [hright]
    exact ⟨a.old_order,le_rfl⟩

def pointCheck {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (f : AlgebraicFamily n) (c : EndpointCode D leaves J) (i : Fin c.pointCount) : Bool :=
  Signs.expressionEq (c.points i).Vsite (c.points i).q ||
    (oldEndpoint f (c.points i).Vsite && oldEndpoint f (c.points i).q)

def pointsCheck {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (f : AlgebraicFamily n) (c : EndpointCode D leaves J) : Bool :=
  (List.finRange c.pointCount).all (pointCheck f c)

theorem points_sound {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (f : AlgebraicFamily n) (c : EndpointCode D leaves J) (N : Numbers D) (x : Fin n → ℝ)
    (hm : Phase.Matches f N.toNumbersAlgebra x) (hc : pointsCheck f c=true) :
    ∀ i,(c.points i).Vsite.eval x=(c.points i).q.eval x ∨
      ((c.points i).Vsite.eval x ∈ Icc N.old.1 N.old.2 ∧ (c.points i).q.eval x ∈ Icc N.old.1 N.old.2) := by
  intro i
  have hs := List.all_eq_true.mp hc i (List.mem_finRange _)
  have he : Signs.expressionEq (c.points i).Vsite (c.points i).q=true ∨
      (oldEndpoint f (c.points i).Vsite=true ∧ oldEndpoint f (c.points i).q=true) := by
    simpa only [pointCheck,Bool.or_eq_true,Bool.and_eq_true] using hs
  rcases he with he|he
  · exact Or.inl (congrArg (fun q : Scalar n => q.eval x) (Signs.expressionEq_sound he))
  · exact Or.inr ⟨oldEndpoint_mem f N.toNumbersAlgebra x hm _ he.1,
      oldEndpoint_mem f N.toNumbersAlgebra x hm _ he.2⟩

#print axioms heads_sound
#print axioms points_sound
end EndpointSyntax
end CatalanCore.Uniform.Decay.Machine.Direct
