module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Poles

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band Polynomial Complex
open CatalanCore.Uniform.Decay.CurveSign
namespace AlgebraicFamily
variable {n : ℕ} (f : AlgebraicFamily n)

def difference (a b : Scalar n) : Scalar n := .add a (.neg b)
 theorem difference_value (a b : Scalar n) (x : Fin n→ℝ) :
    (difference a b).eval x=a.eval x-b.eval x := by rfl

def factorGuards (q : Scalar n) : List (Guard n 0) :=
  [⟨q,.nonzero⟩,⟨difference q (.const 1),.nonzero⟩,
   ⟨difference q (.const f.endpoint),.nonzero⟩]++
  f.heads.map (fun h=>⟨difference q (.const h.1),.nonzero⟩)

 theorem factorGuards_sound (q : Scalar n) (x : Fin n→ℝ)
    (hs : ∀g∈f.factorGuards q,g.Holds x 0) :
    q.eval x≠0 ∧ q.eval x≠1 ∧ q.eval x≠(f.data x).e ∧
      ∀h∈(f.data x).heads,q.eval x≠h.1 := by
  have h0 : q.eval x≠0 := hs ⟨q,.nonzero⟩ (by simp [factorGuards])
  have h1 := hs ⟨difference q (.const 1),.nonzero⟩ (by simp [factorGuards])
  have he := hs ⟨difference q (.const f.endpoint),.nonzero⟩ (by simp [factorGuards])
  have h1' : q.eval x-(1 : ℝ)≠0 := by
    simpa [Guard.Holds,Relation.Holds,difference,Expr.value,Scalar.eval,sub_eq_add_neg] using h1
  have he' : q.eval x-(f.endpoint : ℝ)≠0 := he
  refine ⟨h0,sub_ne_zero.mp h1',sub_ne_zero.mp he',?_⟩
  intro h hh
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
  have hz := hs ⟨difference q (.const p.1),.nonzero⟩ (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have hz' : q.eval x-(p.1 : ℝ)≠0 := hz
  exact sub_ne_zero.mp hz'

def bandExpressions : List (Scalar n×Scalar n) :=
  (if f.coordinates.oldBand then [(f.coordinates.oldLeft,f.coordinates.oldRight)] else [])++
    (if f.coordinates.openedProbe then [(f.coordinates.probeLeft,f.coordinates.probeRight)] else [])

 theorem bandExpressions_value (x : Fin n→ℝ) :
    (f.bandExpressions.map (fun iv=>(iv.1.eval x,iv.2.eval x)))=f.coordinates.bands x := by
  cases hb : f.coordinates.oldBand <;> cases hp : f.coordinates.openedProbe <;>
    simp [bandExpressions,CoordinateLayout.bands,CoordinateLayout.old,CoordinateLayout.oldR,
      CoordinateLayout.probe,CoordinateLayout.probeR,hb,hp]

def hFactorGuard (iv : Scalar n×Scalar n) (r : Scalar n) : Guard n 0 :=
  ⟨.mul (difference r iv.1) (difference r iv.2),.positive⟩

def separationGuards : List (Guard n 0) :=
  f.coordinates.rootExpressions.flatMap f.factorGuards ++
    f.bandExpressions.flatMap (fun iv=>f.hRoots.map (hFactorGuard iv))

 theorem separationGuards_sound (x : Fin n→ℝ)
    (hs : ∀g∈f.separationGuards,g.Holds x 0) :
    (∀r∈(f.data x).roots,r≠0 ∧ r≠1 ∧ r≠(f.data x).e ∧ ∀h∈(f.data x).heads,r≠h.1) ∧
    (∀iv∈f.coordinates.bands x,∀r∈f.hRoots.map (fun a=>a.eval x),
      (r < iv.1 ∨ iv.2<r)) := by
  constructor
  · intro r hr
    change r∈f.coordinates.roots x at hr
    rw [←CoordinateLayout.rootExpressions_value] at hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact f.factorGuards_sound q x (fun g hg=>hs g
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,hq,hg⟩)))
  · intro iv hi r hr
    rw [←f.bandExpressions_value] at hi
    obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have hg := hs (hFactorGuard ab q) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨ab,hab,List.mem_map.mpr ⟨q,hq,rfl⟩⟩))
    have hp : 0<(q.eval x-ab.1.eval x)*(q.eval x-ab.2.eval x) := hg
    rcases mul_pos_iff.mp hp with hp | hp
    · exact Or.inr (by linarith [hp.2])
    · exact Or.inl (by linarith [hp.1])

 theorem H_checks_of_separation (x : Fin n→ℝ) (hc : f.coordinates.Facts x)
    (hs : ∀g∈f.separationGuards,g.Holds x 0) :
    (∀iv∈f.coordinates.bands x,∀r∈(f.data x).H.roots,r ≤ iv.1 ∨ iv.2≤r) ∧
    (∀iv∈f.coordinates.bands x,(f.data x).H.eval iv.1≠0 ∧ (f.data x).H.eval iv.2≠0) := by
  have hh := (f.separationGuards_sound x hs).2
  constructor
  · apply factored_H_outside (f.data x) (f.hRoots.map (fun a=>a.eval x)) rfl
    intro iv hi r hr
    rcases hh iv hi r hr with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  · intro iv hi
    have ho := CoordinateLayout.ordered f.coordinates hc iv hi
    constructor
    · apply factored_H_endpoint_nonzero (f.data x) (f.hRoots.map (fun a=>a.eval x)) rfl
      intro r hr he
      rcases hh iv hi r hr with h | h <;> linarith
    · apply factored_H_endpoint_nonzero (f.data x) (f.hRoots.map (fun a=>a.eval x)) rfl
      intro r hr he
      rcases hh iv hi r hr with h | h <;> linarith
end AlgebraicFamily
#print axioms AlgebraicFamily.factorGuards_sound
#print axioms AlgebraicFamily.separationGuards_sound
#print axioms AlgebraicFamily.H_checks_of_separation
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

