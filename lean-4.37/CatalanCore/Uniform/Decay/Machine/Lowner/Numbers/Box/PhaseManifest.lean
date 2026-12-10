module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsManifest
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseOrder

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Complex Set Filter Topology Polynomial CoverAux Band SolveAux
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

structure Matches {v : ℕ} (f : AlgebraicFamily v) (n : NumbersAlgebra D) (x : Fin v→ℝ)
    extends Signs.Matches f n x : Prop where
  oldBand : n.oldBand=f.coordinates.oldBand
  openedProbe : n.openedProbe=f.coordinates.openedProbe
  J : n.J=f.coordinates.J x

def junctionExpression {v : ℕ} (f : AlgebraicFamily v) : Scalar v :=
  if f.coordinates.selectedRight then f.coordinates.oldR else f.coordinates.oldLeft

theorem junctionExpression_value {v : ℕ} (f : AlgebraicFamily v) (x : Fin v→ℝ) :
    (junctionExpression f).eval x=f.coordinates.J x := by
  cases hs : f.coordinates.selectedRight <;> simp [junctionExpression,CoordinateLayout.J,CoordinateLayout.old,hs]

def densityExpressions {v : ℕ} (f : AlgebraicFamily v) : List (Scalar v) :=
  [.const 0,.const 1,.const f.endpoint,junctionExpression f]++
    f.heads.map (fun h => .const h.1)++f.coordinates.rootExpressions

theorem P_root_iff (d : Data) (ha : d.Admissible) (hm : ∀ p∈d.heads,0<p.2) (x : ℝ) :
    x∈d.P.roots ↔ x=0 ∨ ∃ p∈d.heads,x=p.1 := by
  classical
  constructor
  · intro hr
    by_cases h0 : x=0
    · exact Or.inl h0
    · right
      by_contra hh
      have hp := poles_eval_nonzero d.heads h0 (by
        intro p hp hx
        exact hh ⟨p,hp,hx⟩)
      have hz := Polynomial.isRoot_of_mem_roots hr
      have hzero : CoverAux.eval d.P (x : ℂ)=0 := by
        rw [eval_real]
        exact_mod_cast hz
      exact hp hzero
  · intro hx
    apply (Polynomial.mem_roots (P_polynomial_ne_zero d ha)).mpr
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← eval_real]
    change CoverAux.eval (poles d.heads) (x : ℂ)=0
    rw [CoverAux.eval_poles]
    rcases hx with rfl | ⟨p,hp,rfl⟩
    · simp
    · apply mul_eq_zero.mpr
      right
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨p,hp,by simp [Nat.ne_of_gt (hm p hp)]⟩

set_option maxHeartbeats 800000 in
theorem densityExpressions_correct {v : ℕ} (f : AlgebraicFamily v) (n : NumbersAlgebra D)
    {x : Fin v→ℝ} (hm : Matches f n x) (hheads : ∀ p∈f.heads,0<p.2) :
    ((densityExpressions f).map (fun e => e.eval x)).toFinset=densityCuts n.data n.J := by
  classical
  have hpos : ∀ p∈n.data.heads,0<p.2 := by
    rw [hm.data]
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hheads q hq
  apply Finset.ext
  intro r
  have hp := P_root_iff n.data n.admissible hpos r
  have hhead : (∃ p∈n.data.heads,r=p.1) ↔ ∃ q∈f.heads,r=(q.1 : ℝ) := by
    rw [hm.data]
    constructor
    · rintro ⟨p,hp,hr⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ⟨q,hq,hr⟩
    · rintro ⟨q,hq,hr⟩
      exact ⟨((q.1 : ℝ),q.2),List.mem_map.mpr ⟨q,hq,rfl⟩,hr⟩
  have hroots : ((f.coordinates.rootExpressions.map (fun e => e.eval x)).toFinset : Finset ℝ)=n.data.roots.toFinset := by
    rw [f.coordinates.rootExpressions_value x,hm.data]
    rfl
  simp only [densityExpressions,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,
    Finset.mem_union,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    densityCuts,Finset.mem_insert,Finset.mem_singleton,Multiset.mem_toFinset]
  have hj : (junctionExpression f).eval x=n.J := (junctionExpression_value f x).trans hm.J.symm
  have he : (f.endpoint : ℝ)=n.data.e := by rw [hm.data]; rfl
  have hR : (∃ a∈f.coordinates.rootExpressions,a.eval x=r) ↔ r∈n.data.roots := by
    have hh := Finset.ext_iff.mp hroots r
    simpa only [List.mem_toFinset,List.mem_map] using hh
  simp only [Scalar.eval] at hR
  have hH : (∃ a, (∃ q∈f.heads,(Expr.const q.1 : Scalar v)=a) ∧ Expr.value a x 0=r) ↔
      ∃ q∈f.heads,r=(q.1 : ℝ) := by
    constructor
    · rintro ⟨a,⟨q,hq,rfl⟩,hr⟩
      exact ⟨q,hq,hr.symm⟩
    · rintro ⟨q,hq,hr⟩
      exact ⟨.const q.1,⟨q,hq,rfl⟩,hr.symm⟩
  simp only [Scalar.eval,Expr.value,Rat.cast_zero,Rat.cast_one] at hj ⊢
  rw [hj,he,hH,hR,hp,hhead]
  constructor
  · rintro (((h0 | h1 | he | hj) | hh) | hr)
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hj)))
    · exact Or.inl (Or.inl (Or.inr hh))
    · exact Or.inl (Or.inr hr)
  · rintro (((h0 | hh) | hr) | h0 | h1 | he | hj)
    · exact Or.inl (Or.inl (Or.inl h0))
    · exact Or.inl (Or.inr hh)
    · exact Or.inr hr
    · exact Or.inl (Or.inl (Or.inl h0))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl he))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hj))))

def manifestCheck {v : ℕ} (f : AlgebraicFamily v) (bs : List (Scalar v × Scalar v)) : Bool :=
  let es := bs.flatMap (fun iv => [iv.1,iv.2])
  Signs.expressionCoverCheck (densityExpressions f) es &&
    Signs.expressionCoverCheck es (densityExpressions f) && f.heads.all (fun p => decide (0<p.2))

theorem manifestCheck_sound {v : ℕ} (f : AlgebraicFamily v) (n : NumbersAlgebra D)
    (bs : List (Scalar v × Scalar v)) {x : Fin v→ℝ} (hm : Matches f n x)
    (hc : manifestCheck f bs=true) :
    endpoints (bs.map (fun iv => (iv.1.eval x,iv.2.eval x)))=densityCuts n.data n.J := by
  have hh : (Signs.expressionCoverCheck (densityExpressions f) (bs.flatMap (fun iv => [iv.1,iv.2]))=true ∧
      Signs.expressionCoverCheck (bs.flatMap (fun iv => [iv.1,iv.2])) (densityExpressions f)=true) ∧
      f.heads.all (fun p => decide (0<p.2))=true := by simpa only [manifestCheck,Bool.and_eq_true] using hc
  have hheads : ∀ p∈f.heads,0<p.2 := fun p hp => of_decide_eq_true (List.all_eq_true.mp hh.2 p hp)
  rw [← densityExpressions_correct f n hm hheads]
  apply Finset.ext
  intro r
  simp only [endpoints,List.flatMap_map,List.mem_toFinset,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨iv,hiv,hr⟩
    have he : ∃ e∈bs.flatMap (fun iv => [iv.1,iv.2]),e.eval x=r := by
      rcases List.mem_cons.mp hr with he | he
      · exact ⟨iv.1,List.mem_flatMap.mpr ⟨iv,hiv,by simp⟩,by simpa using he.symm⟩
      · have he' : iv.2.eval x=r := by simpa using (show r=iv.2.eval x by simpa using he).symm
        exact ⟨iv.2,List.mem_flatMap.mpr ⟨iv,hiv,by simp⟩,he'⟩
    obtain ⟨e,he,hr⟩ := he
    exact ⟨e,Signs.expressionCoverCheck_sound hh.1.2 e he,hr⟩
  · rintro ⟨e,he,hr⟩
    have hes := Signs.expressionCoverCheck_sound hh.1.1 e he
    obtain ⟨iv,hiv,hie⟩ := List.mem_flatMap.mp hes
    refine ⟨iv,hiv,?_⟩
    rcases List.mem_cons.mp hie with rfl | hie
    · simp [hr]
    · have heq : e=iv.2 := by simpa using hie
      simp [← heq,hr]

#print axioms manifestCheck_sound

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
