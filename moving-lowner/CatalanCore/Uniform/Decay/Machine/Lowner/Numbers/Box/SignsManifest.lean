module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsSamples
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Poles
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
open Set Filter Topology Complex Polynomial CoverAux Band SolveAux
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class

 def expressionEq {n m : ℕ} : Expr n m → Expr n m → Bool
  | .const a,.const b => decide (a=b)
  | .param a,.param b => decide (a=b)
  | .integral a,.integral b => decide (a=b)
  | .add a b,.add c d => expressionEq a c && expressionEq b d
  | .mul a b,.mul c d => expressionEq a c && expressionEq b d
  | .neg a,.neg b => expressionEq a b
  | _,_ => false
 theorem expressionEq_sound {n m : ℕ} {a b : Expr n m} (h : expressionEq a b=true) : a=b := by
  induction a generalizing b <;> cases b <;> simp_all [expressionEq,Bool.and_eq_true] <;> aesop
 def expressionCoverCheck {n : ℕ} (required actual : List (Scalar n)) : Bool :=
  required.all (fun a => actual.any (fun b => expressionEq a b))
 theorem expressionCoverCheck_sound {n : ℕ} {required actual : List (Scalar n)}
    (h : expressionCoverCheck required actual=true) : ∀ a∈required,a∈actual := by
  intro a ha
  obtain ⟨b,hb,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
  exact (expressionEq_sound he) ▸ hb

 def criticalExpressions {k : ℕ} (f : AlgebraicFamily k) : List (Scalar k) :=
  [.const 0,.const 1,.const f.endpoint,f.coordinates.oldLeft,f.coordinates.oldR,
    f.coordinates.probeLeft,f.coordinates.probeR] ++
    f.heads.map (fun h => .const h.1) ++ f.hRoots ++ f.coordinates.rootExpressions

structure Matches {D : ClassDRationalDesign} {k : ℕ} (f : AlgebraicFamily k)
    (N : NumbersAlgebra D) (x : Fin k→ℝ) : Prop where
  data : N.data=f.data x
  old : N.old=f.coordinates.old x
  probe : N.probe=f.coordinates.probe x
  bands : N.intervals=f.coordinates.bands x

private theorem P_root_expression {k : ℕ} (f : AlgebraicFamily k) (x : Fin k→ℝ)
    {r : ℝ} (hr : r∈(f.data x).P.roots) :
    ∃ e∈criticalExpressions f,e.eval x=r := by
  classical
  by_cases h0 : r=0
  · subst r
    exact ⟨.const 0,by simp [criticalExpressions],by simp [Scalar.eval,Expr.value]⟩
  by_cases hh : ∃ h∈f.heads,r=(h.1 : ℝ)
  · obtain ⟨h,hh,he⟩ := hh
    have hmem : (.const h.1 : Scalar k)∈f.heads.map (fun h => .const h.1) := List.mem_map.mpr ⟨h,hh,rfl⟩
    exact ⟨.const h.1,by simp only [criticalExpressions,List.mem_append]; tauto,he.symm⟩
  · have hp := poles_eval_nonzero (f.data x).heads h0 (by
      intro h hm he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      exact hh ⟨q,hq,he⟩)
    have he : (poles (f.data x).heads).eval r=0 := Polynomial.isRoot_of_mem_roots hr
    exact (hp (by rw [eval_real,he,ofReal_zero])).elim

 theorem cuts_covered {D : ClassDRationalDesign} {k : ℕ} (f : AlgebraicFamily k)
    (N : NumbersAlgebra D) {x : Fin k→ℝ} (hm : Matches f N x)
    (hN : N.data.N.roots.toFinset.filter (fun r => N.data.E.eval r<0)=∅) :
    ∀ r∈NumbersAlgebra.TraceSigns.cuts N,∃ e∈criticalExpressions f,e.eval x=r := by
  classical
  intro r hr
  have hn (v : ℝ) : v∈N.data.N.roots.toFinset.filter (fun r => N.data.E.eval r<0) ↔ False := by rw [hN]; simp
  simp only [NumbersAlgebra.TraceSigns.cuts,realTracePoints,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,hn,or_false,Multiset.mem_toFinset] at hr
  rcases hr with hcore|hold|hold|hprobe|hprobe
  · rcases hcore with hcore|hroot
    · rcases hcore with hcore|hH
      · rcases hcore with hP|h1|he
        · rw [hm.data] at hP
          exact P_root_expression f x hP
        · subst r
          exact ⟨.const 1,by simp [criticalExpressions],by simp [Scalar.eval,Expr.value]⟩
        · subst r
          refine ⟨.const f.endpoint,by simp [criticalExpressions],?_⟩
          rw [hm.data]; rfl
      · rw [hm.data] at hH
        have hroot : r∈f.hRoots.map (fun e => e.eval x) := factored_H_real_root hH
        obtain ⟨e,he,hev⟩ := List.mem_map.mp hroot
        exact ⟨e,by simp [criticalExpressions,he],hev⟩
    · rw [hm.data] at hroot
      have hroot' : r∈(f.data x).roots := List.mem_toFinset.mp hroot
      change r∈f.coordinates.roots x at hroot'
      rw [←f.coordinates.rootExpressions_value x] at hroot'
      obtain ⟨e,he,hev⟩ := List.mem_map.mp hroot'
      exact ⟨e,by simp [criticalExpressions,he],hev⟩
  · subst r
    exact ⟨f.coordinates.oldLeft,by simp [criticalExpressions],by rw [hm.old]; rfl⟩
  · subst r
    exact ⟨f.coordinates.oldR,by simp [criticalExpressions],by rw [hm.old]; rfl⟩
  · subst r
    exact ⟨f.coordinates.probeLeft,by simp [criticalExpressions],by rw [hm.probe]; rfl⟩
  · subst r
    exact ⟨f.coordinates.probeR,by simp [criticalExpressions],by rw [hm.probe]; rfl⟩

 theorem cutManifest_sound {D : ClassDRationalDesign} {k : ℕ} (f : AlgebraicFamily k)
    (N : NumbersAlgebra D) {x : Fin k→ℝ} (hm : Matches f N x)
    (hN : N.data.N.roots.toFinset.filter (fun r => N.data.E.eval r<0)=∅)
    (cs : List (Scalar k)) (hc : expressionCoverCheck (criticalExpressions f) cs=true) :
    ∀ r∈NumbersAlgebra.TraceSigns.cuts N,r∈cs.map (fun c => c.eval x) := by
  intro r hr
  obtain ⟨e,he,hev⟩ := cuts_covered f N hm hN r hr
  exact List.mem_map.mpr ⟨e,expressionCoverCheck_sound hc e he,hev⟩
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.cutManifest_sound
