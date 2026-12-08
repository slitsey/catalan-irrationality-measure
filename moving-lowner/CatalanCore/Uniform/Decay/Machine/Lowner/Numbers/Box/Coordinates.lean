module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Checks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Defs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.CurveSign

/-- The same coordinate layout for an old band or point, and an open or closed
probe. Collapsed right endpoints are definitionally the left coordinates. -/
structure CoordinateLayout (n : ℕ) where
  oldBand : Bool
  openedProbe : Bool
  selectedRight : Bool
  oldLeft : Scalar n
  oldRight : Scalar n
  probeLeft : Scalar n
  probeRight : Scalar n

namespace CoordinateLayout
variable {n : ℕ} (c : CoordinateLayout n)
def oldR : Scalar n := if c.oldBand then c.oldRight else c.oldLeft
def probeR : Scalar n := if c.openedProbe then c.probeRight else c.probeLeft
noncomputable def old (x : Fin n→ℝ) : ℝ×ℝ := (c.oldLeft.eval x,c.oldR.eval x)
noncomputable def probe (x : Fin n→ℝ) : ℝ×ℝ := (c.probeLeft.eval x,c.probeR.eval x)
noncomputable def J (x : Fin n→ℝ) : ℝ := if c.selectedRight then (c.old x).2 else (c.old x).1
noncomputable def bands (x : Fin n→ℝ) : List (ℝ×ℝ) :=
  (if c.oldBand then [c.old x] else [])++(if c.openedProbe then [c.probe x] else [])
noncomputable def roots (x : Fin n→ℝ) : List ℝ :=
  (c.bands x).flatMap (fun iv=>[iv.1,iv.2])

def guards : List (Guard n 0) :=
  [⟨.neg c.oldR,.positive⟩,⟨c.probeLeft,.positive⟩,
   ⟨.add (.const 1) (.neg c.probeR),.positive⟩]++
  (if c.oldBand then [⟨.add c.oldRight (.neg c.oldLeft),.positive⟩] else [])++
  (if c.openedProbe then [⟨.add c.probeRight (.neg c.probeLeft),.positive⟩] else [])

def check (lo hi : Fin n→ℚ) : Bool := checkAll c.guards lo hi (fun i=>Fin.elim0 i)

structure Facts (x : Fin n→ℝ) : Prop where
  old_order : (c.old x).1≤(c.old x).2
  old_negative : (c.old x).2<0
  old_point : c.oldBand=false → (c.old x).1=c.J x ∧ (c.old x).2=c.J x
  old_simple : c.oldBand=true → (c.old x).1<(c.old x).2
  J_end : (c.J x-(c.old x).1)*(c.J x-(c.old x).2)=0
  probe_order : 0<(c.probe x).1 ∧ (c.probe x).1≤(c.probe x).2 ∧ (c.probe x).2<1
  probe_open : c.openedProbe=true → (c.probe x).1<(c.probe x).2
  probe_closed : c.openedProbe=false → (c.probe x).1=(c.probe x).2

 theorem check_sound (lo hi : Fin n→ℚ) {x : Fin n→ℝ} (hx : InBox lo hi x)
    (hc : c.check lo hi=true) : c.Facts x := by
  have hs := checkAll_sound c.guards lo hi (fun i=>Fin.elim0 i) hx
    (v := fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) hc
  have hz : (fun i : Fin 0=>Fin.elim0 i)=(0 : Fin 0→ℝ) := by funext i; exact Fin.elim0 i
  rw [hz] at hs
  have hneg : c.oldR.eval x<0 := by
    have h := hs ⟨.neg c.oldR,.positive⟩ (by simp [guards])
    change 0< -c.oldR.eval x at h
    linarith
  have hp : 0<c.probeLeft.eval x := hs ⟨c.probeLeft,.positive⟩ (by simp [guards])
  have hp1 : c.probeR.eval x<1 := by
    have h := hs ⟨.add (.const 1) (.neg c.probeR),.positive⟩ (by simp [guards])
    have hh : 0<1+ -c.probeR.eval x := by simpa [Guard.Holds,Relation.Holds,Expr.value,Scalar.eval] using h
    linarith
  have hold : c.oldBand=true → c.oldLeft.eval x<c.oldR.eval x := by
    intro hb
    have h := hs ⟨.add c.oldRight (.neg c.oldLeft),.positive⟩ (by simp [guards,hb])
    change 0<c.oldRight.eval x+ -c.oldLeft.eval x at h
    simpa only [oldR,hb,ite_true] using (show c.oldLeft.eval x<c.oldRight.eval x by linarith)
  have hprobe : c.openedProbe=true → c.probeLeft.eval x<c.probeR.eval x := by
    intro hb
    have h := hs ⟨.add c.probeRight (.neg c.probeLeft),.positive⟩ (by simp [guards,hb])
    change 0<c.probeRight.eval x+ -c.probeLeft.eval x at h
    simpa only [probeR,hb,ite_true] using (show c.probeLeft.eval x<c.probeRight.eval x by linarith)
  refine ⟨?_,hneg,?_,hold,?_,⟨hp,?_,hp1⟩,hprobe,?_⟩
  · cases hb : c.oldBand
    · simp [old,oldR,hb]
    · exact (hold hb).le
  · intro hb
    simp [old,oldR,J,hb]
  · unfold J
    split <;> simp
  · cases hb : c.openedProbe
    · simp [probe,probeR,hb]
    · exact (hprobe hb).le
  · intro hb
    simp [probe,probeR,hb]

 theorem roots_factor (x : Fin n→ℝ) : branches (c.roots x)=bandPolynomial (c.bands x) := by
  unfold roots
  induction c.bands x with
  | nil => simp [branches,bandPolynomial]
  | cons iv bs ih =>
    simpa only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,branches,bandPolynomial] using congrArg (fun p : Polynomial ℝ=>(Polynomial.X-Polynomial.C iv.1)*(Polynomial.X-Polynomial.C iv.2)*p) ih

 theorem even_roots (x : Fin n→ℝ) : Even (c.roots x).length := by
  cases hb : c.oldBand <;> cases hp : c.openedProbe <;>
    simp [roots,bands,hb,hp] <;> decide

 theorem ordered {x : Fin n→ℝ} (h : c.Facts x) : ∀ iv∈c.bands x,iv.1 ≤ iv.2 := by
  intro iv hi
  simp only [bands,List.mem_append] at hi
  rcases hi with hi | hi
  · split_ifs at hi <;> simp_all only [List.mem_singleton,List.not_mem_nil]
    subst iv
    exact h.old_order
  · split_ifs at hi <;> simp_all only [List.mem_singleton,List.not_mem_nil]
    subst iv
    exact h.probe_order.2.1

 theorem separated {x : Fin n→ℝ} (h : c.Facts x) : (c.bands x).Pairwise Separated := by
  have hh : Separated (c.old x) (c.probe x) := Or.inl (by linarith [h.old_negative,h.probe_order.1])
  cases hb : c.oldBand <;> cases hp : c.openedProbe <;> simp [bands,hb,hp,hh]

def rootExpressions : List (Scalar n) :=
  (if c.oldBand then [c.oldLeft,c.oldRight] else [])++
    (if c.openedProbe then [c.probeLeft,c.probeRight] else [])

 theorem rootExpressions_value (x : Fin n→ℝ) :
    (c.rootExpressions.map (fun p=>p.eval x))=c.roots x := by
  cases hb : c.oldBand <;> cases hp : c.openedProbe <;>
    simp [rootExpressions,roots,bands,old,oldR,probe,probeR,hb,hp]

 theorem roots_nodup {x : Fin n→ℝ} (h : c.Facts x) : (c.roots x).Nodup := by
  have hll : (c.old x).1<(c.probe x).1 :=
    h.old_order.trans_lt (h.old_negative.trans h.probe_order.1)
  have hrl : (c.old x).2<(c.probe x).1 := h.old_negative.trans h.probe_order.1
  have hlr : (c.old x).1<(c.probe x).2 := hll.trans_le h.probe_order.2.1
  have hrr : (c.old x).2<(c.probe x).2 := hrl.trans_le h.probe_order.2.1
  cases hb : c.oldBand with
  | false =>
    cases hp : c.openedProbe with
    | false => simp [roots,bands,hb,hp]
    | true =>
      have ht := h.probe_open hp
      simp [roots,bands,hb,hp,ne_of_lt ht]
  | true =>
    have hs := h.old_simple hb
    cases hp : c.openedProbe with
    | false => simp [roots,bands,hb,hp,ne_of_lt hs]
    | true =>
      have ht := h.probe_open hp
      simp [roots,bands,hb,hp,ne_of_lt hs,ne_of_lt ht,
        ne_of_lt hll,ne_of_lt hrl,ne_of_lt hlr,ne_of_lt hrr]
 theorem endpoint_counts {x : Fin n→ℝ} (h : c.Facts x) {iv : ℝ×ℝ} (hi : iv∈c.bands x) :
    (c.roots x).count iv.1=1 ∧ (c.roots x).count iv.2=1 := by
  classical
  have hm : iv.1∈c.roots x ∧ iv.2∈c.roots x := by
    constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨iv,hi,by simp⟩
  exact ⟨List.count_eq_one_of_mem (roots_nodup c h) hm.1,
    List.count_eq_one_of_mem (roots_nodup c h) hm.2⟩
end CoordinateLayout
#print axioms CoordinateLayout.check_sound
#print axioms CoordinateLayout.roots_factor
#print axioms CoordinateLayout.even_roots
#print axioms CoordinateLayout.separated
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box




