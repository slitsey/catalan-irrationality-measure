module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.FactorChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.RealExpressions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.TipMark

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band Polynomial Complex
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.CurveSign

def commonCheck (D : ClassDRationalDesign) : Bool := decide (∀i : Fin D.blocks.common.n,
  (0 : ℚ)≤(D.blocks.common.block i).u ∧ (D.blocks.common.block i).v≤1)

namespace AlgebraicFamily
variable {n : ℕ} (f : AlgebraicFamily n)
def basicGuards : List (Guard n 0) :=
  [⟨f.eta,.positive⟩,⟨f.leading,.positive⟩,⟨f.tipMarkExpression,.positive⟩,
   ⟨f.poleAtExpression (.const 1),.nonzero⟩,⟨f.poleAtExpression (.const f.endpoint),.nonzero⟩,
   ⟨.add (.const f.endpoint) (.const (-1)),.positive⟩]++f.separationGuards++
  (if f.coordinates.oldBand then [] else
    [⟨f.energyAtExpression f.coordinates.oldLeft,.positive⟩,
     ⟨f.discriminantAtExpression f.coordinates.oldLeft,.positive⟩])

structure BasicFacts (x : Fin n→ℝ) : Prop where
  eta_pos : 0<(f.data x).η
  leading_pos : 0<(f.data x).A
  tip_orientation : 0<(CoverAux.eval (f.data x).N ((f.data x).z I)*
    star (CoverAux.eval (f.data x).P ((f.data x).z I))).im
  P_one : (f.data x).P.eval 1≠0
  P_e : (f.data x).P.eval (f.data x).e≠0
  e_one : (1 : ℝ)≠(f.data x).e
  point_regular : f.coordinates.oldBand=false →
    0<(f.data x).E.eval (f.coordinates.old x).1 ∧
      0<(f.data x).N.eval (f.coordinates.old x).1^2-(f.data x).E.eval (f.coordinates.old x).1
  separation : ∀g∈f.separationGuards,g.Holds x 0

 theorem basicGuards_sound (x : Fin n→ℝ) (hs : ∀g∈f.basicGuards,g.Holds x 0) : f.BasicFacts x := by
  have heta : 0<f.eta.eval x := hs ⟨f.eta,.positive⟩ (by simp [basicGuards])
  have hA : 0<f.leading.eval x := hs ⟨f.leading,.positive⟩ (by simp [basicGuards])
  have htip : 0<f.tipMarkExpression.eval x := hs ⟨f.tipMarkExpression,.positive⟩ (by simp [basicGuards])
  rw [f.tipMarkExpression_value] at htip
  have hP1 : (f.poleAtExpression (.const 1)).eval x≠0 := hs ⟨f.poleAtExpression (.const 1),.nonzero⟩ (by simp [basicGuards])
  have hPe : (f.poleAtExpression (.const f.endpoint)).eval x≠0 := hs ⟨f.poleAtExpression (.const f.endpoint),.nonzero⟩ (by simp [basicGuards])
  rw [f.poleAtExpression_value] at hP1 hPe
  norm_num only [Scalar.eval,Expr.value,Rat.cast_one] at hP1
  have he := hs ⟨.add (.const f.endpoint) (.const (-1)),.positive⟩ (by simp [basicGuards])
  have he' : 0<(f.endpoint : ℝ)-1 := by simpa [Guard.Holds,Relation.Holds,Expr.value,sub_eq_add_neg] using he
  refine ⟨heta,hA,htip,hP1,hPe,?_,?_,?_⟩
  · change (1 : ℝ)≠(f.endpoint : ℝ)
    linarith
  · intro hb
    have hE : 0<(f.energyAtExpression f.coordinates.oldLeft).eval x := hs ⟨f.energyAtExpression f.coordinates.oldLeft,.positive⟩ (by simp [basicGuards,hb])
    have hDelta : 0<(f.discriminantAtExpression f.coordinates.oldLeft).eval x := hs ⟨f.discriminantAtExpression f.coordinates.oldLeft,.positive⟩ (by simp [basicGuards,hb])
    rw [f.energyAtExpression_value] at hE
    rw [f.discriminantAtExpression_value] at hDelta
    exact ⟨hE,hDelta⟩
  · intro g hg
    exact hs g (List.mem_append_left _ (List.mem_append_right _ hg))

def algebraCheck (lo hi : Fin n→ℚ) : Bool :=
  f.coordinates.check lo hi && f.degreeCheck &&
    checkAll f.basicGuards lo hi (fun i=>Fin.elim0 i)

 theorem algebraCheck_sound (lo hi : Fin n→ℚ) {x : Fin n→ℝ} (hx : InBox lo hi x)
    (hc : f.algebraCheck lo hi=true) :
    f.coordinates.Facts x ∧ f.degreeCheck=true ∧ f.BasicFacts x := by
  have hh : (f.coordinates.check lo hi=true ∧ f.degreeCheck=true) ∧
      checkAll f.basicGuards lo hi (fun i=>Fin.elim0 i)=true := by
    simpa only [algebraCheck,Bool.and_eq_true] using hc
  have hs := checkAll_sound f.basicGuards lo hi (fun i=>Fin.elim0 i) hx
    (v := (0 : Fin 0→ℝ)) (fun i=>Fin.elim0 i) hh.2
  exact ⟨CoordinateLayout.check_sound f.coordinates lo hi hx hh.1.1,hh.1.2,f.basicGuards_sound x hs⟩

 theorem closed_probe_H (x : Fin n→ℝ)
    (hcontact : f.coordinates.openedProbe=false → f.coordinates.probeLeft∈f.hRoots)
    (hb : f.coordinates.openedProbe=false) : (f.data x).H.eval (f.coordinates.probe x).1=0 := by
  have hm : f.coordinates.probeLeft.eval x∈f.hRoots.map (fun a=>a.eval x) :=
    List.mem_map.mpr ⟨_,hcontact hb,rfl⟩
  have he : CoverAux.eval (f.data x).H (f.coordinates.probeLeft.eval x : ℂ)=0 := by
    change CoverAux.eval (branches (f.hRoots.map (fun a=>a.eval x))) _=0
    rw [eval_branches]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨_,hm,by simp⟩
  rw [Band.eval_real] at he
  exact_mod_cast he

/-- All finite algebraic fields, including the marked tip sheet, are derived
from one rational box check and the exact characteristic identity of the
solver. D's node layout and the closed-contact factor are fixed format data. -/
noncomputable def algebra_of_solution (D : ClassDRationalDesign) (lo hi : Fin n→ℚ)
    (x : Fin n→ℝ) (hx : InBox lo hi x)
    (hchar : (f.data x).N^2-(f.data x).E=C (f.data x).A*(f.data x).H^2*(f.data x).Q*branches (f.data x).roots)
    (hnodes : D.nodeMeasure=pieceMeasure [⟨1,0,1⟩,⟨1/2,1,(f.data x).e⟩])
    (hcontact : f.coordinates.openedProbe=false → f.coordinates.probeLeft∈f.hRoots)
    (hcommon : commonCheck D=true) (hcheck : f.algebraCheck lo hi=true) : NumbersAlgebra D := by
  obtain ⟨hc,hdeg,hb⟩ := f.algebraCheck_sound lo hi hx hcheck
  have ha : (f.data x).Admissible := ⟨hb.eta_pos,hb.leading_pos,hchar,f.H_tip x hb.eta_pos,
    tip_mark_of_polynomial_guard (f.data x) hb.eta_pos hchar hb.tip_orientation⟩
  have hH := f.H_checks_of_separation x hc hb.separation
  exact {
    common_bounds := of_decide_eq_true hcommon
    data := f.data x
    nodes := hnodes
    admissible := ha
    N_degree := f.N_degree x hdeg
    discriminant_degree := f.discriminant_degree x ha hdeg
    even_roots := CoordinateLayout.even_roots f.coordinates x
    simple_poles := allPoles_nodup_of_regular_nodes (f.data x) hb.P_one hb.P_e hb.e_one
    H_roots_real := f.H_real x
    oldBand := f.coordinates.oldBand
    openedProbe := f.coordinates.openedProbe
    old := f.coordinates.old x
    probe := f.coordinates.probe x
    J := f.coordinates.J x
    old_order := hc.old_order
    old_point := hc.old_point
    old_simple := hc.old_simple
    old_negative := hc.old_negative
    J_end := hc.J_end
    point_regular := fun hh=>by
      have h := hb.point_regular hh
      rw [(hc.old_point hh).1] at h
      exact h
    probe_order := hc.probe_order
    probe_open := hc.probe_open
    probe_closed := fun hh=>⟨hc.probe_closed hh,f.closed_probe_H x hcontact hh⟩
    intervals := f.coordinates.bands x
    interval_layout := rfl
    interval_order := CoordinateLayout.ordered f.coordinates hc
    interval_separation := CoordinateLayout.separated f.coordinates hc
    root_factor := CoordinateLayout.roots_factor f.coordinates x
    H_outside := hH.1
    endpoints_uncharged := endpoint_uncharged_of_factors (f.data x) (f.separationGuards_sound x hb.separation).1
    simple_endpoints := fun iv hi=>CoordinateLayout.endpoint_counts f.coordinates hc hi
    H_endpoints := hH.2 }
end AlgebraicFamily
#print axioms AlgebraicFamily.algebra_of_solution
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

