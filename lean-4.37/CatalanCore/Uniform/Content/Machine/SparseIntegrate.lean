module

public import CatalanCore.Uniform.Content.Machine.SparseCompileCorrectness
public import CatalanCore.Uniform.Content.Machine.TailCorrect
public import CatalanCore.Uniform.Content.Machine.Assembly
import all CatalanCore.Uniform.Content.Machine.TailCorrect
import all CatalanCore.Uniform.Content.Machine.SparseCompile
import all CatalanCore.Uniform.Content.Machine.SparseCompileCorrectness
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCoreCorrectness
import all CatalanCore.Uniform.Content.Machine.SparseChartCorrectness

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity
namespace GExpr.SparseCompile
open TailCompiler

-- Proof algebra adapted from TranslatedTemplateWF:284-301 and1283-1288.
-- Import only the surviving shared compiler, not that archived-dependent module.
private theorem indexPoly_nil (c : ICoeff) :
    indexPoly [] c=some (Poly.const ((c.eval [] : ℤ):ℚ)) := by
  induction c with
  | constant z => rfl
  | index i => simp [indexPoly,ICoeff.eval,Poly.zero,Poly.const]
  | add a b ia ib => simp [indexPoly,ia,ib,Poly.add,Poly.const,ICoeff.eval]
  | mul a b ia ib => simp [indexPoly,ia,ib,Poly.mul,Poly.const,ICoeff.eval]

private theorem coeffPoly_nil (c : Coeff) :
    coeffPoly [] c=some (Poly.const (c.eval [])) := by
  simp [coeffPoly,indexPoly_nil,Poly.scale,Poly.const,Coeff.eval]

private theorem overlay_one {α β : Type} (s : Span) (hs : s.lower<s.upper)
    (a : α) (b : β) : overlay (onePiece s a) (onePiece s b)=onePiece s (a,b) := by
  cases s with
  | mk l r => simp [onePiece,overlay,overlayRow,not_le_of_gt hs]

private theorem refine_one {α β : Type} (s : Span) (a : α) (b : β)
    (f : Span → α → Option (Series β)) (hf : f s a=some (onePiece s b)) :
    refinePieces f (onePiece s a)=some (onePiece s b) := by
  simp [refinePieces,onePiece,TailCompiler.traverse,hf,Span.contains]

private theorem mod_const (m : ℕ) (z : ℤ) :
    modPoly m (Poly.const (z:ℚ))=some (Poly.const ((z%(m:ℤ):ℤ):ℚ)) := by
  by_cases hm : m=0
  · simp [modPoly,hm]
  · simp [modPoly,hm,Poly.readShift,readInt,Poly.const]

private theorem closedInteger_series (a : IExpr) (P : ℚ) (s : Span)
    (hs : s.lower<s.upper) {z : ℤ} (h : closedInteger? a=some z) :
    integerSeries P [] s a=some (onePiece s (Poly.const (z:ℚ))) := by
  induction a generalizing z with
  | coefficient c =>
    have hz : c.eval []=z := closedIndex_eq c [] h
    simp [integerSeries,indexPoly_nil,hz]
  | floor a => simp [closedInteger?] at h
  | add a b ia ib =>
    cases ha : closedInteger? a with
    | none => simp [closedInteger?,ha] at h
    | some u =>
      cases hb : closedInteger? b with
      | none => simp [closedInteger?,ha,hb] at h
      | some v =>
        have hz : u+v=z := by simpa [closedInteger?,ha,hb] using h
        subst z
        simp only [integerSeries,ia ha,ib hb,Option.bind_eq_bind,Option.bind_some]
        rw [overlay_one s hs]
        simp [mapPieces,onePiece,Poly.add,Poly.const]
  | neg a ia =>
    cases ha : closedInteger? a with
    | none => simp [closedInteger?,ha] at h
    | some u =>
      have hz : -u=z := by simpa [closedInteger?,ha] using h
      subst z
      simp [integerSeries,ia ha,mapPieces,onePiece,Poly.scale,Poly.const]
  | mul a b ia ib =>
    cases ha : closedInteger? a with
    | none => simp [closedInteger?,ha] at h
    | some u =>
      cases hb : closedInteger? b with
      | none => simp [closedInteger?,ha,hb] at h
      | some v =>
        have hz : u*v=z := by simpa [closedInteger?,ha,hb] using h
        subst z
        simp only [integerSeries,ia ha,ib hb,Option.bind_eq_bind,Option.bind_some]
        rw [overlay_one s hs]
        apply refine_one
        simp [Poly.mul,Poly.const]
  | mod a m ia =>
    cases ha : closedInteger? a with
    | none => simp [closedInteger?,ha] at h
    | some u =>
      have hz : u%(m:ℤ)=z := by simpa [closedInteger?,ha] using h
      subst z
      simp only [integerSeries,ia ha,Option.bind_eq_bind,Option.bind_some]
      apply refine_one
      simp [mod_const]

private theorem const_decisions (z : ℚ) (s : Span) (strict : Bool) :
    (polySigns (Poly.const z)).decisions s strict=
      some (onePiece s (if strict then decide (0<z) else decide (0≤z))) := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hn : ¬0≤z := not_le.mpr hz
    have hp : ¬0<z := not_lt.mpr hz.le
    cases strict <;>
      simp [polySigns,Poly.const,PhaseSigns.decisions,PhaseSigns.rows,PhaseAffine.seam,
        PhaseSigns.decision,PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
        PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,
        betweenSeams,TailCompiler.traverse,onePiece,hz,hz.le,hn,hp]
  · subst z
    cases strict <;>
      simp [polySigns,Poly.const,PhaseSigns.decisions,PhaseSigns.rows,PhaseAffine.seam,
        PhaseSigns.decision,PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
        PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,
        betweenSeams,TailCompiler.traverse,onePiece]
  · have hn : ¬z≤0 := not_le.mpr hz
    have hp : ¬z<0 := not_lt.mpr hz.le
    cases strict <;>
      simp [polySigns,Poly.const,PhaseSigns.decisions,PhaseSigns.rows,PhaseAffine.seam,
        PhaseSigns.decision,PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
        PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,
        betweenSeams,TailCompiler.traverse,onePiece,hz,hz.le,hn,hp]

private theorem closedGuard_series (g : Guard) (P : ℚ) (s : Span)
    (hs : s.lower<s.upper) {v : Bool} (h : closedGuard? g=some v) :
    guardSeries P [] s g=some (onePiece s v) := by
  induction g generalizing v with
  | affine a strict => simp [closedGuard?] at h
  | integer a b strict =>
    cases ha : closedInteger? a with
    | none => simp [closedGuard?,ha] at h
    | some u =>
      cases hb : closedInteger? b with
      | none => simp [closedGuard?,ha,hb] at h
      | some w =>
        have hv : (if strict then decide (u<w) else decide (u≤w))=v := by
          simpa [closedGuard?,ha,hb] using h
        subst v
        simp only [guardSeries,closedInteger_series a P s hs ha,
          closedInteger_series b P s hs hb,Option.bind_eq_bind,Option.bind_some]
        rw [overlay_one s hs]
        apply refine_one
        have he := const_decisions ((w:ℚ)-(u:ℚ)) s strict
        simpa [Poly.sub,Poly.add,Poly.scale,Poly.const,sub_pos,sub_nonneg,sub_eq_add_neg] using he
  | and a b ia ib =>
    cases ha : closedGuard? a with
    | none => simp [closedGuard?,ha] at h
    | some u =>
      cases hb : closedGuard? b with
      | none => simp [closedGuard?,ha,hb] at h
      | some w =>
        have hv : (u && w)=v := by simpa [closedGuard?,ha,hb] using h
        subst v
        simp only [guardSeries,ia ha,ib hb,Option.bind_eq_bind,Option.bind_some]
        rw [overlay_one s hs]
        rfl
  | or a b ia ib =>
    cases ha : closedGuard? a with
    | none => simp [closedGuard?,ha] at h
    | some u =>
      cases hb : closedGuard? b with
      | none => simp [closedGuard?,ha,hb] at h
      | some w =>
        have hv : (u || w)=v := by simpa [closedGuard?,ha,hb] using h
        subst v
        simp only [guardSeries,ia ha,ib hb,Option.bind_eq_bind,Option.bind_some]
        rw [overlay_one s hs]
        rfl
  | not a ia =>
    cases ha : closedGuard? a with
    | none => simp [closedGuard?,ha] at h
    | some u =>
      have hv : (!u)=v := by simpa [closedGuard?,ha] using h
      subst v
      simp [guardSeries,ia ha,mapPieces,onePiece]

-- The seam lemmas are proof-only versions of TranslatedTemplateWF:1361ff.
private theorem noSeam_nonpos (a : PhaseAffine) (s : Span)
    (h : a.nonposOver s=true) : a.seam s=none := by
  have he : a.atQ s.lower≤0 ∧ a.atQ s.upper≤0 := by
    simpa only [PhaseAffine.nonposOver,decide_eq_true_eq] using h
  by_cases ha : a.slope=0
  · simp [PhaseAffine.seam,ha]
  · simp only [PhaseAffine.seam,ha,ite_false]
    change (if s.lower < -a.intercept/a.slope ∧ -a.intercept/a.slope < s.upper
      then some (-a.intercept/a.slope) else none)=none
    by_cases hr : s.lower < -a.intercept/a.slope ∧ -a.intercept/a.slope < s.upper
    · exfalso
      have hz : a.intercept+a.slope*(-a.intercept/a.slope)=0 := by field_simp [ha]; ring
      rcases lt_or_gt_of_ne ha with hn | hp
      · have hm := mul_lt_mul_of_neg_left hr.1 hn
        dsimp only [PhaseAffine.atQ] at he
        nlinarith only [hm,hz,he.1]
      · have hm := mul_lt_mul_of_pos_left hr.2 hp
        dsimp only [PhaseAffine.atQ] at he
        nlinarith only [hm,hz,he.2]
    · simp [hr]

private theorem noSeam_nonneg (a : PhaseAffine) (s : Span)
    (h : a.nonnegOver s=true) : a.seam s=none := by
  have he : 0≤a.atQ s.lower ∧ 0≤a.atQ s.upper := by
    simpa only [PhaseAffine.nonnegOver,decide_eq_true_eq] using h
  by_cases ha : a.slope=0
  · simp [PhaseAffine.seam,ha]
  · simp only [PhaseAffine.seam,ha,ite_false]
    change (if s.lower < -a.intercept/a.slope ∧ -a.intercept/a.slope < s.upper
      then some (-a.intercept/a.slope) else none)=none
    by_cases hr : s.lower < -a.intercept/a.slope ∧ -a.intercept/a.slope < s.upper
    · exfalso
      have hz : a.intercept+a.slope*(-a.intercept/a.slope)=0 := by field_simp [ha]; ring
      rcases lt_or_gt_of_ne ha with hn | hp
      · have hm := mul_lt_mul_of_neg_left hr.2 hn
        dsimp only [PhaseAffine.atQ] at he
        nlinarith only [hm,hz,he.2]
      · have hm := mul_lt_mul_of_pos_left hr.1 hp
        dsimp only [PhaseAffine.atQ] at he
        nlinarith only [hm,hz,he.1]
    · simp [hr]

private theorem decisions_single (a : PhaseSigns) (s : Span) (strict b : Bool)
    (hSeam : ∀ row ∈ a.rows, row.seam s=none)
    (hDecision : a.decision s strict=some b) :
    a.decisions s strict=some (onePiece s b) := by
  have h0 := hSeam a.constant (by simp [PhaseSigns.rows])
  have h1 := hSeam a.linear (by simp [PhaseSigns.rows])
  have h2 := hSeam a.quadratic (by simp [PhaseSigns.rows])
  have h3 := hSeam a.cubic (by simp [PhaseSigns.rows])
  cases s with
  | mk l r =>
    simpa [PhaseSigns.decisions,PhaseSigns.rows,h0,h1,h2,h3,
      betweenSeams,TailCompiler.traverse,onePiece,hDecision]

private theorem decisions_true (a : PhaseSigns) (s : Span)
    (hRows : a.rows.all (fun row => row.nonnegOver s)=true)
    (hPos : a.constant.posInside s=true) :
    a.decisions s true=some (onePiece s true) := by
  apply decisions_single
  · intro row hrow
    exact noSeam_nonneg row s (List.all_eq_true.mp hRows row hrow)
  · simp [PhaseSigns.decision,hRows,hPos]

private theorem decisions_false (a : PhaseSigns) (s : Span)
    (hRows : a.rows.all (fun row => row.nonposOver s)=true)
    (hNeg : a.constant.negInside s=true) :
    a.decisions s true=some (onePiece s false) := by
  have hh : a.constant.nonposOver s=true ∧
      (a.constant.atQ s.lower<0 ∨ a.constant.atQ s.upper<0) := by
    simpa only [PhaseAffine.negInside,Bool.and_eq_true,decide_eq_true_eq] using hNeg
  have hNot : a.constant.nonnegOver s=false := by
    unfold PhaseAffine.nonnegOver
    rw [decide_eq_false_iff_not]
    intro hp
    rcases hh.2 with hn | hn
    · exact (not_le_of_gt hn) hp.1
    · exact (not_le_of_gt hn) hp.2
  apply decisions_single
  · intro row hrow
    exact noSeam_nonpos row s (List.all_eq_true.mp hRows row hrow)
  · have hAll : a.rows.all (fun row => row.nonnegOver s)=false := by
      simp [PhaseSigns.rows,hNot]
    simp [PhaseSigns.decision,hAll,hRows]

private theorem lower_decisions (P U l : ℚ) (hP : 0<P) (hU : 0<U)
    {v : Bool} (h : lowerDecision? (1/U) l=some v) :
    ((⟨Poly.const (-l),Poly.const 1⟩:Score).signs P).decisions ⟨U,U+P⟩ true=
      some (onePiece ⟨U,U+P⟩ v) := by
  by_cases hl : l≤0
  · have hv : true=v := by simpa [lowerDecision?,hl] using h
    subst v
    have hn : 0≤-l := neg_nonneg.mpr hl
    have hUl := mul_nonneg hU.le hn
    have hPl := mul_nonneg hP.le hn
    apply decisions_true
    · simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonnegOver,PhaseAffine.atQ]
      refine ⟨⟨?_,?_⟩,?_⟩ <;> nlinarith
    · simp [Score.signs,Poly.const,PhaseAffine.posInside,PhaseAffine.nonnegOver,PhaseAffine.atQ]
      constructor
      · constructor <;> nlinarith
      · left; nlinarith
  · have hlp : 0<l := lt_of_not_ge hl
    by_cases hb : 1/U≤l
    · have hv : false=v := by simpa only [lowerDecision?,if_neg hl,if_pos hb,Option.some.injEq] using h
      subst v
      have hL : 1≤l*U := by
        have hh := (div_le_iff₀ hU).mp hb
        nlinarith only [hh]
      have hT : 1<l*(U+P) := by nlinarith [mul_pos hlp hP]
      have hPl := mul_pos hP hlp
      apply decisions_false
      · simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonposOver,PhaseAffine.atQ]
        refine ⟨⟨?_,?_⟩,?_⟩ <;> nlinarith
      · simp [Score.signs,Poly.const,PhaseAffine.negInside,PhaseAffine.nonposOver,PhaseAffine.atQ]
        constructor
        · constructor <;> nlinarith
        · right; nlinarith
    · have hn : (none : Option Bool)=some v := by
        simpa only [lowerDecision?,if_neg hl,if_neg hb] using h
      cases hn

private theorem upper_decisions (P U r : ℚ) (hP : 0<P) (hU : 0<U)
    {v : Bool} (h : upperDecision? (1/U) r=some v) :
    ((⟨Poly.const r,Poly.const (-1)⟩:Score).signs P).decisions ⟨U,U+P⟩ true=
      some (onePiece ⟨U,U+P⟩ v) := by
  by_cases hr : r≤0
  · have hv : false=v := by simpa only [upperDecision?,if_pos hr,Option.some.injEq] using h
    subst v
    have hUr := mul_nonpos_of_nonpos_of_nonneg hr hU.le
    have hPr := mul_nonpos_of_nonneg_of_nonpos hP.le hr
    have hUP : 0≤U+P := add_nonneg hU.le hP.le
    have hUPr := mul_nonpos_of_nonpos_of_nonneg hr hUP
    apply decisions_false
    · simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonposOver,PhaseAffine.atQ]
      refine ⟨⟨?_,?_⟩,?_⟩ <;> nlinarith
    · simp [Score.signs,Poly.const,PhaseAffine.negInside,PhaseAffine.nonposOver,PhaseAffine.atQ]
      constructor
      · constructor <;> nlinarith
      · left; nlinarith
  · have hrp : 0<r := lt_of_not_ge hr
    by_cases hb : 1/U≤r
    · have hv : true=v := by
        simpa only [upperDecision?,if_neg hr,if_pos hb,Option.some.injEq] using h
      subst v
      have hL : 1≤r*U := by
        have hh := (div_le_iff₀ hU).mp hb
        nlinarith only [hh]
      have hT : 1<r*(U+P) := by nlinarith [mul_pos hrp hP]
      have hPr := mul_pos hP hrp
      apply decisions_true
      · simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonnegOver,PhaseAffine.atQ]
        refine ⟨⟨?_,?_⟩,?_⟩ <;> nlinarith
      · simp [Score.signs,Poly.const,PhaseAffine.posInside,PhaseAffine.nonnegOver,PhaseAffine.atQ]
        constructor
        · constructor <;> nlinarith
        · right; nlinarith
    · have hn : (none : Option Bool)=some v := by
        simpa only [upperDecision?,if_neg hr,if_neg hb] using h
      cases hn

private theorem window_series (g : Guard) (P U l r : ℚ) (hP : 0<P) (hU : 0<U)
    (h : window? g=some (l,r)) {lower upper : Bool}
    (hlower : lowerDecision? (1/U) l=some lower)
    (hupper : upperDecision? (1/U) r=some upper) :
    guardSeries P [] ⟨U,U+P⟩ g=some (onePiece ⟨U,U+P⟩ (lower && upper)) := by
  cases g with
  | and ga gb =>
    cases ga with
    | affine a sa =>
      rcases a with ⟨coord,a,b,off⟩
      cases coord <;> cases sa <;> try { simp [window?] at h }
      cases gb with
      | affine c sb =>
        rcases c with ⟨coord,c,d,off'⟩
        cases coord <;> cases sb <;> try { simp [window?] at h }
        cases ha : closedCoeff? a with
        | none => simp [window?,ha] at h
        | some av =>
          cases hb : closedCoeff? b with
          | none => simp [window?,ha,hb] at h
          | some bv =>
            cases hc : closedCoeff? c with
            | none => simp [window?,ha,hb,hc] at h
            | some cv =>
              cases hd : closedCoeff? d with
              | none => simp [window?,ha,hb,hc,hd] at h
              | some dv =>
                by_cases hv : bv=1 ∧ dv=(-1)
                · have he : (-av,cv)=(l,r) := by
                    simpa [window?,ha,hb,hc,hd,hv] using h
                  have hl : -av=l := congrArg Prod.fst he
                  have hr : cv=r := congrArg Prod.snd he
                  have hae : a.eval [] = -l := by rw [closedCoeff_eq a [] ha,←hl]; simp
                  have hbe : b.eval [] = 1 := (closedCoeff_eq b [] hb).trans hv.1
                  have hce : c.eval [] = r := (closedCoeff_eq c [] hc).trans hr
                  have hde : d.eval [] = -1 := (closedCoeff_eq d [] hd).trans hv.2
                  simp only [guardSeries,guardScore,coeffPoly_nil,hae,hbe,hce,hde,
                    Option.pure_def,Option.bind_eq_bind,Option.bind_some]
                  rw [lower_decisions P U l hP hU hlower,upper_decisions P U r hP hU hupper]
                  simp only [Option.bind_some]
                  rw [overlay_one ⟨U,U+P⟩ (by dsimp; linarith)]
                  rfl
                · simp [window?,ha,hb,hc,hd,hv] at h
      | _ => simp [window?] at h
    | _ => simp [window?] at h
  | _ => simp [window?] at h

private def StableItem (bound : ℚ) : Item → Prop
  | .affine _ => True
  | .interval l r _ => (∃ v, lowerDecision? bound l=some v) ∧
      (∃ v, upperDecision? bound r=some v)

private theorem tailFold_stable (bound : ℚ) (xs : List Item) (acc f : Form)
    (h : tailFold bound xs acc=some f) : ∀ i ∈ xs, StableItem bound i := by
  induction xs generalizing acc with
  | nil => simp
  | cons i xs ih =>
    cases i with
    | affine value =>
      have hh : tailFold bound xs (addForm acc value)=some f := by simpa [tailFold] using h
      simpa [StableItem] using ih _ hh
    | interval l r value =>
      cases hl : lowerDecision? bound l with
      | none => simp [tailFold,hl] at h
      | some lower =>
        cases hr : upperDecision? bound r with
        | none => simp [tailFold,hl,hr] at h
        | some upper =>
          have hh : tailFold bound xs (if lower && upper then addForm acc value else acc)=some f := by
            simpa [tailFold,hl,hr] using h
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨⟨lower,hl⟩,⟨upper,hr⟩⟩
          · exact ih _ hh j hj

private theorem pushAffine_subset (f : Form) (acc : List Item) :
    acc ⊆ pushAffine f acc := by
  by_cases h : f.u=0 ∧ f.v=0
  · simp [pushAffine,h]
  · intro i hi
    simp [pushAffine,h,hi]

private theorem collect_subset (E : GExpr) (q : ℚ) (acc out : List Item)
    (h : collect q E acc=some out) : acc ⊆ out := by
  induction E generalizing q acc out with
  | affine a b off =>
    cases hf : closedForm? a b with
    | none => simp [collect,hf] at h
    | some f =>
      have ho : pushAffine (scaleForm q f) acc=out := by simpa [collect,hf] using h
      rw [← ho]
      exact pushAffine_subset _ _
  | integer a =>
    cases hz : closedInteger? a with
    | none => simp [collect,hz] at h
    | some z =>
      have ho : pushAffine (scaleForm q ⟨(z:ℚ),0⟩) acc=out := by simpa [collect,hz] using h
      rw [← ho]
      exact pushAffine_subset _ _
  | add a b ia ib =>
    cases hr : collect q b acc with
    | none => simp [collect,hr] at h
    | some rest =>
      have ha : collect q a rest=some out := by simpa [collect,hr] using h
      intro i hi
      exact ia q rest out ha (ib q acc rest hr hi)
  | scale c a ia => exact ia (q*c) acc out (by simpa [collect] using h)
  | indexScale c a ia =>
    cases hz : closedIndex? c with
    | none => simp [collect,hz] at h
    | some z => exact ia (q*(z:ℚ)) acc out (by simpa [collect,hz] using h)
  | choose g a b ia ib =>
    cases hg : closedGuard? g with
    | some v =>
      cases v with
      | false => exact ib q acc out (by simpa [collect,hg] using h)
      | true => exact ia q acc out (by simpa [collect,hg] using h)
    | none =>
      cases hw : window? g with
      | none => simp [collect,hg,hw] at h
      | some pair =>
        obtain ⟨l,r⟩ := pair
        cases a <;> cases b <;> try { simp [collect,hg,hw] at h }
        rename_i av bv off az bz off'
        cases hv : closedForm? av bv with
        | none => simp [collect,hg,hw,hv] at h
        | some value =>
          cases hz : closedForm? az bz with
          | none => simp [collect,hg,hw,hv,hz] at h
          | some alternate =>
            by_cases hzero : alternate.u=0 ∧ alternate.v=0
            · have ho : Item.interval l r (scaleForm q value)::acc=out := by
                simpa [collect,hg,hw,hv,hz,hzero] using h
              rw [← ho]
              intro i hi
              exact List.mem_cons_of_mem _ hi
            · simp [collect,hg,hw,hv,hz,hzero] at h
  | min a b ia ib => simp [collect] at h
  | max a b ia ib => simp [collect] at h
  | sum l r a ia => simp [collect] at h
  | labels order a ia => simp [collect] at h
  | residue a => simp [collect] at h

private theorem collect_tail_constant (E : GExpr) (q : ℚ) (acc out : List Item)
    (P U : ℚ) (hP : 0<P) (hU : 0<U) (h : collect q E acc=some out)
    (hall : ∀ i ∈ out, StableItem (1/U) i) :
    ∃ f : Form, scoreSeries P [] ⟨U,U+P⟩ E=
      some (onePiece ⟨U,U+P⟩ ⟨Poly.const f.u,Poly.const f.v⟩) := by
  have hs : (⟨U,U+P⟩:Span).lower<(⟨U,U+P⟩:Span).upper := by dsimp; linarith
  induction E generalizing q acc out with
  | affine a b off =>
    cases hf : closedForm? a b with
    | none => simp [collect,hf] at h
    | some f =>
      obtain ⟨ha,hb⟩ := closedForm_eq a b [] hf
      exact ⟨f,by simp [scoreSeries,coeffPoly_nil,ha,hb]⟩
  | integer a =>
    cases hz : closedInteger? a with
    | none => simp [collect,hz] at h
    | some z =>
      refine ⟨⟨(z:ℚ),0⟩,?_⟩
      simp [scoreSeries,closedInteger_series a P ⟨U,U+P⟩ hs hz,mapPieces,onePiece,Poly.zero,Poly.const]
  | add a b ia ib =>
    cases hr : collect q b acc with
    | none => simp [collect,hr] at h
    | some rest =>
      have ha : collect q a rest=some out := by simpa [collect,hr] using h
      have hallrest : ∀ i ∈ rest, StableItem (1/U) i :=
        fun i hi => hall i (collect_subset a q rest out ha hi)
      obtain ⟨fa,hfa⟩ := ia q rest out ha hall
      obtain ⟨fb,hfb⟩ := ib q acc rest hr hallrest
      refine ⟨addForm fa fb,?_⟩
      simp only [scoreSeries,hfa,hfb,Option.bind_eq_bind,Option.bind_some]
      rw [overlay_one ⟨U,U+P⟩ hs]
      simp [mapPieces,onePiece,Score.add,Poly.add,Poly.const,addForm]
  | scale c a ia =>
    have ha : collect (q*c) a acc=some out := by simpa [collect] using h
    obtain ⟨f,hf⟩ := ia (q*c) acc out ha hall
    refine ⟨scaleForm c f,?_⟩
    by_cases hc : c=1 <;>
      simp [scoreSeries,hf,mapPieces,onePiece,Score.scale,Poly.scale,Poly.const,scaleForm,hc]
  | indexScale c a ia =>
    cases hz : closedIndex? c with
    | none => simp [collect,hz] at h
    | some z =>
      have ha : collect (q*(z:ℚ)) a acc=some out := by simpa [collect,hz] using h
      obtain ⟨f,hf⟩ := ia (q*(z:ℚ)) acc out ha hall
      refine ⟨scaleForm (z:ℚ) f,?_⟩
      simp only [scoreSeries,indexPoly_nil,closedIndex_eq c [] hz,hf,
        Option.bind_eq_bind,Option.bind_some]
      apply refine_one
      by_cases hc : z=1 <;>
        simp [Score.indexScale,Poly.mul,Poly.const,scaleForm,hc]
  | choose g a b ia ib =>
    cases hg : closedGuard? g with
    | some v =>
      have hgs := closedGuard_series g P ⟨U,U+P⟩ hs hg
      cases v with
      | false =>
        have ha : collect q b acc=some out := by simpa [collect,hg] using h
        obtain ⟨f,hf⟩ := ib q acc out ha hall
        refine ⟨f,?_⟩
        simp only [scoreSeries,hgs,Option.bind_eq_bind,Option.bind_some]
        apply refine_one
        exact hf
      | true =>
        have ha : collect q a acc=some out := by simpa [collect,hg] using h
        obtain ⟨f,hf⟩ := ia q acc out ha hall
        refine ⟨f,?_⟩
        simp only [scoreSeries,hgs,Option.bind_eq_bind,Option.bind_some]
        apply refine_one
        exact hf
    | none =>
      cases hw : window? g with
      | none => simp [collect,hg,hw] at h
      | some pair =>
        obtain ⟨l,r⟩ := pair
        cases a <;> cases b <;> try { simp [collect,hg,hw] at h }
        rename_i av bv off az bz off'
        cases hv : closedForm? av bv with
        | none => simp [collect,hg,hw,hv] at h
        | some value =>
          cases hz : closedForm? az bz with
          | none => simp [collect,hg,hw,hv,hz] at h
          | some alternate =>
            by_cases hzero : alternate.u=0 ∧ alternate.v=0
            · have ho : Item.interval l r (scaleForm q value)::acc=out := by
                simpa [collect,hg,hw,hv,hz,hzero] using h
              have hi : Item.interval l r (scaleForm q value)∈out := by
                rw [← ho]; exact List.mem_cons_self
              obtain ⟨⟨lower,hlower⟩,⟨upper,hupper⟩⟩ := hall _ hi
              have hgs := window_series g P U l r hP hU hw hlower hupper
              obtain ⟨hav,hbv⟩ := closedForm_eq av bv [] hv
              obtain ⟨haz,hbz⟩ := closedForm_eq az bz [] hz
              refine ⟨if lower && upper then value else alternate,?_⟩
              simp only [scoreSeries,hgs,Option.bind_eq_bind,Option.bind_some]
              apply refine_one
              cases hchoice : lower && upper <;>
                simp [hchoice,scoreSeries,coeffPoly_nil,hav,hbv,haz,hbz]
            · simp [collect,hg,hw,hv,hz,hzero] at h
  | min a b ia ib => simp [collect] at h
  | max a b ia ib => simp [collect] at h
  | sum l r a ia => simp [collect] at h
  | labels order a ia => simp [collect] at h
  | residue a => simp [collect] at h

private theorem lowerDecision_value (bound l : ℚ) {v : Bool}
    (h : lowerDecision? bound l=some v) (x : ℝ) (hx : 0<x) (hxb : x<(bound:ℝ)) :
    (l:ℝ)<x ↔ v=true := by
  by_cases hl : l≤0
  · have hv : true=v := by simpa only [lowerDecision?,if_pos hl,Option.some.injEq] using h
    subst v
    simp only [iff_true]
    exact (Rat.cast_nonpos.mpr hl).trans_lt hx
  · by_cases hb : bound≤l
    · have hv : false=v := by simpa only [lowerDecision?,if_neg hl,if_pos hb,Option.some.injEq] using h
      subst v
      simp only [Bool.false_eq_true,iff_false]
      exact not_lt.mpr (hxb.le.trans (Rat.cast_le.mpr hb))
    · simp only [lowerDecision?,if_neg hl,if_neg hb] at h
      cases h

private theorem upperDecision_value (bound r : ℚ) {v : Bool}
    (h : upperDecision? bound r=some v) (x : ℝ) (hx : 0<x) (hxb : x<(bound:ℝ)) :
    x<(r:ℝ) ↔ v=true := by
  by_cases hr : r≤0
  · have hv : false=v := by simpa only [upperDecision?,if_pos hr,Option.some.injEq] using h
    subst v
    simp only [Bool.false_eq_true,iff_false]
    exact not_lt.mpr ((Rat.cast_nonpos.mpr hr).trans hx.le)
  · by_cases hb : bound≤r
    · have hv : true=v := by simpa only [upperDecision?,if_neg hr,if_pos hb,Option.some.injEq] using h
      subst v
      simp only [iff_true]
      exact hxb.trans_le (Rat.cast_le.mpr hb)
    · simp only [upperDecision?,if_neg hr,if_neg hb] at h
      cases h

private theorem addForm_value (a b : Form) (x : ℝ) :
    formValue (addForm a b) x=formValue a x+formValue b x := by
  simp only [addForm,formValue,Rat.cast_add]
  ring

private theorem tailFold_value (bound : ℚ) (xs : List Item) (acc f : Form)
    (h : tailFold bound xs acc=some f) (x : ℝ) (hx : 0<x) (hxb : x<(bound:ℝ)) :
    itemsValue xs x+formValue acc x=formValue f x := by
  induction xs generalizing acc with
  | nil =>
    have hf : acc=f := by simpa [tailFold] using h
    simp [itemsValue,hf]
  | cons i xs ih =>
    cases i with
    | affine value =>
      have hh : tailFold bound xs (addForm acc value)=some f := by simpa [tailFold] using h
      have he := ih _ hh
      simp only [addForm_value] at he
      simpa [itemsValue,Item.valueAt,add_assoc,add_left_comm,add_comm] using he
    | interval l r value =>
      cases hl : lowerDecision? bound l with
      | none => simp [tailFold,hl] at h
      | some lower =>
        cases hr : upperDecision? bound r with
        | none => simp [tailFold,hl,hr] at h
        | some upper =>
          have hw : ((l:ℝ)<x ∧ x<(r:ℝ)) ↔ (lower && upper)=true := by
            simp only [lowerDecision_value bound l hl x hx hxb,
              upperDecision_value bound r hr x hx hxb,Bool.and_eq_true]
          have hh : tailFold bound xs (if lower && upper then addForm acc value else acc)=some f := by
            simpa [tailFold,hl,hr] using h
          have he := ih _ hh
          cases hc : lower && upper <;>
            simpa [itemsValue,Item.valueAt,hw,hc,addForm_value,add_assoc,add_left_comm,add_comm] using he

private theorem constant_series_value (E : GExpr) (P U : ℚ) (f : Form)
    (hU : 0<U) (h : scoreSeries P [] ⟨U,U+P⟩ E=
      some (onePiece ⟨U,U+P⟩ ⟨Poly.const f.u,Poly.const f.v⟩))
    (t : ℝ) (ht : (U:ℝ)<t ∧ t<((U+P:ℚ):ℝ)) :
    formValue f t⁻¹=E.cont t⁻¹ := by
  have hUr : 0<(U:ℝ) := Rat.cast_pos.mpr hU
  have hout := TailCompiler.scoreSeriesSound E h
    (x:=⟨⟨U,U+P⟩,⟨Poly.const f.u,Poly.const f.v⟩⟩) (by simp [onePiece])
    (es:=[]) (n:=0) (by simp [EnvVal]) (by norm_num) ht
    (by simp only [Int.cast_zero,mul_zero,zero_add]; linarith)
  simpa [Score.val,Poly.val,Poly.const,formValue,GExpr.cont,div_eq_mul_inv] using hout

private theorem form_eq_two (a b : Form) (x y : ℝ) (hxy : x≠y)
    (hx : formValue a x=formValue b x) (hy : formValue a y=formValue b y) : a=b := by
  have hv : a.v=b.v := by
    by_contra hv
    exact hxy (GExpr.HeadCompile.crossing_unique a b hv x y hx hy)
  have huR : (a.u:ℝ)=(b.u:ℝ) := by
    simp only [formValue,hv] at hx
    linarith
  have hu : a.u=b.u := by exact_mod_cast huR
  cases a; cases b
  simp_all

private theorem tailFold_series_eq (E : GExpr) (packet : Packet) (P U : ℚ) (f g : Form)
    (hp : readPacket? E=some packet) (hP : 0<P) (hU : 0<U)
    (hf : tailFold (1/U) packet.items ⟨0,0⟩=some f)
    (hg : scoreSeries P [] ⟨U,U+P⟩ E=
      some (onePiece ⟨U,U+P⟩ ⟨Poly.const g.u,Poly.const g.v⟩)) : g=f := by
  have hUr : 0<(U:ℝ) := Rat.cast_pos.mpr hU
  have hPr : 0<(P:ℝ) := Rat.cast_pos.mpr hP
  have he : ∀ t : ℝ, (U:ℝ)<t → t<((U+P:ℚ):ℝ) →
      formValue g t⁻¹=formValue f t⁻¹ := by
    intro t ht htop
    have ht0 : 0<t := hUr.trans ht
    have hx : 0<t⁻¹ := inv_pos.mpr ht0
    have hxb : t⁻¹<((1/U:ℚ):ℝ) := by
      have hh := one_div_lt_one_div_of_lt hUr ht
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_inv,one_div] using hh
    have hval := tailFold_value (1/U) packet.items ⟨0,0⟩ f hf t⁻¹ hx hxb
    rw [readPacket_value E packet hp] at hval
    have hcont : E.cont t⁻¹=formValue f t⁻¹ := by simpa [formValue] using hval
    exact (constant_series_value E P U g hU hg t ⟨ht,htop⟩).trans hcont
  let t : ℝ := (U:ℝ)+(P:ℝ)/3
  let w : ℝ := (U:ℝ)+2*(P:ℝ)/3
  have htw : t≠w := by dsimp [t,w]; nlinarith
  have hxy : t⁻¹≠w⁻¹ := by
    intro hh
    apply htw
    have hh' := congrArg (fun z : ℝ => z⁻¹) hh
    simpa using hh'
  apply form_eq_two g f t⁻¹ w⁻¹ hxy
  · apply he <;> dsimp [t] <;> push_cast <;> linarith
  · apply he <;> dsimp [w] <;> push_cast <;> linarith

private theorem readPacket_fields (E : GExpr) (packet : Packet)
    (h : readPacket? E=some packet) :
    collect 1 E []=some packet.items ∧ packet.period=scorePeriod E := by
  cases hc : collect 1 E [] with
  | none => simp [readPacket?,hc] at h
  | some items =>
    have hp : (⟨items,scorePeriod E⟩:Packet)=packet := by simpa [readPacket?,hc] using h
    subst packet
    exact ⟨rfl,rfl⟩

private theorem tailCandidate_eq (E : GExpr) (packet : Packet) (X : ℚ)
    (hp : readPacket? E=some packet) {out : ℚ × ℚ × List RootTailTerm}
    (hc : packet.tailCandidate? X=some out) : E.tailEmit X=some out := by
  let P : ℚ := (Max.max 1 packet.period : ℕ)
  let U := Max.max P (1/X)
  have hP : 0<P := by
    dsimp [P]
    exact_mod_cast (Nat.zero_lt_one.trans_le (Nat.le_max_left 1 packet.period))
  have hU : 0<U := hP.trans_le (le_max_left P (1/X))
  have hfields := readPacket_fields E packet hp
  change (do
    let f ← tailFold (1/U) packet.items ⟨0,0⟩
    let xs := onePiece (⟨U,U+P⟩:Span) (⟨Poly.const f.u,Poly.const f.v⟩:Score)
    if checkCover (U+P) U xs then
      let terms ← TailCompiler.traverse (checkLeaf P) xs
      pure (U,P,terms)
    else none)=some out at hc
  cases hf : tailFold (1/U) packet.items ⟨0,0⟩ with
  | none =>
    simp only [hf,Option.bind_eq_bind,Option.bind_none] at hc
    cases hc
  | some f =>
    have hall := tailFold_stable (1/U) packet.items ⟨0,0⟩ f hf
    obtain ⟨g,hg⟩ := collect_tail_constant E 1 [] packet.items P U hP hU hfields.1 hall
    have heq := tailFold_series_eq E packet P U f g hp hP hU hf hg
    subst g
    unfold GExpr.tailEmit
    rw [← hfields.2]
    change (do
      let xs ← scoreSeries P [] ⟨U,U+P⟩ E
      if checkCover (U+P) U xs then
        let terms ← TailCompiler.traverse (checkLeaf P) xs
        pure (U,P,terms)
      else none)=some out
    rw [hg]
    simpa only [hf,Option.bind_eq_bind,Option.bind_some] using hc

private theorem integrate_ext_head (H : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (E : GExpr) (X : ℚ)
    (h : ∀ U, guardedAffineValue .direct (guardedAffineEmit (1/U) X (H E X U))=
      guardedAffineValue .direct (guardedAffineEmit (1/U) X (E.compileHead X U))) :
    GExpr.integrate H GExpr.tailEmit E X=GExpr.integrate GExpr.compileHead GExpr.tailEmit E X := by
  cases ht : E.tailEmit X with
  | none => simp [GExpr.integrate,ht]
  | some out =>
    obtain ⟨U,P,T⟩ := out
    simp only [GExpr.integrate,ht]
    unfold guardedIntegralValue
    rw [h U]

end GExpr.SparseCompile

/-- Evaluate one shared affine packet; retain the reference on unsupported or unstable input. -/
def GExpr.integrateSparse (E : GExpr) (X : ℚ) : Option ClosedExpr :=
  match GExpr.SparseCompile.readPacket? E with
  | none => GExpr.integrate GExpr.SparseCompile.headDispatch GExpr.tailEmit E X
  | some packet =>
      match packet.tailCandidate? X with
      | none => GExpr.integrate (fun _ _ U => packet.head X U) GExpr.tailEmit E X
      | some (U,P,T) =>
          some (guardedIntegralValue .direct (guardedAffineEmit (1/U) X (packet.head X U)) P
            (guardedTailEmit U P T))

theorem GExpr.integrateSparse_eq (E : GExpr) (X : ℚ) :
    E.integrateSparse X=GExpr.integrate GExpr.compileHead GExpr.tailEmit E X := by
  cases hp : GExpr.SparseCompile.readPacket? E with
  | none =>
    simpa only [GExpr.integrateSparse,hp] using
      GExpr.SparseCompile.integrate_ext_head GExpr.SparseCompile.headDispatch E X
        (fun U => GExpr.SparseCompile.headDispatch_value_eq E X U)
  | some packet =>
    cases hc : packet.tailCandidate? X with
    | none =>
      have hh : ∀ U, guardedAffineValue .direct (guardedAffineEmit (1/U) X (packet.head X U))=
          guardedAffineValue .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
        intro U
        simpa only [GExpr.compileHeadSparse,hp] using E.compileHeadSparse_value_eq X U
      simpa only [GExpr.integrateSparse,hp,hc] using
        GExpr.SparseCompile.integrate_ext_head (fun _ _ U => packet.head X U) E X hh
    | some out =>
      obtain ⟨U,P,T⟩ := out
      have ht := GExpr.SparseCompile.tailCandidate_eq E packet X hp hc
      have hh : guardedAffineValue .direct (guardedAffineEmit (1/U) X (packet.head X U))=
          guardedAffineValue .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
        simpa only [GExpr.compileHeadSparse,hp] using E.compileHeadSparse_value_eq X U
      simp only [GExpr.integrateSparse,hp,hc,GExpr.integrate,ht]
      unfold guardedIntegralValue
      rw [hh]

/-- The canonical class fold over exactly equal faster unit values. -/
def classIntegrateSparseC (M : ℕ) (E : ℕ → GExpr) (X : ℚ) : Option ClosedExpr :=
  let us := unitResidues M
  (us.mapM fun u => (E u).integrateSparse X).map fun es =>
    (ClosedExpr.smul ((us.length:ℚ)⁻¹)
      (es.foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids

theorem classIntegrateSparseC_eq (M : ℕ) (E : ℕ → GExpr) (X : ℚ) :
    classIntegrateSparseC M E X=classIntegrateC M E X := by
  simp only [classIntegrateSparseC,classIntegrateC,classIntegrate,GExpr.integrateSparse_eq]

#print axioms GExpr.integrateSparse_eq
#print axioms classIntegrateSparseC_eq
end CatalanCore.Uniform.Content.Generic.UR
