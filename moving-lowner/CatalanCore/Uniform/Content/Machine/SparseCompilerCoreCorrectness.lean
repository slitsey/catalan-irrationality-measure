module

public import CatalanCore.Uniform.Content.Machine.SparseCompilerCore
public import CatalanCore.Uniform.Content.Machine.HeadCompileCorrectness
public import CatalanCore.Uniform.Content.Machine.Integrate
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.Integrate

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity MeasureTheory Set Filter
namespace GExpr.SparseCompile

private theorem closedIndex_eq (c : ICoeff) (env : List ℤ) {z : ℤ}
    (h : closedIndex? c=some z) : c.eval env=z := by
  induction c generalizing z with
  | constant k => simpa only [closedIndex?,Option.some.injEq,ICoeff.eval] using h
  | index i => simp [closedIndex?] at h
  | add a b ia ib =>
    cases ha : closedIndex? a with
    | none => simp [closedIndex?,ha] at h
    | some x =>
      cases hb : closedIndex? b with
      | none => simp [closedIndex?,ha,hb] at h
      | some y =>
        have hz : x+y=z := by simpa [closedIndex?,ha,hb] using h
        simpa only [ICoeff.eval,ia ha,ib hb] using hz
  | mul a b ia ib =>
    cases ha : closedIndex? a with
    | none => simp [closedIndex?,ha] at h
    | some x =>
      cases hb : closedIndex? b with
      | none => simp [closedIndex?,ha,hb] at h
      | some y =>
        have hz : x*y=z := by simpa [closedIndex?,ha,hb] using h
        simpa only [ICoeff.eval,ia ha,ib hb] using hz

private theorem closedCoeff_eq (c : Coeff) (env : List ℤ) {q : ℚ}
    (h : closedCoeff? c=some q) : c.eval env=q := by
  cases hi : closedIndex? c.index with
  | none => simp [closedCoeff?,hi] at h
  | some z =>
    have he := closedIndex_eq c.index env hi
    by_cases h1 : z=1
    · have hq : c.factor=q := by simpa [closedCoeff?,hi,h1] using h
      simpa [Coeff.eval,he,h1] using hq
    · by_cases h0 : z=0
      · have hq : (0:ℚ)=q := by simpa [closedCoeff?,hi,h1,h0] using h
        simpa [Coeff.eval,he,h0] using hq
      · have hq : c.factor*(z:ℚ)=q := by simpa [closedCoeff?,hi,h1,h0] using h
        simpa only [Coeff.eval,he] using hq

private theorem closedInteger_cont (e : IExpr) (env : List ℤ) (x : ℝ) {z : ℤ}
    (h : closedInteger? e=some z) : e.cont env x=z := by
  induction e generalizing z with
  | coefficient c => exact closedIndex_eq c env h
  | floor a => simp [closedInteger?] at h
  | add a b ia ib =>
    cases ha : closedInteger? a with
    | none => simp [closedInteger?,ha] at h
    | some u =>
      cases hb : closedInteger? b with
      | none => simp [closedInteger?,ha,hb] at h
      | some v =>
        have hz : u+v=z := by simpa [closedInteger?,ha,hb] using h
        simpa only [IExpr.cont,ia ha,ib hb] using hz
  | neg a ia =>
    cases ha : closedInteger? a with
    | none => simp [closedInteger?,ha] at h
    | some u =>
      have hz : -u=z := by simpa [closedInteger?,ha] using h
      simpa only [IExpr.cont,ia ha] using hz
  | mul a b ia ib =>
    cases ha : closedInteger? a with
    | none => simp [closedInteger?,ha] at h
    | some u =>
      cases hb : closedInteger? b with
      | none => simp [closedInteger?,ha,hb] at h
      | some v =>
        have hz : u*v=z := by simpa [closedInteger?,ha,hb] using h
        simpa only [IExpr.cont,ia ha,ib hb] using hz
  | mod a m ia =>
    cases ha : closedInteger? a with
    | none => simp [closedInteger?,ha] at h
    | some u =>
      have hz : u%(m:ℤ)=z := by simpa [closedInteger?,ha] using h
      simpa only [IExpr.cont,ia ha] using hz

private theorem closedGuard_cont (g : Guard) (env : List ℤ) (x : ℝ) {v : Bool}
    (h : closedGuard? g=some v) : g.cont env x ↔ v=true := by
  induction g generalizing v with
  | affine a strict => simp [closedGuard?] at h
  | integer a b strict =>
    cases ha : closedInteger? a with
    | none => simp [closedGuard?,ha] at h
    | some u =>
      cases hb : closedInteger? b with
      | none => simp [closedGuard?,ha,hb] at h
      | some w =>
        have hav := closedInteger_cont a env x ha
        have hbv := closedInteger_cont b env x hb
        cases strict <;> simp [closedGuard?,ha,hb] at h <;>
          subst v <;> simp [Guard.cont,hav,hbv]
  | and a b ia ib =>
    cases ha : closedGuard? a with
    | none => simp [closedGuard?,ha] at h
    | some u =>
      cases hb : closedGuard? b with
      | none => simp [closedGuard?,ha,hb] at h
      | some w =>
        have hv : (u && w)=v := by simpa [closedGuard?,ha,hb] using h
        subst v
        simp [Guard.cont,ia ha,ib hb]
  | or a b ia ib =>
    cases ha : closedGuard? a with
    | none => simp [closedGuard?,ha] at h
    | some u =>
      cases hb : closedGuard? b with
      | none => simp [closedGuard?,ha,hb] at h
      | some w =>
        have hv : (u || w)=v := by simpa [closedGuard?,ha,hb] using h
        subst v
        simp [Guard.cont,ia ha,ib hb]
  | not a ia =>
    cases ha : closedGuard? a with
    | none => simp [closedGuard?,ha] at h
    | some u =>
      have hv : (!u)=v := by simpa [closedGuard?,ha] using h
      subst v
      simp [Guard.cont,ia ha]

private theorem closedForm_eq (a b : Coeff) (env : List ℤ) {f : Form}
    (h : closedForm? a b=some f) : a.eval env=f.u ∧ b.eval env=f.v := by
  cases ha : closedCoeff? a with
  | none => simp [closedForm?,ha] at h
  | some u =>
    cases hb : closedCoeff? b with
    | none => simp [closedForm?,ha,hb] at h
    | some v =>
      have hf : (⟨u,v⟩:Form)=f := by simpa [closedForm?,ha,hb] using h
      subst f
      exact ⟨closedCoeff_eq a env ha,closedCoeff_eq b env hb⟩

private noncomputable def Item.valueAt (x : ℝ) : Item → ℝ
  | .affine f => formValue f x
  | .interval l r f => by classical exact
      if (l:ℝ)<x ∧ x<(r:ℝ) then formValue f x else 0

private noncomputable def itemsValue (xs : List Item) (x : ℝ) : ℝ :=
  (xs.map (fun i => i.valueAt x)).sum

private theorem scaleForm_value (q : ℚ) (f : Form) (x : ℝ) :
    formValue (scaleForm q f) x=(q:ℝ)*formValue f x := by
  by_cases h : q=1
  · subst q; simp [scaleForm]
  · simp only [scaleForm,if_neg h,formValue,Rat.cast_mul]
    ring

private theorem pushAffine_value (f : Form) (xs : List Item) (x : ℝ) :
    itemsValue (pushAffine f xs) x=formValue f x+itemsValue xs x := by
  by_cases h : f.u=0 ∧ f.v=0
  · simp [pushAffine,h,formValue,h.1,h.2]
  · simp [pushAffine,h,itemsValue,Item.valueAt]

private theorem window_cont (g : Guard) (env : List ℤ) (x : ℝ) {l r : ℚ}
    (h : window? g=some (l,r)) : g.cont env x ↔ (l:ℝ)<x ∧ x<(r:ℝ) := by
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
                  have hl := congrArg Prod.fst he
                  have hr := congrArg Prod.snd he
                  have hlR : -(av:ℝ)=(l:ℝ) := by exact_mod_cast hl
                  have hrR : (cv:ℝ)=(r:ℝ) := by exact_mod_cast hr
                  have hav := closedCoeff_eq a env ha
                  have hbv := closedCoeff_eq b env hb
                  have hcv := closedCoeff_eq c env hc
                  have hdv := closedCoeff_eq d env hd
                  simp only [Guard.cont,Affine.cont]
                  simp only [hav,hbv,hcv,hdv,hv.1,hv.2]
                  constructor <;> intro hx <;> constructor <;>
                    push_cast at * <;> simp_all <;> linarith
                · simp [window?,ha,hb,hc,hd,hv] at h
      | _ => simp [window?] at h
    | _ => simp [window?] at h
  | _ => simp [window?] at h

private theorem collect_value (E : GExpr) (q : ℚ) (acc out : List Item)
    (env : List ℤ) (x : ℝ) (h : collect q E acc=some out) :
    itemsValue out x=(q:ℝ)*E.contAt env x+itemsValue acc x := by
  induction E generalizing q acc out with
  | affine a b off =>
    cases hf : closedForm? a b with
    | none => simp [collect,hf] at h
    | some f =>
      have ho : pushAffine (scaleForm q f) acc=out := by simpa [collect,hf] using h
      rw [← ho,pushAffine_value,scaleForm_value]
      obtain ⟨ha,hb⟩ := closedForm_eq a b env hf
      simp [GExpr.contAt,formValue,ha,hb]
  | integer a =>
    cases hz : closedInteger? a with
    | none => simp [collect,hz] at h
    | some z =>
      have ho : pushAffine (scaleForm q ⟨(z:ℚ),0⟩) acc=out := by simpa [collect,hz] using h
      rw [← ho,pushAffine_value,scaleForm_value]
      simp [GExpr.contAt,formValue,closedInteger_cont a env x hz]
  | add a b ia ib =>
    cases hr : collect q b acc with
    | none => simp [collect,hr] at h
    | some rest =>
      have ha : collect q a rest=some out := by simpa [collect,hr] using h
      rw [ia q rest out ha,ib q acc rest hr]
      simp only [GExpr.contAt]
      ring
  | scale c a ia =>
    have ha : collect (q*c) a acc=some out := by simpa [collect] using h
    rw [ia (q*c) acc out ha]
    simp only [GExpr.contAt,Rat.cast_mul]
    ring
  | indexScale c a ia =>
    cases hz : closedIndex? c with
    | none => simp [collect,hz] at h
    | some z =>
      have ha : collect (q*(z:ℚ)) a acc=some out := by simpa [collect,hz] using h
      rw [ia (q*(z:ℚ)) acc out ha]
      simp only [GExpr.contAt,closedIndex_eq c env hz,Rat.cast_mul,Rat.cast_intCast]
      ring
  | choose g a b ia ib =>
    cases hg : closedGuard? g with
    | some v =>
      have hgv := closedGuard_cont g env x hg
      cases v with
      | false =>
        have ha : collect q b acc=some out := by simpa [collect,hg] using h
        rw [ib q acc out ha]
        simp [GExpr.contAt,hgv]
      | true =>
        have ha : collect q a acc=some out := by simpa [collect,hg] using h
        rw [ia q acc out ha]
        simp [GExpr.contAt,hgv]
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
              obtain ⟨hav,hbv⟩ := closedForm_eq av bv env hv
              obtain ⟨haz,hbz⟩ := closedForm_eq az bz env hz
              have hwindow := window_cont g env x hw
              by_cases hx : (l:ℝ)<x ∧ x<(r:ℝ)
              · simp [itemsValue,Item.valueAt,hx,GExpr.contAt,
                  hwindow,hav,hbv,formValue]
                exact scaleForm_value q value x
              · simp [itemsValue,Item.valueAt,hx,GExpr.contAt,hwindow,haz,hbz,hzero.1,hzero.2]
            · simp [collect,hg,hw,hv,hz,hzero] at h
  | min a b ia ib => simp [collect] at h
  | max a b ia ib => simp [collect] at h
  | sum l r a ia => simp [collect] at h
  | labels order a ia => simp [collect] at h
  | residue a => simp [collect] at h

private theorem readPacket_value (E : GExpr) (packet : Packet)
    (h : readPacket? E=some packet) (x : ℝ) : itemsValue packet.items x=E.cont x := by
  cases hc : collect 1 E [] with
  | none => simp [readPacket?,hc] at h
  | some items =>
    have hp : (⟨items,TailCompiler.scorePeriod E⟩:Packet)=packet := by
      simpa [readPacket?,hc] using h
    subst packet
    simpa [GExpr.cont,itemsValue] using collect_value E 1 [] items [] x hc

private theorem Item.head_value (i : Item) (x : ℝ) :
    (by classical exact if rootGuard i.head.guards x then formValue i.head.form x else 0)
      =i.valueAt x := by
  classical
  cases i with
  | affine f => simp [Item.head,Item.valueAt,rootGuard]
  | interval l r f =>
    have hg : rootGuard [⟨1,-l,true⟩,⟨-1,r,true⟩] x ↔ (l:ℝ)<x ∧ x<(r:ℝ) := by
      simp [rootGuard,RootAtom.holds]
    simp only [Item.head,Item.valueAt,hg]

private theorem packet_emission_ae (packet : Packet) (lo hi : ℚ) :
    (fun x => itemsValue packet.items x) =ᵐ[volume.restrict (Ioo (lo:ℝ) (hi:ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit lo hi (packet.items.map Item.head)) := by
  classical
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [GExpr.HeadCompile.emittedDensity_direct_ae (packet.items.map Item.head) lo hi]
    with x hx hwin
  rw [hx,List.map_map]
  unfold itemsValue
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [hwin,true_and,Function.comp_apply,Item.head_value]

end GExpr.SparseCompile
end CatalanCore.Uniform.Content.Generic.UR
