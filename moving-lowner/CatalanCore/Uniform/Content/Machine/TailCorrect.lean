module

public import CatalanCore.Uniform.Content.Machine.TailEmit
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityAETail
import all CatalanCore.Uniform.Content.Generic.UR.GuardedTermsTail

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open Filter MeasureTheory Set GuardedDensity

/-- An agreed tail is integrable by the physical continuum envelope and the reciprocal Jacobian. -/
private theorem tailIntegrableFromAE {E : GExpr} {X : ℚ} (h : E.WFCore X)
    (t : E.TailAE X) :
    IntegrableOn (guardedTailIntegrand t.start t.period
      (guardedTailEmit t.start t.period t.terms)) (Ioi (t.start : ℝ)) := by
  let U : ℝ := t.start
  let f := guardedTailIntegrand t.start t.period (guardedTailEmit t.start t.period t.terms)
  let F (x : ℝ) := (x⁻¹)^2 * f x⁻¹
  have hU : 0<U := Rat.cast_pos.mpr t.start_pos
  have hX : (0:ℝ)<(X:ℝ) := Rat.cast_pos.mpr h.window_pos
  have hstart : (X:ℝ)⁻¹≤U := by
    have hr : ((X⁻¹:ℚ):ℝ) ≤ (t.start:ℝ) :=
      Rat.cast_le.mpr (by simpa only [one_div] using t.start_ge)
    simpa only [Rat.cast_inv,U] using hr
  have huX : U⁻¹≤(X:ℝ) := (inv_le_comm₀ hU hX).mpr hstart
  have hme : Measurable f := guardedTailIntegrand_measurable _ _ _
  have hF : Measurable F :=
    (measurable_inv.pow_const (2:ℕ)).mul (hme.comp measurable_inv)
  have hphys : IntegrableOn F (Ioo 0 U⁻¹) := by
    refine Measure.integrableOn_of_bounded (μ := volume)
      (M := h.envelope.continuumBound) measure_Ioo_lt_top.ne
      hF.aestronglyMeasurable ?_
    filter_upwards [t.agrees,ae_restrict_mem (μ := volume) (measurableSet_Ioo :
      MeasurableSet (Ioo 0 U⁻¹))] with x hx hxmem
    have he : E.cont x=F x := by
      simpa only [guardedTailPhysicalDensity,indicator_of_mem hxmem,F,U,f] using hx
    rw [←he,Real.norm_eq_abs]
    exact h.envelope.continuum x hxmem.1 (hxmem.2.le.trans huX)
  have himg : (fun x : ℝ => x⁻¹) '' Ioi U = Ioo 0 U⁻¹ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨inv_pos.mpr (hU.trans hx),inv_strictAnti₀ hU hx⟩
    · rintro ⟨hy,hy'⟩
      exact ⟨y⁻¹,(lt_inv_comm₀ hU hy).mpr hy',inv_inv y⟩
  have hDeriv (x : ℝ) (hx : x∈Ioi U) :
      HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(x^2)⁻¹) (Ioi U) x :=
    (hasDerivAt_inv (hU.trans hx).ne').hasDerivWithinAt
  have hInj : InjOn (fun x : ℝ => x⁻¹) (Ioi U) := by
    intro x hx y hy hxy
    simpa using congrArg Inv.inv hxy
  have htransport := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hDeriv hInj F
  rw [himg] at htransport
  refine (htransport.mp hphys).congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu0 : 0<u := hU.trans hu
  change |-(u^2)⁻¹| • F u⁻¹ = f u
  rw [abs_neg,abs_of_pos (inv_pos.mpr (pow_pos hu0 2)),smul_eq_mul]
  dsimp only [F]
  rw [inv_inv]
  field_simp [hu0.ne']


namespace TailCompiler

abbrev Span.Mem (s : Span) (t : ℝ) : Prop := (s.lower:ℝ)<t ∧ t<(s.upper:ℝ)

private theorem insideOfContains {s w : Span} {t : ℝ}
    (h : s.contains w=true) (ht : w.Mem t) : s.Mem t := by
  simp only [Span.contains,decide_eq_true_eq] at h
  exact ⟨(Rat.cast_le.mpr h.1).trans_lt ht.1,ht.2.trans_le (Rat.cast_le.mpr h.2)⟩

private theorem traverseOrigin {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (h : traverse f xs = some ys) {b : β} (hb : b∈ys) :
    ∃ a∈xs, f a=some b := by
  induction xs generalizing ys with
  | nil =>
    simp only [traverse,Option.some.injEq] at h
    subst ys
    simp at hb
  | cons a as ih =>
    cases ha : f a with
    | none => simp [traverse,ha] at h
    | some c =>
      cases ht : traverse f as with
      | none => simp [traverse,ha,ht] at h
      | some cs =>
        have he : c::cs=ys := by simpa [traverse,ha,ht] using h
        subst ys
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨a,List.mem_cons_self,ha⟩
        · obtain ⟨d,hd,hf⟩ := ih ht hb
          exact ⟨d,List.mem_cons_of_mem _ hd,hf⟩

private theorem refineOrigin {α β : Type} (f : Span → α → Option (Series β))
    {xs : Series α} {ys : Series β} (h : refinePieces f xs=some ys)
    {y : Piece β} (hy : y∈ys) {t : ℝ} (ht : y.span.Mem t) :
    ∃ x∈xs, ∃ zs, f x.span x.value=some zs ∧ y∈zs ∧ x.span.Mem t := by
  let check := fun x : Piece α => do
    let zs ← f x.span x.value
    if zs.all (fun z => x.span.contains z.span) then some zs else none
  change (traverse check xs).map List.flatten=some ys at h
  cases hh : traverse check xs with
  | none => simp [hh] at h
  | some lists =>
    have he : lists.flatten=ys := by simpa [hh] using h
    subst ys
    obtain ⟨zs,hzs,hy⟩ := List.mem_flatten.mp hy
    obtain ⟨x,hx,hcheck⟩ := traverseOrigin check hh hzs
    cases hf : f x.span x.value with
    | none => simp [check,hf] at hcheck
    | some ws =>
      change (do
        let ys ← f x.span x.value
        if (ys.all fun z => x.span.contains z.span)=true then some ys else none) = some zs at hcheck
      rw [hf] at hcheck
      change (if (ws.all fun z => x.span.contains z.span)=true then some ws else none) =
        some zs at hcheck
      by_cases hc : (ws.all fun z => x.span.contains z.span)=true
      · have he : ws=zs := Option.some.inj (by rwa [ite_eq_left hc] at hcheck)
        subst zs
        have hm := List.all_eq_true.mp hc y hy
        exact ⟨x,hx,ws,hf,hy,insideOfContains hm ht⟩
      · rw [ite_eq_right hc] at hcheck
        contradiction

private theorem mergeRowRemainder {α β : Type} (x : Piece α) (ys : Series β) :
    ∀ y∈(overlayRow x ys).2, y∈ys := by
  induction ys with
  | nil => simp [overlayRow]
  | cons b bs ih =>
    intro y hy
    unfold overlayRow at hy
    split at hy
    · exact List.mem_cons_of_mem _ (ih y hy)
    · split at hy
      · exact hy
      · dsimp only at hy
        split at hy
        · exact hy
        · split at hy
          · exact List.mem_cons_of_mem _ hy
          · exact List.mem_cons_of_mem _ (ih y hy)

private theorem mergeRowOrigin {α β : Type} (x : Piece α) (ys : Series β)
    {p : Piece (α × β)} (hp : p∈(overlayRow x ys).1) :
    ∃ y∈ys, p.span=⟨max x.span.lower y.span.lower,min x.span.upper y.span.upper⟩ ∧
      p.value=(x.value,y.value) := by
  induction ys with
  | nil => simp [overlayRow] at hp
  | cons y ys ih =>
    unfold overlayRow at hp
    split at hp
    · obtain ⟨b,hb,he,hv⟩ := ih hp
      exact ⟨b,List.mem_cons_of_mem _ hb,he,hv⟩
    · split at hp
      · simp at hp
      · dsimp only at hp
        split at hp
        · obtain rfl := List.mem_singleton.mp hp
          exact ⟨y,List.mem_cons_self,rfl,rfl⟩
        · split at hp
          · obtain rfl := List.mem_singleton.mp hp
            exact ⟨y,List.mem_cons_self,rfl,rfl⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨y,List.mem_cons_self,rfl,rfl⟩
            · obtain ⟨b,hb,he,hv⟩ := ih hp
              exact ⟨b,List.mem_cons_of_mem _ hb,he,hv⟩

private theorem overlayOrigin {α β : Type} (xs : Series α) (ys : Series β) {p : Piece (α × β)}
    (hp : p∈overlay xs ys) {t : ℝ} (ht : p.span.Mem t) :
    ∃ x∈xs, ∃ y∈ys, x.span.Mem t ∧ y.span.Mem t ∧ p.value=(x.value,y.value) := by
  induction xs generalizing ys with
  | nil => simp [overlay] at hp
  | cons x xs ih =>
    change p∈(overlayRow x ys).1++overlay xs (overlayRow x ys).2 at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨y,hy,hp,hv⟩ := mergeRowOrigin x ys hp
      rw [hp] at ht
      refine ⟨x,List.mem_cons_self,y,hy,⟨?_,?_⟩,⟨?_,?_⟩,hv⟩
      · exact (Rat.cast_le.mpr (le_max_left _ _)).trans_lt ht.1
      · exact ht.2.trans_le (Rat.cast_le.mpr (min_le_left _ _))
      · exact (Rat.cast_le.mpr (le_max_right _ _)).trans_lt ht.1
      · exact ht.2.trans_le (Rat.cast_le.mpr (min_le_right _ _))
    · obtain ⟨a,ha,b,hb,haM,hbM,h⟩ := ih _ hp
      exact ⟨a,List.mem_cons_of_mem _ ha,b,mergeRowRemainder x ys b hb,haM,hbM,h⟩

private theorem singletonOrigin {α : Type} {s : Span} {a : α} {p : Piece α}
    (hp : p∈onePiece s a) : p=⟨s,a⟩ := List.mem_singleton.mp hp

def Poly.val (a : Poly) (n : ℤ) : ℝ := (a.c:ℝ)+(a.l:ℝ)*(n:ℝ)+(a.q:ℝ)*(n:ℝ)^2

def EnvVal (p : List Poly) (e : List ℤ) (n : ℤ) : Prop :=
  List.Forall₂ (fun (a : Poly) (i : ℤ) => a.val n=(i:ℝ)) p e

private theorem polyConstVal (c : ℚ) (n : ℤ) : (Poly.const c).val n=(c:ℝ) := by
  simp [Poly.const,Poly.val]

private theorem polyZeroVal (n : ℤ) : Poly.zero.val n=0 := by simpa [Poly.zero,Poly.const] using polyConstVal 0 n

private theorem polyAddVal (a b : Poly) (n : ℤ) :
    (a.add b).val n=a.val n+b.val n := by
  unfold Poly.add Poly.val
  push_cast
  ring

private theorem polyScaleVal (c : ℚ) (a : Poly) (n : ℤ) :
    (a.scale c).val n=(c:ℝ)*a.val n := by
  unfold Poly.scale Poly.val
  push_cast
  ring

private theorem polySubVal (a b : Poly) (n : ℤ) :
    (a.sub b).val n=a.val n-b.val n := by
  simp only [Poly.sub,polyAddVal,polyScaleVal,Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg]

private theorem polyMulVal (a b p : Poly) {n : ℤ} (h : a.mul b=some p) :
    p.val n=a.val n*b.val n := by
  unfold Poly.mul at h
  split at h
  · rename_i hdegree
    injection h with hh
    subst p
    have h₃ : (a.l:ℝ)*(b.q:ℝ)+(a.q:ℝ)*(b.l:ℝ)=0 := by exact_mod_cast hdegree.1
    have h₄ : (a.q:ℝ)*(b.q:ℝ)=0 := by exact_mod_cast hdegree.2
    unfold Poly.val
    push_cast
    linear_combination - h₃*(n:ℝ)^3 - h₄*(n:ℝ)^4
  · cases h

private theorem envGetVal {ps : List Poly} {es : List ℤ} {n : ℤ}
    (h : EnvVal ps es n) (i : ℕ) :
    (ps[i]?.getD Poly.zero).val n=((es[i]?.getD 0 : ℤ):ℝ) := by
  unfold EnvVal at h
  induction h generalizing i with
  | nil => simp [polyZeroVal]
  | cons h _ ih =>
    cases i with
    | zero => simpa using h
    | succ i => simpa using ih i

private theorem indexPolySound (a : ICoeff) {ps : List Poly} {p : Poly}
    (h : indexPoly ps a=some p) {es : List ℤ} {n : ℤ} (he : EnvVal ps es n) :
    p.val n=(a.eval es:ℝ) := by
  induction a generalizing p with
  | constant z =>
    simp only [indexPoly,Option.some.injEq] at h
    rw [←h,polyConstVal,Rat.cast_intCast,ICoeff.eval]
  | index i =>
    simp only [indexPoly,Option.some.injEq] at h
    rw [←h]
    exact envGetVal he i
  | add a b ih₁ ih₂ =>
    cases ha : indexPoly ps a with
    | none => simp [indexPoly,ha] at h
    | some pa =>
      cases hb : indexPoly ps b with
      | none => simp [indexPoly,ha,hb] at h
      | some pb =>
        have hh : pa.add pb=p := by simpa [indexPoly,ha,hb] using h
        rw [←hh,polyAddVal,ih₁ ha,ih₂ hb,ICoeff.eval,Int.cast_add]
  | mul a b ih₁ ih₂ =>
    cases ha : indexPoly ps a with
    | none => simp [indexPoly,ha] at h
    | some pa =>
      cases hb : indexPoly ps b with
      | none => simp [indexPoly,ha,hb] at h
      | some pb =>
        have hm : pa.mul pb=some p := by simpa [indexPoly,ha,hb] using h
        rw [polyMulVal _ _ _ hm,ih₁ ha,ih₂ hb,ICoeff.eval,Int.cast_mul]

private theorem coeffPolySound (a : Coeff) {ps : List Poly} {p : Poly}
    (h : coeffPoly ps a=some p) {es : List ℤ} {n : ℤ} (he : EnvVal ps es n) :
    p.val n=(a.eval es:ℝ) := by
  cases ha : indexPoly ps a.index with
  | none => simp [coeffPoly,ha] at h
  | some q =>
    have hp : q.scale a.factor=p := by simpa [coeffPoly,ha] using h
    rw [←hp,polyScaleVal,indexPolySound _ ha he,Coeff.eval,Rat.cast_mul,Rat.cast_intCast]

private theorem readIntSound {q : ℚ} {a : ℤ} (h : readInt q=some a) : q=(a:ℚ) := by
  unfold readInt at h
  split at h
  · rename_i hq
    injection h with ha
    rw [←ha]
    exact hq
  · cases h

private theorem readShiftSound {a : Poly} {b d : ℤ} {n : ℤ}
    (h : a.readShift=some (b,d)) :
    a.val n=((b+d*n:ℤ):ℝ) := by
  by_cases hz : a.q=0
  · cases hb : readInt a.c with
    | none => simp [Poly.readShift,hz,hb] at h
    | some b' =>
      cases hd : readInt a.l with
      | none => simp [Poly.readShift,hz,hb,hd] at h
      | some d' =>
        have hh : (b',d')=(b,d) := by simpa [Poly.readShift,hz,hb,hd] using h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
        simp only [Poly.val,readIntSound hb,readIntSound hd,hz,Rat.cast_intCast,
          Rat.cast_zero,zero_mul,add_zero,Int.cast_add,Int.cast_mul]
  · simp [Poly.readShift,hz] at h


private noncomputable def PhaseAffine.val (a : PhaseAffine) (t : ℝ) : ℝ :=
  a.intercept+a.slope*t

private theorem affineNonneg (a : PhaseAffine) {s : Span} {t : ℝ} (ht : s.Mem t)
    (h : a.nonnegOver s=true) : 0≤a.val t := by
  simp only [PhaseAffine.nonnegOver,decide_eq_true_eq] at h
  have h₁ : 0≤a.val (s.lower:ℝ) := by
    simpa only [PhaseAffine.val,PhaseAffine.atQ,Rat.cast_add,Rat.cast_mul] using
      (Rat.cast_nonneg.mpr h.1 : (0:ℝ)≤(a.atQ s.lower:ℝ))
  have h₂ : 0≤a.val (s.upper:ℝ) := by
    simpa only [PhaseAffine.val,PhaseAffine.atQ,Rat.cast_add,Rat.cast_mul] using
      (Rat.cast_nonneg.mpr h.2 : (0:ℝ)≤(a.atQ s.upper:ℝ))
  have hp : 0<(s.upper:ℝ)-(s.lower:ℝ) := sub_pos.mpr (ht.1.trans ht.2)
  have he : ((s.upper:ℝ)-(s.lower:ℝ))*a.val t =
      ((s.upper:ℝ)-t)*a.val (s.lower:ℝ)+(t-(s.lower:ℝ))*a.val (s.upper:ℝ) := by
    unfold PhaseAffine.val
    ring
  exact nonneg_of_mul_nonneg_right
    (he ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) h₁)
      (mul_nonneg (sub_nonneg.mpr ht.1.le) h₂)) hp

private theorem affinePos (a : PhaseAffine) {s : Span} {t : ℝ} (ht : s.Mem t)
    (h : a.posInside s=true) : 0<a.val t := by
  simp only [PhaseAffine.posInside,PhaseAffine.nonnegOver,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ : 0≤a.val (s.lower:ℝ) := by
    simpa only [PhaseAffine.val,PhaseAffine.atQ,Rat.cast_add,Rat.cast_mul] using
      (Rat.cast_nonneg.mpr h.1.1 : (0:ℝ)≤(a.atQ s.lower:ℝ))
  have h₂ : 0≤a.val (s.upper:ℝ) := by
    simpa only [PhaseAffine.val,PhaseAffine.atQ,Rat.cast_add,Rat.cast_mul] using
      (Rat.cast_nonneg.mpr h.1.2 : (0:ℝ)≤(a.atQ s.upper:ℝ))
  have hp : 0<(s.upper:ℝ)-(s.lower:ℝ) := sub_pos.mpr (ht.1.trans ht.2)
  have he : ((s.upper:ℝ)-(s.lower:ℝ))*a.val t =
      ((s.upper:ℝ)-t)*a.val (s.lower:ℝ)+(t-(s.lower:ℝ))*a.val (s.upper:ℝ) := by
    unfold PhaseAffine.val
    ring
  have hpos : 0<((s.upper:ℝ)-(s.lower:ℝ))*a.val t := by
    rw [he]
    rcases h.2 with h | h
    · have h' : 0<a.val (s.lower:ℝ) := by
        simpa only [PhaseAffine.val,PhaseAffine.atQ,Rat.cast_add,Rat.cast_mul] using
          (Rat.cast_pos.mpr h : (0:ℝ)<(a.atQ s.lower:ℝ))
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) h')
        (mul_nonneg (sub_nonneg.mpr ht.1.le) h₂)
    · have h' : 0<a.val (s.upper:ℝ) := by
        simpa only [PhaseAffine.val,PhaseAffine.atQ,Rat.cast_add,Rat.cast_mul] using
          (Rat.cast_pos.mpr h : (0:ℝ)<(a.atQ s.upper:ℝ))
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) h₁)
        (mul_pos (sub_pos.mpr ht.1) h')
  exact pos_of_mul_pos_right hpos hp.le

private def PhaseAffine.flip (a : PhaseAffine) : PhaseAffine := ⟨-a.intercept,-a.slope⟩

private theorem flipQ (a : PhaseAffine) (t : ℚ) : a.flip.atQ t = -a.atQ t := by
  unfold PhaseAffine.flip PhaseAffine.atQ
  ring

private theorem flipVal (a : PhaseAffine) (t : ℝ) : a.flip.val t = -a.val t := by
  unfold PhaseAffine.flip PhaseAffine.val
  push_cast
  ring

private theorem affineNonpos (a : PhaseAffine) {s : Span} {t : ℝ} (ht : s.Mem t)
    (h : a.nonposOver s=true) : a.val t≤0 := by
  have hf : a.flip.nonnegOver s=true := by
    simpa only [PhaseAffine.nonnegOver,PhaseAffine.nonposOver,decide_eq_true_eq,
      flipQ,neg_nonneg] using h
  simpa only [flipVal,neg_nonneg] using affineNonneg a.flip ht hf

private theorem affineNeg (a : PhaseAffine) {s : Span} {t : ℝ} (ht : s.Mem t)
    (h : a.negInside s=true) : a.val t<0 := by
  have hf : a.flip.posInside s=true := by
    simpa only [PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.nonnegOver,
      PhaseAffine.nonposOver,Bool.and_eq_true,decide_eq_true_eq,flipQ,neg_nonneg,neg_pos] using h
  simpa only [flipVal,neg_pos] using affinePos a.flip ht hf

private noncomputable def PhaseSigns.val (a : PhaseSigns) (n : ℤ) (t : ℝ) : ℝ :=
  a.constant.val t + (a.linear.val t*(n:ℝ)+a.quadratic.val t*(n:ℝ)^2+
    a.cubic.val t*(n:ℝ)^3)

private def orderedSign (strict : Bool) (x : ℝ) : Prop :=
  if strict then 0<x else 0≤x

private theorem phaseDecisionSound (a : PhaseSigns) {s : Span} {strict v : Bool}
    (h : a.decision s strict=some v) {n : ℤ} (hn : 0≤n) {t : ℝ} (ht : s.Mem t) :
    v=true ↔ orderedSign strict (a.val n t) := by
  have hn' : (0:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have m₀ : a.constant ∈ a.rows := by simp [PhaseSigns.rows]
  have m₁ : a.linear ∈ a.rows := by simp [PhaseSigns.rows]
  have m₂ : a.quadratic ∈ a.rows := by simp [PhaseSigns.rows]
  have m₃ : a.cubic ∈ a.rows := by simp [PhaseSigns.rows]
  unfold PhaseSigns.decision at h
  split at h
  · rename_i hp
    injection h with hv
    subst v
    obtain ⟨hall,hstrict⟩ := Bool.and_eq_true_iff.mp hp
    have hh (b : PhaseAffine) (hb : b∈a.rows) := affineNonneg b ht (List.all_eq_true.mp hall b hb)
    have hsum : 0≤a.linear.val t*(n:ℝ)+a.quadratic.val t*(n:ℝ)^2+
        a.cubic.val t*(n:ℝ)^3 := by
      exact add_nonneg (add_nonneg (mul_nonneg (hh _ m₁) hn')
        (mul_nonneg (hh _ m₂) (pow_nonneg hn' _))) (mul_nonneg (hh _ m₃) (pow_nonneg hn' _))
    cases strict
    · simp only [true_iff,orderedSign,Bool.false_eq_true,ite_false,PhaseSigns.val]
      exact add_nonneg (hh _ m₀) hsum
    · have hs : a.constant.posInside s=true := by simpa using hstrict
      simp only [true_iff,orderedSign,ite_true,PhaseSigns.val]
      exact add_pos_of_pos_of_nonneg (affinePos _ ht hs) hsum
  · split at h
    · rename_i hp
      injection h with hv
      subst v
      obtain ⟨hall,hstrict⟩ := Bool.and_eq_true_iff.mp hp
      have hh (b : PhaseAffine) (hb : b∈a.rows) := affineNonpos b ht (List.all_eq_true.mp hall b hb)
      have hsum : a.linear.val t*(n:ℝ)+a.quadratic.val t*(n:ℝ)^2+
          a.cubic.val t*(n:ℝ)^3≤0 := by
        exact add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (hh _ m₁) hn')
          (mul_nonpos_of_nonpos_of_nonneg (hh _ m₂) (pow_nonneg hn' _)))
          (mul_nonpos_of_nonpos_of_nonneg (hh _ m₃) (pow_nonneg hn' _))
      cases strict
      · have hs : a.constant.negInside s=true := by simpa using hstrict
        simp only [Bool.false_eq_true,false_iff,orderedSign,ite_false,PhaseSigns.val,not_le]
        exact add_neg_of_neg_of_nonpos (affineNeg _ ht hs) hsum
      · simp only [Bool.false_eq_true,false_iff,orderedSign,ite_true,PhaseSigns.val,not_lt]
        exact add_nonpos (hh _ m₀) hsum
    · cases h

private theorem phaseDecisionsSound (a : PhaseSigns) {s : Span} {strict : Bool}
    {ys : Series Bool} (h : a.decisions s strict=some ys) {y : Piece Bool} (hy : y∈ys)
    {n : ℤ} (hn : 0≤n) {t : ℝ} (ht : y.span.Mem t) :
    y.value=true ↔ orderedSign strict (a.val n t) := by
  unfold PhaseSigns.decisions at h
  obtain ⟨w,_,hw⟩ := traverseOrigin _ h hy
  cases hd : a.decision w strict with
  | none => simp [hd] at hw
  | some b =>
    have he : (⟨w,b⟩ : Piece Bool)=y := by simpa [hd] using hw
    subst y
    exact phaseDecisionSound a hd hn ht

noncomputable def Score.val (a : Score) (P : ℚ) (n : ℤ) (t : ℝ) : ℝ :=
  a.a.val n + a.b.val n / ((P:ℝ)*(n:ℝ)+t)

private theorem scoreAddVal (a b : Score) (P : ℚ) (n : ℤ) (t : ℝ) :
    (a.add b).val P n t=a.val P n t+b.val P n t := by
  simp only [Score.val,Score.add,polyAddVal,add_div]
  ring

private theorem scoreScaleVal (c : ℚ) (a : Score) (P : ℚ) (n : ℤ) (t : ℝ) :
    (a.scale c).val P n t=(c:ℝ)*a.val P n t := by
  simp only [Score.val,Score.scale,polyScaleVal,mul_add,mul_div_assoc]

private theorem scoreSubVal (a b : Score) (P : ℚ) (n : ℤ) (t : ℝ) :
    (a.sub b).val P n t=a.val P n t-b.val P n t := by
  simp only [Score.sub,scoreAddVal,scoreScaleVal,Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg]

private theorem scoreIndexScaleVal (c : Poly) (a b : Score) (P : ℚ) (n : ℤ) (t : ℝ)
    (h : Score.indexScale c a=some b) :
    b.val P n t=c.val n*a.val P n t := by
  cases h₁ : c.mul a.a with
  | none => simp [Score.indexScale,h₁] at h
  | some p =>
    cases h₂ : c.mul a.b with
    | none => simp [Score.indexScale,h₁,h₂] at h
    | some q =>
      have he : (⟨p,q⟩ : Score)=b := by simpa [Score.indexScale,h₁,h₂] using h
      subst b
      simp only [Score.val,polyMulVal _ _ _ h₁,polyMulVal _ _ _ h₂,mul_add,mul_div_assoc]

private theorem scoreSignVal (a : Score) (P : ℚ) (n : ℤ) (t : ℝ)
    (hu : (P:ℝ)*(n:ℝ)+t≠0) :
    (a.signs P).val n t=((P:ℝ)*(n:ℝ)+t)*a.val P n t := by
  unfold Score.signs PhaseSigns.val PhaseAffine.val Score.val Poly.val
  push_cast
  field_simp [hu]
  ring

private theorem intSignVal (a : Poly) (n : ℤ) (t : ℝ) :
    (polySigns a).val n t=a.val n := by
  simp [polySigns,PhaseSigns.val,PhaseAffine.val,Poly.val,add_assoc]

private theorem signMulPos {x y : ℝ} (hy : 0<y) (strict : Bool) :
    orderedSign strict (y*x) ↔ orderedSign strict x := by
  cases strict
  · exact mul_nonneg_iff_of_pos_left hy
  · exact mul_pos_iff_of_pos_left hy


private theorem floorDataSound (a : Affine) {P : ℚ} {ps : List Poly}
    {b c : ℚ} {d : ℤ} (h : floorData P ps a=some (b,c,d)) {es : List ℤ} {n : ℤ}
    (he : EnvVal ps es n) (t : ℝ) :
    a.cont es (((P:ℝ)*(n:ℝ)+t)⁻¹) = (b:ℝ)+(c:ℝ)*t+((d*n:ℤ):ℝ) := by
  unfold floorData at h
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hb : p.q≠0 ∨ !q.isConstant
  · rw [ite_eq_left hb] at h
    contradiction
  · rw [ite_eq_right hb] at h
    push Not at hb
    have hqz : q.l=0 ∧ q.q=0 := by
      have hh : q.isConstant=true := by simpa using hb.2
      simpa only [Poly.isConstant,Bool.and_eq_true,beq_iff_eq] using hh
    have hpi := coeffPolySound a.intercept hp he
    have hqi := coeffPolySound a.slope hq he
    cases hc : a.coord with
    | reciprocal =>
      simp only [hc] at h
      obtain ⟨di,hdi,hout⟩ := Option.bind_eq_some_iff.mp h
      have hw : (p.c,q.c,di)=(b,c,d) := Option.some.inj hout
      cases hw
      have hstep : (p.l:ℝ)+(P:ℝ)*(q.c:ℝ)=(d:ℝ) := by
        exact_mod_cast readIntSound hdi
      unfold Affine.cont
      simp only [hc,inv_inv,←hpi,←hqi,Poly.val,hb.1,hqz.1,hqz.2,
        Rat.cast_zero,zero_mul,add_zero,Int.cast_mul]
      rw [←hstep]
      ring
    | physical =>
      simp only [hc] at h
      split at h
      · rename_i hzero
        obtain ⟨di,hdi,hout⟩ := Option.bind_eq_some_iff.mp h
        have hw : (p.c,(0:ℚ),di)=(b,c,d) := Option.some.inj hout
        cases hw
        unfold Affine.cont
        simp only [hc,←hpi,←hqi,Poly.val,hb.1,hqz.1,hqz.2,hzero,readIntSound hdi,
          Rat.cast_zero,zero_mul,add_zero,Rat.cast_intCast,Int.cast_mul]
      · cases h

private theorem inFloorPiece {s : Span} {a b : ℚ} {d k : ℤ} {p : Piece Poly}
    (hb : b≠0) (h : floorPiece s a b d k=some p) {t : ℝ} (ht : p.span.Mem t) :
    p.value=⟨k,d,0⟩ ∧ ⌊(a:ℝ)+(b:ℝ)*t⌋=k := by
  let x := ((k:ℚ)-a)/b
  let y := ((k:ℚ)+1-a)/b
  unfold floorPiece at h
  dsimp only at h
  split at h
  · injection h with he
    subst p
    refine ⟨rfl,Int.floor_eq_iff.mpr ?_⟩
    have hl : ((min x y:ℚ):ℝ)<t := (Rat.cast_le.mpr (le_max_right s.lower (min x y))).trans_lt ht.1
    have hr : t<((max x y:ℚ):ℝ) := ht.2.trans_le (Rat.cast_le.mpr (min_le_right s.upper (max x y)))
    rcases lt_or_gt_of_ne hb with hn | hp
    · have hxy : y<x := by
        change ((k:ℚ)+1-a)/b<((k:ℚ)-a)/b
        apply div_lt_div_of_neg_of_lt hn
        linarith
      rw [min_eq_right hxy.le] at hl
      rw [max_eq_left hxy.le] at hr
      have hb' : (b:ℝ)<0 := by exact_mod_cast hn
      simp only [x,y,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_intCast] at hl hr
      have h₁ := (lt_div_iff_of_neg hb').mp hr
      have h₂ := (div_lt_iff_of_neg hb').mp hl
      constructor <;> nlinarith only [h₁,h₂]
    · have hxy : x<y := by
        change ((k:ℚ)-a)/b<((k:ℚ)+1-a)/b
        apply div_lt_div_of_pos_right _ hp
        linarith
      rw [min_eq_left hxy.le] at hl
      rw [max_eq_right hxy.le] at hr
      have hb' : 0<(b:ℝ) := Rat.cast_pos.mpr hp
      simp only [x,y,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_intCast] at hl hr
      have h₁ := (div_lt_iff₀ hb').mp hl
      have h₂ := (lt_div_iff₀ hb').mp hr
      constructor <;> nlinarith only [h₁,h₂]
  · cases h

private theorem floorSeriesShape (s : Span) (a b : ℚ) (d : ℤ) {p : Piece Poly}
    (h : p∈floorSeries s a b d) {t : ℝ} (ht : p.span.Mem t) :
    p.value=⟨(⌊(a:ℝ)+(b:ℝ)*t⌋:ℤ),d,0⟩ := by
  by_cases hb : b=0
  · have hh : p=⟨s,⟨⌊a⌋,d,0⟩⟩ := by
      exact singletonOrigin (by simpa [floorSeries,hb] using h)
    subst p
    simp [hb,Rat.floor_cast]
  · unfold floorSeries at h
    simp only [ite_eq_right hb] at h
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp h
    obtain ⟨hp,hf⟩ := inFloorPiece hb hk ht
    rwa [hf]

private theorem floorSeriesVal (s : Span) (a b : ℚ) (d : ℤ) {p : Piece Poly}
    (h : p∈floorSeries s a b d) {t : ℝ} (ht : p.span.Mem t) (n : ℤ) :
    p.value.val n = ((⌊(a:ℝ)+(b:ℝ)*t+((d*n:ℤ):ℝ)⌋:ℤ):ℝ) := by
  rw [floorSeriesShape s a b d h ht,Int.floor_add_intCast]
  simp only [Poly.val,Rat.cast_intCast,Rat.cast_zero,zero_mul,add_zero,
    Int.cast_add,Int.cast_mul]

private theorem modPolySound {m : ℕ} {a b : Poly} (h : modPoly m a=some b)
    {n d : ℤ} (ha : a.val n=(d:ℝ)) : b.val n=((d%(m:ℤ):ℤ):ℝ) := by
  by_cases hm : m=0
  · subst m
    have h' : a=b := by simpa [modPoly] using h
    rw [←h']
    simp [ha]
  · simp only [modPoly,ite_eq_right hm] at h
    obtain ⟨⟨c,v⟩,hc,hstep⟩ := Option.bind_eq_some_iff.mp h
    split at hstep
    · rename_i hzero
      have he : Poly.const ((c%(m:ℤ):ℤ):ℚ)=b := Option.some.inj hstep
      have hd : d=c+v*n := Int.cast_injective (ha.symm.trans (readShiftSound hc))
      rw [←he,polyConstVal,Rat.cast_intCast,hd,Int.add_emod,Int.mul_emod,hzero]
      simp
    · cases hstep

private theorem intSeriesSound (a : IExpr) {P : ℚ} {ps : List Poly} {s : Span}
    {xs : Series Poly} (h : integerSeries P ps s a=some xs) {x : Piece Poly} (hx : x∈xs)
    {es : List ℤ} {n : ℤ} (he : EnvVal ps es n) {t : ℝ} (ht : x.span.Mem t) :
    x.value.val n = (a.cont es (((P:ℝ)*(n:ℝ)+t)⁻¹):ℝ) := by
  induction a generalizing xs x with
  | coefficient a =>
    unfold integerSeries at h
    obtain ⟨p,hp,hx'⟩ := Option.map_eq_some_iff.mp h
    subst xs
    obtain rfl := singletonOrigin hx
    exact indexPolySound _ hp he
  | floor a =>
    unfold integerSeries at h
    obtain ⟨⟨b,c,d⟩,hf,hxs⟩ := Option.bind_eq_some_iff.mp h
    have hxs' := Option.some.inj hxs
    subst xs
    rw [IExpr.cont,floorDataSound a hf he t]
    exact floorSeriesVal s b c d hx ht n
  | add a b ih₁ ih₂ =>
    unfold integerSeries at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    have he' := Option.some.inj h
    subst xs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,r,hr,hlM,hrM,hp'⟩ := overlayOrigin ys zs hp ht
    change (p.value.1.add p.value.2).val n=_
    rw [hp',polyAddVal,ih₁ ha hl hlM,ih₂ hb hr hrM,IExpr.cont,Int.cast_add]
  | neg a ih =>
    unfold integerSeries at h
    obtain ⟨ys,ha,h⟩ := Option.map_eq_some_iff.mp h
    subst xs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    change (p.value.scale (-1)).val n=_
    rw [polyScaleVal,ih ha hp ht,IExpr.cont,Int.cast_neg]
    norm_num
  | mul a b ih₁ ih₂ =>
    unfold integerSeries at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rs,hsel,hr,ht'⟩ := refineOrigin _ h hx ht
    obtain ⟨l,hl,r,hr',hlM,hrM,hp'⟩ := overlayOrigin ys zs hw ht'
    rcases w with ⟨wSpan,⟨v₁,v₂⟩⟩
    dsimp only at hsel hp'
    obtain ⟨p,hp,hs⟩ := Option.map_eq_some_iff.mp hsel
    subst rs
    obtain rfl := singletonOrigin hr
    rw [polyMulVal _ _ _ hp]
    rw [show v₁=l.value from congrArg Prod.fst hp',show v₂=r.value from congrArg Prod.snd hp',
      ih₁ ha hl hlM,ih₂ hb hr' hrM,IExpr.cont,Int.cast_mul]
  | mod a m ih =>
    unfold integerSeries at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rs,hsel,hr,ht'⟩ := refineOrigin _ h hx ht
    obtain ⟨p,hp,hs⟩ := Option.map_eq_some_iff.mp hsel
    subst rs
    obtain rfl := singletonOrigin hr
    exact modPolySound hp (ih ha hw ht')


private theorem affineGuardSound (a : Affine) {ps : List Poly} {z : Score}
    (h : guardScore ps a=some z) {es : List ℤ} {n : ℤ} (he : EnvVal ps es n)
    (P : ℚ) (t : ℝ) (hu : 0<(P:ℝ)*(n:ℝ)+t) (strict : Bool) :
    orderedSign strict (z.val P n t) ↔
      (.affine a strict : Guard).cont es (((P:ℝ)*(n:ℝ)+t)⁻¹) := by
  unfold guardScore at h
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
  have hpi := coeffPolySound _ hp he
  have hqi := coeffPolySound _ hq he
  cases ha : a.coord with
  | physical =>
    have hz : (⟨p,q⟩:Score)=z := Option.some.inj (by simpa only [ha,Option.pure_def] using h)
    subst z
    simp only [Guard.cont,orderedSign,Score.val,Affine.cont,ha,hpi,hqi,div_eq_mul_inv]
  | reciprocal =>
    have hz : (⟨q,p⟩:Score)=z := Option.some.inj (by simpa only [ha,Option.pure_def] using h)
    subst z
    rw [←signMulPos hu strict]
    have hv : ((P:ℝ)*(n:ℝ)+t)*(Score.val ⟨q,p⟩ P n t) =
        a.cont es (((P:ℝ)*(n:ℝ)+t)⁻¹) := by
      simp only [Score.val,Affine.cont,ha,inv_inv,hpi,hqi]
      field_simp [hu.ne']
      ring
    rw [hv]
    rfl

private theorem guardSeriesSound (g : Guard) {P : ℚ} {ps : List Poly} {s : Span}
    {xs : Series Bool} (h : guardSeries P ps s g=some xs) {x : Piece Bool} (hx : x∈xs)
    {es : List ℤ} {n : ℤ} (he : EnvVal ps es n) (hn : 0≤n) {t : ℝ} (ht : x.span.Mem t)
    (hu : 0<(P:ℝ)*(n:ℝ)+t) :
    x.value=true ↔ g.cont es (((P:ℝ)*(n:ℝ)+t)⁻¹) := by
  induction g generalizing xs x with
  | affine a strict =>
    unfold guardSeries at h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    have ht' := phaseDecisionsSound _ h hx hn ht
    rw [scoreSignVal _ _ _ _ hu.ne',signMulPos hu] at ht'
    exact ht'.trans (affineGuardSound a hz he P t hu strict)
  | integer a b strict =>
    unfold guardSeries at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rs,hd,hx,hwM⟩ := refineOrigin _ h hx ht
    obtain ⟨l,hl,r,hr,hlM,hrM,hpair⟩ := overlayOrigin ys zs hw hwM
    rcases w with ⟨wSpan,⟨p,q⟩⟩
    dsimp only at hd hpair
    have hpos := phaseDecisionsSound _ hd hx hn ht
    rw [intSignVal,polySubVal,
      show p=l.value from congrArg Prod.fst hpair,
      show q=r.value from congrArg Prod.snd hpair,
      intSeriesSound a ha hl he hlM,intSeriesSound b hb hr he hrM] at hpos
    rw [hpos,Guard.cont,orderedSign]
    cases strict <;> simp only [Bool.false_eq_true,ite_false,ite_true,sub_nonneg,sub_pos,
      Int.cast_le,Int.cast_lt]
  | and a b ih₁ ih₂ =>
    unfold guardSeries at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    have hxs := Option.some.inj h
    subst xs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,r,hr,hlM,hrM,hpair⟩ := overlayOrigin ys zs hw ht
    change (w.value.1 && w.value.2)=true ↔ _
    rw [hpair,Bool.and_eq_true_iff,ih₁ ha hl hlM,ih₂ hb hr hrM,Guard.cont]
  | or a b ih₁ ih₂ =>
    unfold guardSeries at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    have hxs := Option.some.inj h
    subst xs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,r,hr,hlM,hrM,hpair⟩ := overlayOrigin ys zs hw ht
    change (w.value.1 || w.value.2)=true ↔ _
    rw [hpair,Bool.or_eq_true_iff,ih₁ ha hl hlM,ih₂ hb hr hrM,Guard.cont]
  | not a ih =>
    unfold guardSeries at h
    obtain ⟨ys,ha,hxs⟩ := Option.map_eq_some_iff.mp h
    subst xs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    change (!w.value)=true ↔ _
    have hi := ih ha hw ht
    rw [Guard.cont,←hi]
    cases w.value <;> simp

private theorem sumSeriesSound {α : Type} (s : Span) (f : α → Option (Series Score))
    (P : ℚ) (n : ℤ) (t : ℝ) (data : List α) (v : α→ℝ)
    (hs : ∀ a∈data, ∀ ys, f a=some ys → ∀ y∈ys, y.span.Mem t → y.value.val P n t=v a)
    {xs : Series Score} (hx : sumSeries s f data=some xs)
    {x : Piece Score} (hm : x∈xs) (ht : x.span.Mem t) :
    x.value.val P n t=(data.map v).sum := by
  induction data generalizing xs x with
  | nil =>
    have hxs : onePiece s Score.zero=xs := Option.some.inj hx
    subst xs
    obtain rfl := singletonOrigin hm
    simp [Score.zero,Score.val,polyZeroVal]
  | cons a as ih =>
    unfold sumSeries at hx
    obtain ⟨ys,ha,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨zs,hz,hx⟩ := Option.bind_eq_some_iff.mp hx
    have hxs := Option.some.inj hx
    subst xs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    obtain ⟨l,hl,r,hr,hlM,hrM,hpair⟩ := overlayOrigin ys zs hw ht
    have hL := hs a List.mem_cons_self ys ha l hl hlM
    have hR := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) hz hr hrM
    change (w.value.1.add w.value.2).val P n t=_
    rw [hpair,scoreAddVal,hL,hR,List.map_cons,List.sum_cons]

private theorem extremeSeriesSound (P : ℚ) (s : Span) (maximum : Bool) (a b : Score)
    {xs : Series Score} (h : chooseExtreme P s maximum a b=some xs)
    {x : Piece Score} (hm : x∈xs) {t : ℝ} (ht : x.span.Mem t) {n : ℤ} (hn : 0≤n)
    (hu : 0<(P:ℝ)*(n:ℝ)+t) :
    x.value.val P n t =
      if maximum then max (a.val P n t) (b.val P n t) else min (a.val P n t) (b.val P n t) := by
  unfold chooseExtreme at h
  obtain ⟨ys,hd,hxs⟩ := Option.map_eq_some_iff.mp h
  subst xs
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
  have hb := phaseDecisionsSound _ hd hy hn ht
  rw [scoreSignVal _ _ _ _ hu.ne',signMulPos hu,scoreSubVal] at hb
  simp only [orderedSign,Bool.false_eq_true,ite_false,sub_nonneg] at hb
  cases hyv : y.value
  · have hl : a.val P n t<b.val P n t := lt_of_not_ge (fun h => by simpa [hyv] using hb.mpr h)
    cases maximum <;> simp [hl.le]
  · have hl : b.val P n t≤a.val P n t := hb.mp hyv
    cases maximum <;> simp [hl]

private theorem shiftIndexVal (i d n : ℤ) :
    (⟨i,d,0⟩ : Poly).val n=((i+d*n:ℤ):ℝ) := by
  simp [Poly.val,Int.cast_add,Int.cast_mul]

private theorem translateIndices (l r d : ℤ) :
    GExpr.indices (l+d) (r+d)=(GExpr.indices l r).map fun i => i+d := by
  unfold GExpr.indices
  have h : r+d+1-(l+d)=r+1-l := by omega
  rw [h,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_def]
  omega

private theorem residueSeriesSound (P : ℚ) (ps : List Poly) (s : Span) (a : ReciprocalAffine)
    {xs : Series Score} (h : residueSeries P ps s a=some xs) {x : Piece Score} (hx : x∈xs)
    {n : ℤ} {es : List ℤ} (he : EnvVal ps es n) {t : ℝ} (ht : x.span.Mem t)
    (hu : 0<(P:ℝ)*(n:ℝ)+t) :
    x.value.val P n t = (.residue a : GExpr).contAt es (((P:ℝ)*(n:ℝ)+t)⁻¹) := by
  unfold residueSeries at h
  obtain ⟨⟨b,c,d⟩,hf,hx'⟩ := Option.bind_eq_some_iff.mp h
  have hxs := Option.some.inj hx'
  subst xs
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  have hs := floorSeriesShape s b c d hw ht
  have ha := floorDataSound a.toAffine hf he t
  change Score.val _ P n t = _
  rw [GExpr.contAt,ReciprocalAffine.cont,ha,Int.floor_add_intCast]
  simp only [hs,Score.val,Poly.val,Poly.const,Rat.cast_zero,zero_mul,add_zero,
    Rat.cast_intCast,Int.cast_add,Int.cast_mul,Rat.cast_sub,Rat.cast_mul,Rat.cast_neg]
  field_simp [hu.ne']
  ring


 
private theorem scoreSeriesSound (E : GExpr) {P : ℚ} {ps : List Poly} {s : Span}
    {xs : Series Score} (h : scoreSeries P ps s E=some xs) {x : Piece Score} (hx : x∈xs)
    {es : List ℤ} {n : ℤ} (he : EnvVal ps es n) (hn : 0≤n) {t : ℝ}
    (ht : x.span.Mem t) (hu : 0<(P:ℝ)*(n:ℝ)+t) :
    x.value.val P n t=E.contAt es (((P:ℝ)*(n:ℝ)+t)⁻¹) := by
  induction E generalizing ps es s xs x with
  | affine a b offset =>
    rw [scoreSeries] at h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    have hxs : onePiece s (⟨p,q⟩ : Score)=xs := Option.some.inj h
    subst xs
    obtain rfl := singletonOrigin hx
    simp only [Score.val,GExpr.contAt,coeffPolySound _ hp he,
      coeffPolySound _ hq he,div_eq_mul_inv]
  | integer a =>
    rw [scoreSeries] at h
    obtain ⟨ys,hy,hxs⟩ := Option.map_eq_some_iff.mp h
    subst xs
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hx
    simpa [mapPieces,Score.val,polyZeroVal,GExpr.contAt] using
      intSeriesSound a hy hy' he ht
  | add a b ih₁ ih₂ =>
    rw [scoreSeries] at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    have hxs := Option.some.inj h
    subst xs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,r,hr,hlM,hrM,hpair⟩ := overlayOrigin ys zs hw ht
    change (w.value.1.add w.value.2).val P n t=_
    rw [hpair,scoreAddVal,ih₁ ha hl he hlM,ih₂ hb hr he hrM,GExpr.contAt]
  | scale c a ih =>
    rw [scoreSeries] at h
    obtain ⟨ys,hy,hxs⟩ := Option.map_eq_some_iff.mp h
    subst xs
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hx
    change (y.value.scale c).val P n t=_
    rw [scoreScaleVal,ih hy hy' he ht,GExpr.contAt]
  | indexScale c a ih =>
    rw [scoreSeries] at h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rs,hr,hx,hwM⟩ := refineOrigin _ h hx ht
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain rfl := singletonOrigin hx
    change z.val P n t=_
    rw [scoreIndexScaleVal _ _ _ _ _ _ hz,indexPolySound _ hf he,
      ih hy hw he hwM,GExpr.contAt]
  | choose g a b ih₁ ih₂ =>
    rw [scoreSeries] at h
    obtain ⟨ys,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rs,hr,hx,hwM⟩ := refineOrigin _ h hx ht
    have hg := guardSeriesSound g hy hw he hn hwM hu
    cases hb : w.value
    · have hg' : ¬g.cont es (((P:ℝ)*(n:ℝ)+t)⁻¹) := fun hh => by
        simpa [hb] using hg.mpr hh
      rw [GExpr.contAt,ite_eq_right hg']
      exact ih₂ (by simpa [hb] using hr) hx he ht
    · rw [GExpr.contAt,ite_eq_left (hg.mp hb)]
      exact ih₁ (by simpa [hb] using hr) hx he ht
  | min a b ih₁ ih₂ =>
    rw [scoreSeries] at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rs,hr,hx,hwM⟩ := refineOrigin _ h hx ht
    obtain ⟨l,hl,r,hr',hlM,hrM,hpair⟩ := overlayOrigin ys zs hw hwM
    have hxv := extremeSeriesSound P w.span false w.value.1 w.value.2 hr hx ht hn hu
    rw [hpair] at hxv
    simpa only [Bool.false_eq_true,ite_false,ih₁ ha hl he hlM,
      ih₂ hb hr' he hrM,GExpr.contAt] using hxv
  | max a b ih₁ ih₂ =>
    rw [scoreSeries] at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rs,hr,hx,hwM⟩ := refineOrigin _ h hx ht
    obtain ⟨l,hl,r,hr',hlM,hrM,hpair⟩ := overlayOrigin ys zs hw hwM
    have hxv := extremeSeriesSound P w.span true w.value.1 w.value.2 hr hx ht hn hu
    rw [hpair] at hxv
    simpa only [ite_true,ih₁ ha hl he hlM,ih₂ hb hr' he hrM,GExpr.contAt] using hxv
  | sum lo hi body ih =>
    rw [scoreSeries] at h
    obtain ⟨ys,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rs,hr,hx,hwM⟩ := refineOrigin _ h hx ht
    obtain ⟨yl,hyl,yr,hyr,hlM,hrM,hpair⟩ := overlayOrigin ys zs hw hwM
    rcases w with ⟨ws,⟨p,q⟩⟩
    dsimp only at hr hpair
    obtain ⟨⟨l,d⟩,hp,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨r,e⟩,hq,hr⟩ := Option.bind_eq_some_iff.mp hr
    dsimp only at hr
    by_cases hde : d=e
    · subst e
      rw [ite_eq_right (not_not_intro rfl)] at hr
      have hlo : lo.cont es (((P:ℝ)*(n:ℝ)+t)⁻¹)=l+d*n := by
        apply Int.cast_injective (α:=ℝ)
        rw [←intSeriesSound lo ha hyl he hlM,←show p=yl.value from congrArg Prod.fst hpair]
        exact readShiftSound hp
      have hhi : hi.cont es (((P:ℝ)*(n:ℝ)+t)⁻¹)=r+d*n := by
        apply Int.cast_injective (α:=ℝ)
        rw [←intSeriesSound hi hb hyr he hrM,←show q=yr.value from congrArg Prod.snd hpair]
        exact readShiftSound hq
      rw [GExpr.contAt,hlo,hhi,translateIndices,List.map_map]
      apply sumSeriesSound _ _ P n t _
        (fun i => body.contAt ((i+d*n)::es) (((P:ℝ)*(n:ℝ)+t)⁻¹)) _ hr hx ht
      intro i _ ls hls y hy hyM
      exact ih hls hy (.cons (shiftIndexVal i d n) he) hyM
    · simp [hde] at hr
  | labels order body ih =>
    rw [scoreSeries] at h
    rw [GExpr.contAt]
    apply sumSeriesSound _ _ P n t _
      (fun i => body.contAt (i::es) (((P:ℝ)*(n:ℝ)+t)⁻¹)) _ h hx ht
    intro i _ ls hls y hy hyM
    have hi : (Poly.const (i:ℚ)).val n=(i:ℝ) := by rw [polyConstVal,Rat.cast_intCast]
    exact ih hls hy (.cons hi he) hyM
  | residue a =>
    rw [scoreSeries] at h
    exact residueSeriesSound P ps s a h hx he ht hu


private theorem coverBounds {α : Type} {L R : ℚ} {xs : Series α}
    (h : checkCover R L xs=true) :
    L≤R ∧ ∀ x∈xs, L≤x.span.lower ∧ x.span.lower<x.span.upper ∧ x.span.upper≤R := by
  induction xs generalizing L with
  | nil =>
    have he : L=R := of_decide_eq_true h
    subst R
    simp
  | cons a as ih =>
    change (decide (L=a.span.lower ∧ L<a.span.upper) &&
      checkCover R a.span.upper as)=true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨rfl,hl⟩ := of_decide_eq_true ha
    obtain ⟨hr,hrest⟩ := ih hb
    refine ⟨hl.le.trans hr,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_rfl,hl,hr⟩
    · obtain ⟨ha,hb,hc⟩ := hrest x hx
      exact ⟨hl.le.trans ha,hb,hc⟩

private theorem checkLeafShape (P : ℚ) (x : Piece Score) {r : RootTailTerm}
    (h : checkLeaf P x=some r) :
    r.guards=[⟨1,-x.span.lower,true⟩,⟨-1,x.span.upper,true⟩] ∧
    r.coeff.aLin+r.coeff.bQuad=0 ∧
    ∀ (n : ℤ) (v : ℝ), 0<P →
      r.coeff.eval ((P:ℝ)*(n:ℝ)) v=x.value.val P n v := by
  unfold checkLeaf at h
  dsimp only at h
  split at h
  · rename_i hb
    obtain rfl := Option.some.inj h
    refine ⟨rfl,hb.2,?_⟩
    intro n v hP
    have hP' : (P:ℝ)≠0 := (Rat.cast_pos.mpr hP).ne'
    simp only [TailCoefficients.eval,Score.val,Poly.val,hb.1,Rat.cast_div,
      Rat.cast_mul,Rat.cast_zero,zero_mul,add_zero]
    have hl : ((x.value.a.l:ℝ)/(P:ℝ))*((P:ℝ)*(n:ℝ)) =
        (x.value.a.l:ℝ)*(n:ℝ) := by field_simp
    have hm : ((x.value.b.l:ℝ)/(P:ℝ))*((P:ℝ)*(n:ℝ)) =
        (x.value.b.l:ℝ)*(n:ℝ) := by field_simp
    have hh : ((x.value.b.q:ℝ)/((P:ℝ)*(P:ℝ)))*((P:ℝ)*(n:ℝ))^2 =
        (x.value.b.q:ℝ)*(n:ℝ)^2 := by field_simp
    rw [hl,hm,hh]
  · contradiction

private theorem leafClip (L R : ℚ) (s : Span) {gs : List RootAtom}
    (hg : gs=[⟨1,-s.lower,true⟩,⟨-1,s.upper,true⟩])
    (hl : L≤s.lower) (hm : s.lower<s.upper) (hr : s.upper≤R) :
    (guardedClip L R gs).live ∧
    (guardedClip L R gs).lower.toRat=s.lower ∧ (guardedClip L R gs).upper.toRat=s.upper := by
  let c := guardedClip L R gs
  have hL : (L:ℝ)≤(s.lower:ℝ) := Rat.cast_le.mpr hl
  have hM : (s.lower:ℝ)<(s.upper:ℝ) := Rat.cast_lt.mpr hm
  have hR : (s.upper:ℝ)≤(R:ℝ) := Rat.cast_le.mpr hr
  have he : Ioo (c.lower.toRat:ℝ) (c.upper.toRat:ℝ)=Ioo (s.lower:ℝ) (s.upper:ℝ) := by
    ext v
    rw [guardedClip_mem L R gs v,hg]
    have h₁ : (⟨1,-s.lower,true⟩ : RootAtom).toScaledInt.interior v ↔ (s.lower:ℝ)<v := by
      rw [scaledAtom_interior]
      simp [atomInterior]
    have h₂ : (⟨-1,s.upper,true⟩ : RootAtom).toScaledInt.interior v ↔ v<(s.upper:ℝ) := by
      rw [scaledAtom_interior]
      simp [atomInterior]
    simp only [List.mem_cons,forall_eq_or_imp,List.not_mem_nil,false_implies,implies_true,
      and_true,h₁,h₂,mem_Ioo]
    exact ⟨And.right, fun h => ⟨⟨hL.trans_lt h.1,h.2.trans_le hR⟩,h⟩⟩
  have hc : (c.lower.toRat:ℝ)<(c.upper.toRat:ℝ) := by
    obtain ⟨v,hv⟩ := exists_between hM
    have hh : v∈Ioo (c.lower.toRat:ℝ) (c.upper.toRat:ℝ) := he.symm ▸ hv
    exact hh.1.trans hh.2
  have hd := guardedClip_bounds L R gs
  refine ⟨(RootFraction.toRat_lt _ _ hd.1 hd.2.1).mpr (Rat.cast_lt.mp hc), ?_, ?_⟩
  · apply Rat.cast_injective (α:=ℝ)
    rw [←csInf_Ioo hc,he,csInf_Ioo hM]
  · apply Rat.cast_injective (α:=ℝ)
    rw [←csSup_Ioo hc,he,csSup_Ioo hM]

private theorem leafPhase (L P : ℚ) (x : Piece Score) (r : RootTailTerm)
    (h : checkLeaf P x=some r) (hP : 0<P)
    (hb : L≤x.span.lower ∧ x.span.lower<x.span.upper ∧ x.span.upper≤L+P)
    (n : ℤ) (t u : ℝ) (hu : u=(P:ℝ)*(n:ℝ)+t) :
    ((guardedTailEmit L P [r]).map (fun c => c.phase ((P:ℝ)*(n:ℝ)) u)).sum =
      if (x.span.lower:ℝ)<t ∧ t<(x.span.upper:ℝ) then x.value.val P n t/u^2 else 0 := by
  classical
  obtain ⟨hg,_,hv⟩ := checkLeafShape P x h
  obtain ⟨hl,he₁,he₂⟩ := leafClip L (L+P) x.span hg hb.1 hb.2.1 hb.2.2
  simp only [guardedTailEmit,List.filterMap_cons,ite_eq_left hl,List.filterMap_nil,he₁,he₂,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,GuardedTailInterval.phase,
    indicator_apply,mem_Ioo]
  have ht : u-(P:ℝ)*(n:ℝ)=t := by linarith only [hu]
  have he : ((P:ℝ)*(n:ℝ)+(x.span.lower:ℝ)<u ∧
      u<(P:ℝ)*(n:ℝ)+(x.span.upper:ℝ)) ↔ x.span.Mem t := by
    unfold Span.Mem
    rw [hu,add_lt_add_iff_left,add_lt_add_iff_left]
  rw [ht,hv n t hP]
  simp only [he,Span.Mem]

private theorem coverPhase (L P : ℚ) {a : ℚ} {xs : Series Score} {T : List RootTailTerm}
    (hP : 0<P) (ha : L≤a) (hc : checkCover (L+P) a xs=true)
    (he : traverse (checkLeaf P) xs=some T) (n : ℤ) {t u w : ℝ}
    (hu : u=(P:ℝ)*(n:ℝ)+t) (ht : (a:ℝ)<t ∧ t<((L+P:ℚ):ℝ))
    (hi : ∀ z : ℚ, t≠(z:ℝ))
    (hw : ∀ x∈xs, x.span.Mem t → x.value.val P n t=w) :
    ((guardedTailEmit L P T).map (fun c => c.phase ((P:ℝ)*(n:ℝ)) u)).sum=w/u^2 := by
  classical
  have hb := (coverBounds hc).2
  induction xs generalizing a T with
  | nil =>
    have hh : a=L+P := of_decide_eq_true hc
    exact ((Rat.cast_le.mpr hh.ge : ((L+P:ℚ):ℝ)≤(a:ℝ)).not_gt (ht.1.trans ht.2)).elim
  | cons x xs ih =>
    change (decide (a=x.span.lower ∧ a<x.span.upper) &&
      checkCover (L+P) x.span.upper xs)=true at hc
    obtain ⟨hx,hrest⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hlo,hhl⟩ := of_decide_eq_true hx
    rw [traverse] at he
    obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨rs,hrs,he⟩ := Option.bind_eq_some_iff.mp he
    have ht' : r::rs=T := Option.some.inj he
    subst T
    have hB := hb x List.mem_cons_self
    have hhead := leafPhase L P x r hr hP ⟨ha.trans hB.1,hB.2⟩ n t u hu
    rw [show r::rs=[r]++rs by rfl]
    simp only [guardedTailEmit,List.filterMap_append,List.map_append,List.sum_append]
    change ((guardedTailEmit L P [r]).map _).sum + ((guardedTailEmit L P rs).map _).sum = _
    rw [hhead]
    rcases lt_or_gt_of_ne (hi x.span.upper) with ht₁ | ht₂
    · have hxM : x.span.Mem t := ⟨by rw [←hlo]; exact ht.1,ht₁⟩
      rw [ite_eq_left hxM,hw x List.mem_cons_self hxM]
      have hzero : ∀ (ys : Series Score) {bs : List RootTailTerm},
          traverse (checkLeaf P) ys=some bs →
          (∀ y∈ys, L≤y.span.lower ∧ y.span.lower<y.span.upper ∧ y.span.upper≤L+P) →
          (∀ y∈ys, ¬y.span.Mem t) →
          ((guardedTailEmit L P bs).map (fun c => c.phase ((P:ℝ)*(n:ℝ)) u)).sum=0 := by
        intro ys
        induction ys with
        | nil =>
          intro bs hh _ _
          have he : []=bs := Option.some.inj hh
          subst bs
          rfl
        | cons y ys ih' =>
          intro bs hh hB hM
          rw [traverse] at hh
          obtain ⟨b,hb,hh⟩ := Option.bind_eq_some_iff.mp hh
          obtain ⟨bs',hb',hh⟩ := Option.bind_eq_some_iff.mp hh
          have he : b::bs'=bs := Option.some.inj hh
          subst bs
          rw [show b::bs'=[b]++bs' by rfl]
          simp only [guardedTailEmit,List.filterMap_append,List.map_append,List.sum_append]
          change ((guardedTailEmit L P [b]).map _).sum +
            ((guardedTailEmit L P bs').map _).sum=0
          rw [leafPhase L P y b hb hP (hB y List.mem_cons_self) n t u hu,
            ite_eq_right (hM y List.mem_cons_self),
            ih' hb' (fun z hz => hB z (List.mem_cons_of_mem _ hz))
              (fun z hz => hM z (List.mem_cons_of_mem _ hz)),add_zero]
      rw [hzero xs hrs
        (fun y hy => let h := hb y (List.mem_cons_of_mem _ hy); ⟨ha.trans h.1,h.2⟩)
        (fun y hy hh => by
          have hy' : (x.span.upper:ℝ)≤(y.span.lower:ℝ) :=
            Rat.cast_le.mpr ((coverBounds hrest).2 y hy).1
          exact ht₁.not_ge (hy'.trans hh.1.le)),add_zero]
    · have hM : ¬x.span.Mem t := fun hh => ht₂.not_gt hh.2
      rw [ite_eq_right hM,zero_add]
      exact ih (ha.trans hhl.le) hrest hrs ⟨ht₂,ht.2⟩
        (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (coverBounds hrest).2


private theorem compiledTailAgrees (E : GExpr) {U P : ℚ} {xs : Series Score}
    {T : List RootTailTerm} (hU : 0<U) (hP : 0<P)
    (hs : scoreSeries P [] ⟨U,U+P⟩ E=some xs)
    (hc : checkCover (U+P) U xs=true) (he : traverse (checkLeaf P) xs=some T) :
    E.cont =ᵐ[volume.restrict (Ioo 0 (U:ℝ)⁻¹)]
      guardedTailPhysicalDensity U P (guardedTailEmit U P T) := by
  have hRat : ∀ᵐ x : ℝ, x ∉ range (fun z : ℚ => (z:ℝ)) :=
    (countable_range (fun z : ℚ => (z:ℝ))).ae_notMem volume
  filter_upwards [ae_restrict_of_ae hRat, ae_restrict_mem measurableSet_Ioo] with x hxrat hx
  let u : ℝ := x⁻¹
  let n : ℤ := ⌊(u-(U:ℝ))/(P:ℝ)⌋
  let t := u-(P:ℝ)*(n:ℝ)
  have hu₀ : 0<u := inv_pos.mpr hx.1
  have hUr : (0:ℝ)<U := Rat.cast_pos.mpr hU
  have hPr : (0:ℝ)<P := Rat.cast_pos.mpr hP
  have huU : (U:ℝ)<u := (lt_inv_comm₀ hx.1 hUr).mp hx.2
  have hn : 0≤n := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr huU.le) hPr.le)
  have htl := (le_div_iff₀ hPr).mp (Int.floor_le ((u-(U:ℝ))/(P:ℝ)))
  have htr := (div_lt_iff₀ hPr).mp (Int.lt_floor_add_one ((u-(U:ℝ))/(P:ℝ)))
  have hui : ∀ z : ℚ, u≠(z:ℝ) := by
    intro z hz
    apply hxrat
    refine ⟨z⁻¹,?_⟩
    change ((z⁻¹:ℚ):ℝ)=x
    rw [Rat.cast_inv,←hz]
    exact inv_inv x
  have hti : ∀ z : ℚ, t≠(z:ℝ) := by
    intro z hz
    apply hui (z+P*(n:ℚ))
    rw [Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,←hz]
    dsimp [t]
    ring
  have ht : (U:ℝ)<t ∧ t<((U+P:ℚ):ℝ) := by
    change (n:ℝ)*(P:ℝ)≤u-(U:ℝ) at htl
    change u-(U:ℝ)<((n:ℝ)+1)*(P:ℝ) at htr
    refine ⟨lt_of_le_of_ne (by dsimp [t]; nlinarith only [htl]) (hti U).symm,?_⟩
    rw [Rat.cast_add]
    dsimp [t]
    nlinarith only [htr]
  have hu : u=(P:ℝ)*(n:ℝ)+t := by dsimp [t]; ring
  have hw : ∀ y∈xs, y.span.Mem t → y.value.val P n t=E.cont x := by
    intro y hy hym
    have hh := scoreSeriesSound E hs hy (es:=[]) (n:=n) (List.Forall₂.nil : EnvVal [] [] n) hn hym
      (by rwa [←hu])
    rwa [←hu,show u⁻¹=x from inv_inv x] at hh
  have hh := coverPhase U P hP le_rfl hc he n hu ht hti hw
  rw [guardedTailPhysicalDensity,indicator_of_mem hx]
  change E.cont x=u^2*((guardedTailEmit U P T).map (fun c => c.phase ((P:ℝ)*(n:ℝ)) u)).sum
  rw [hh]
  field_simp [hu₀.ne']

end TailCompiler

/-- A successful compilation agrees with the continuum expression off the reciprocal seams. -/
theorem GExpr.tailEmit_tailAE (E : GExpr) {X : ℚ} (h : E.WFCore X) {U P : ℚ}
    {T : List RootTailTerm} (he : E.tailEmit X = some (U, P, T)) :
    ∃ t : E.TailAE X, t.start = U ∧ t.period = P ∧ t.terms = T := by
  let p : ℚ := (Max.max 1 (TailCompiler.scorePeriod E) : ℕ)
  let u : ℚ := Max.max p (1/X)
  have hp : 0<p := by dsimp [p]; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hu : 0<u := (div_pos zero_lt_one h.window_pos).trans_le (le_max_right _ _)
  change (do
    let xs ← TailCompiler.scoreSeries p [] ⟨u,u+p⟩ E
    if TailCompiler.checkCover (u+p) u xs then
      let terms ← TailCompiler.traverse (TailCompiler.checkLeaf p) xs
      pure (u,p,terms)
    else none) = some (U,P,T) at he
  obtain ⟨xs,hs,he⟩ := Option.bind_eq_some_iff.mp he
  split at he
  · rename_i hc
    obtain ⟨terms,ht,he⟩ := Option.bind_eq_some_iff.mp he
    have hh : (u,p,terms)=(U,P,T) := Option.some.inj he
    obtain ⟨hU,hP,hT⟩ := by simpa only [Prod.mk.injEq] using hh
    exact ⟨⟨u,p,terms,hu,hp,le_max_right _ _,
      TailCompiler.compiledTailAgrees E hu hp hs hc ht⟩,hU,hP,hT⟩
  · contradiction

/-- A successful compilation yields an integrable reciprocal tail. -/
theorem GExpr.tailEmit_integrable (E : GExpr) {X : ℚ} (h : E.WFCore X) {U P : ℚ}
    {T : List RootTailTerm} (he : E.tailEmit X = some (U, P, T)) :
    IntegrableOn (guardedTailIntegrand U P (guardedTailEmit U P T)) (Ioi (U : ℝ)) := by
  obtain ⟨t,rfl,rfl,rfl⟩ := E.tailEmit_tailAE h he
  exact tailIntegrableFromAE h t

#print axioms GExpr.tailEmit
#print axioms GExpr.tailEmit_tailAE
#print axioms GExpr.tailEmit_integrable

end CatalanCore.Uniform.Content.Generic.UR
