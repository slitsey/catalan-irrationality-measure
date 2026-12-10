module

public import CatalanCore.Uniform.Content.Generic.UR.JetFormulaPsiSeries
public import CatalanCore.Uniform.Content.Generic.UR.ClosedExpr

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.Eval
open CatalanCore.Uniform.Content.Generic.UR

private theorem jetPsiPoly_sound (p d : ℕ) (t : ℚ) :
    (closedPreciseDigammaPoly p (jetPsiRows p d) t).Has (digammaPoly (t:ℝ) d) := by
  have h := closedFixedHorner_sound (-t) (jetPsiRows_sound p d)
  rw [closedRealHorner_range,Rat.cast_neg] at h
  have hh := closedFromFixed_sound (closedOddScale_pos (p+9)) (Iv.enc_mulRat h t)
  have he : (t:ℝ) * (∑ j ∈ Finset.range d, zT (j+2) * (-(t:ℝ))^j) = digammaPoly (t:ℝ) d := by
    unfold digammaPoly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(t:ℝ) = (-1)*t by ring,mul_pow,pow_succ]
    ring
  rw [he] at hh
  exact hh

/-- Enclose the centered digamma with an explicit shared coefficient row. -/
def jetPsiCentered (p d : ℕ) (rows : ClosedTaylorRows) (q : ℚ) : ClosedInterval :=
  let n := closedUnitShift q
  let y := q-(n:ℚ)
  let t := y-1/2
  ((closedPreciseDigammaPoly p rows t).add (closedReciprocalCorrection p y n false)).add
    (ClosedInterval.symmetric 0 (closedTaylorRadius d))

theorem jetPsiCentered_sound (p d : ℕ) {q : ℚ} (hq : 0<q) :
    (jetPsiCentered p d (jetPsiRows p d) q).Has (psiR (q:ℝ)-psiR (7/2)) := by
  let n := closedUnitShift q
  let y := q-(n:ℚ)
  let t := y-1/2
  obtain ⟨hy,ht,hq',hz⟩ := closedTaylorWindow hq
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hp := closed_psi_shift hy' n
  have h3 := closed_psi_shift hy' 3
  rw [←hq'] at hp
  rw [show ((3:ℕ):ℝ) = 3 by norm_num,←hz] at h3
  let a := digammaPoly (t:ℝ) d
  let c := reciprocalSumReal (y:ℝ) false n-reciprocalSumReal (y:ℝ) false 3
  have hc : psiR (q:ℝ)-psiR (7/2)-(a+c) =
      psiR (7/2+(t:ℝ))-psiR (7/2)-a := by
    unfold c reciprocalSumReal
    simp only [Bool.false_eq_true,ite_false]
    rw [hp,h3]
    ring
  have hrem : (ClosedInterval.symmetric 0 (closedTaylorRadius d)).Has
      (psiR (q:ℝ)-psiR (7/2)-(a+c)) := by
    apply ClosedInterval.has_symmetric
    rw [hc]
    unfold closedTaylorRadius
    push_cast
    have h := digamma_taylor_general ht d
    rw [div_pow,one_pow] at h
    simpa only [sub_zero,a] using h
  have h := ClosedInterval.has_add
    (ClosedInterval.has_add (jetPsiPoly_sound p d t)
      (closedReciprocalCorrection_sound hy p n false)) hrem
  change ClosedInterval.Has _ (a+c+(psiR (q:ℝ)-psiR (7/2)-(a+c))) at h
  have he : a+c+(psiR (q:ℝ)-psiR (7/2)-(a+c)) = psiR (q:ℝ)-psiR (7/2) := by ring
  rwa [he] at h

def jetPsiTicks (T p d : ℕ) (rows : ClosedTaylorRows) : List (ℚ × ℚ) → Iv
  | [] => ⟨0,0⟩
  | a::as =>
    let here := closedToFixed T ((jetPsiCentered p d rows a.1).scale a.2)
    here.add (jetPsiTicks T p d rows as)

private theorem jetPsiTicks_sound (T p d : ℕ) (atoms : List (ℚ × ℚ))
    (h : ∀ a∈atoms, 0<a.1) :
    EncT T (jetPsiTicks T p d (jetPsiRows p d) atoms)
      (ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)-psiR (7/2)) atoms) := by
  induction atoms with
  | nil => simp [jetPsiTicks,ClosedExpr.evalTerms,EncT]
  | cons a as ih =>
    exact enc_add (closedToFixed_sound (ClosedInterval.has_scale (jetPsiCentered_sound p d
      (h a (by simp))) a.2)) (ih (fun b hb => h b (by simp [hb])))

private theorem center_terms (atoms : List (ℚ × ℚ)) :
    ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)-psiR (7/2)) atoms =
      ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)) atoms -
        ((atoms.map Prod.snd).sum:ℝ) * psiR (7/2) := by
  induction atoms with
  | nil => simp [ClosedExpr.evalTerms]
  | cons a as ih =>
    change (a.2:ℝ)*(psiR (a.1:ℝ)-psiR (7/2))+
      ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)-psiR (7/2)) as =
      (a.2:ℝ)*psiR (a.1:ℝ)+ClosedExpr.evalTerms (fun q : ℚ => psiR (q:ℝ)) as -
        (((a.2+(as.map Prod.snd).sum:ℚ):ℝ)*psiR (7/2))
    rw [ih,Rat.cast_add]
    ring

/-- After the seam is merged, a digamma-only expression of total weight zero
uses one row and never evaluates its common center. -/
def jetPsiEnclosure (p d : ℕ) (e : ClosedExpr) : ClosedInterval :=
  let T := closedOddScale p
  let rows := jetPsiRows p d
  (ClosedInterval.point e.rat).add (closedFromFixed T (jetPsiTicks T p d rows e.psi))

theorem jetPsiEnclosure_sound (p d : ℕ) (e : ClosedExpr) (hw : e.WF)
    (hlog : e.logs=[]) (hpsi1 : e.psi1=[]) (hgamma : e.logGamma=[])
    (hzero : (e.psi.map Prod.snd).sum=0) :
    (jetPsiEnclosure p d e).Has e.eval := by
  have h := jetPsiTicks_sound (closedOddScale p) p d e.psi hw.2.1
  rw [center_terms,hzero,Rat.cast_zero,zero_mul,sub_zero] at h
  have he := ClosedInterval.has_add (ClosedInterval.has_point e.rat)
    (closedFromFixed_sound (closedOddScale_pos p) h)
  simpa only [jetPsiEnclosure,ClosedExpr.eval,hlog,hpsi1,hgamma,ClosedExpr.evalTerms,
    List.map_nil,List.sum_nil,add_zero] using he

#print axioms jetPsiEnclosure_sound
end CatalanCore.Uniform.Content.Generic.Eval

