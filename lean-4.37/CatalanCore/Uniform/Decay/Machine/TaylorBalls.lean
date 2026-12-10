module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedBall
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-!# Taylor shift of a ball polynomial by synthetic division (DF05 T63 support)

`horPass` is one Horner pass (the synthetic division by `z - c`) on a list of ball coefficients, highest
degree first; `taylorShift` repeats it, collecting the remainders `w_0, w_1, ...`. The soundness theorem
`taylorShift_sound`: if the balls contain the coefficients of a complex polynomial `P` (highest first)
and `cb` contains the point `c`, then the `j`-th output ball contains the `j`-th Taylor coefficient
`(P.comp (X + C c)).coeff j`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.Machine.Eval Polynomial

/-- One synthetic-division pass (coefficients highest first), result `b_0 .. b_m` with `b_m = value`. -/
def horPass (S : ℕ) (c : FBall) (as : List FBall) : List FBall :=
  (as.foldl (fun (acc : List FBall) a =>
    match acc.getLast? with
    | none => [a]
    | some prev => acc ++ [FBall.add a (FBall.mul S c prev)]) [])

/-- Taylor coefficients `w_0, w_1, …` of the polynomial (coefficients highest first) at the ball `c`. -/
def taylorShift (S : ℕ) (c : FBall) : ℕ → List FBall → List FBall
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, as =>
    let b := horPass S c as
    (b.getLast?.getD FBall.zero) :: taylorShift S c fuel b.dropLast

namespace TaylorBalls

/-- The tail of a Horner pass, from the carried value `p`. -/
def horBalls (S : ℕ) (c : FBall) : FBall → List FBall → List FBall
  | _, [] => []
  | p, a :: l => FBall.add a (FBall.mul S c p) ::
      horBalls S c (FBall.add a (FBall.mul S c p)) l

/-- The same Horner pass on numbers. -/
def hornT (c : ℂ) : ℂ → List ℂ → List ℂ
  | _, [] => []
  | p, a :: l => (a + c * p) :: hornT c (a + c * p) l

/-- The polynomial with the given coefficients, highest degree first. -/
noncomputable def ofDesc : List ℂ → ℂ[X]
  | [] => 0
  | a :: l => C a * X ^ l.length + ofDesc l

/-- The last entry (`0` for the empty list). -/
def lastD (l : List ℂ) : ℂ := l.getLast?.getD 0

theorem horPass_foldl (S : ℕ) (c : FBall) : ∀ (l : List FBall) (acc : List FBall) (last : FBall),
    acc.getLast? = some last →
    l.foldl (fun (acc : List FBall) a =>
      match acc.getLast? with
      | none => [a]
      | some prev => acc ++ [FBall.add a (FBall.mul S c prev)]) acc = acc ++ horBalls S c last l := by
  intro l
  induction l with
  | nil => intro acc last h; simp [horBalls]
  | cons a l ih =>
    intro acc last h
    simp only [List.foldl_cons, h, horBalls]
    rw [ih (acc ++ [FBall.add a (FBall.mul S c last)]) (FBall.add a (FBall.mul S c last)) (by simp)]
    simp

theorem horPass_cons (S : ℕ) (c : FBall) (a : FBall) (l : List FBall) :
    horPass S c (a :: l) = a :: horBalls S c a l := by
  unfold horPass
  simp only [List.foldl_cons]
  have := horPass_foldl S c l [a] a (by simp)
  simpa using this

theorem hornT_length (c : ℂ) : ∀ (l : List ℂ) (p : ℂ), (hornT c p l).length = l.length := by
  intro l
  induction l with
  | nil => intro p; simp [hornT]
  | cons a l ih => intro p; simp [hornT, ih]

theorem horBalls_length (S : ℕ) (c : FBall) : ∀ (l : List FBall) (p : FBall),
    (horBalls S c p l).length = l.length := by
  intro l
  induction l with
  | nil => intro p; simp [horBalls]
  | cons a l ih => intro p; simp [horBalls, ih]

theorem horBalls_sound {S : ℕ} (hS : 0 < S) {c : FBall} {cz : ℂ} (hc : c.Contains S cz) :
    ∀ (l : List FBall) (ls : List ℂ) (p : FBall) (pz : ℂ), p.Contains S pz →
      List.Forall₂ (fun b v => b.Contains S v) l ls →
      List.Forall₂ (fun b v => b.Contains S v) (horBalls S c p l) (hornT cz pz ls) := by
  intro l ls p pz hp h
  induction h generalizing p pz with
  | nil => simp [horBalls, hornT]
  | cons hab _ ih =>
    simp only [horBalls, hornT]
    refine List.Forall₂.cons ?_ (ih _ _ ?_)
    · exact FBall.add_sound hab (FBall.mul_sound hS hc hp)
    · exact FBall.add_sound hab (FBall.mul_sound hS hc hp)

/-- Synthetic division: `ofDesc (p :: l) = (X - c) * ofDesc (quotient) + remainder`. -/
theorem horner_identity (c : ℂ) : ∀ (l : List ℂ) (p : ℂ),
    ofDesc (p :: l) = (X - C c) * ofDesc (p :: hornT c p l).dropLast +
      C (lastD (p :: hornT c p l)) := by
  intro l
  induction l with
  | nil => intro p; simp [hornT, ofDesc, lastD]
  | cons a l ih =>
    intro p
    have h := ih (a + c * p)
    have hlen : (hornT c (a + c * p) l).length = l.length := hornT_length _ _ _
    have hd : (p :: (a + c * p) :: hornT c (a + c * p) l).dropLast =
        p :: ((a + c * p) :: hornT c (a + c * p) l).dropLast := List.dropLast_cons₂ ..
    have hlast : lastD (p :: (a + c * p) :: hornT c (a + c * p) l) =
        lastD ((a + c * p) :: hornT c (a + c * p) l) := by
      simp [lastD, List.getLast?_cons_cons]
    have hdl : ((a + c * p) :: hornT c (a + c * p) l).dropLast.length = l.length := by
      simp [List.length_dropLast, hlen]
    show ofDesc (p :: a :: l) =
      (X - C c) * ofDesc (p :: (a + c * p) :: hornT c (a + c * p) l).dropLast +
        C (lastD (p :: (a + c * p) :: hornT c (a + c * p) l))
    rw [hd, hlast]
    have e1 : ofDesc (p :: ((a + c * p) :: hornT c (a + c * p) l).dropLast) =
        C p * X ^ l.length + ofDesc ((a + c * p) :: hornT c (a + c * p) l).dropLast := by
      simp only [ofDesc, hdl]
    have e2 : ofDesc (p :: a :: l) =
        C p * X ^ (l.length + 1) + C a * X ^ l.length + ofDesc l := by
      simp only [ofDesc, List.length_cons]; ring
    have e3 : ofDesc ((a + c * p) :: l) = C (a + c * p) * X ^ l.length + ofDesc l := rfl
    rw [e1, e2]
    rw [e3] at h
    simp only [map_add, map_mul] at h
    linear_combination h


theorem forall₂_dropLast {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₁.dropLast l₂.dropLast := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ hab hl ih =>
    cases hl with
    | nil => simp
    | cons hab' hl' =>
      rw [List.dropLast_cons₂, List.dropLast_cons₂]
      exact List.Forall₂.cons hab ih

theorem forall₂_getLast {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ (za : α) (zb : β), R za zb →
      R (l₁.getLast?.getD za) (l₂.getLast?.getD zb) := by
  induction h with
  | nil => intro za zb hz; simpa using hz
  | @cons a b l₁ l₂ hab hl ih =>
    intro za zb hz
    rw [List.getLast?_cons, List.getLast?_cons]
    exact ih a b hab

theorem taylor_pass (c : ℂ) (Q : ℂ[X]) (r : ℂ) :
    taylor c ((X - C c) * Q + C r) = X * taylor c Q + C r := by
  rw [map_add, taylor_mul, map_sub, taylor_X, taylor_C, taylor_C]
  ring

/-- Soundness of the Taylor shift: the `j`-th ball contains the `j`-th Taylor coefficient. -/
theorem taylorShift_sound {S : ℕ} (hS : 0 < S) {cb : FBall} :
    ∀ (L : ℕ) (bs : List FBall) (cs : List ℂ),
      List.Forall₂ (fun b v => b.Contains S v) bs cs → bs.length = L →
      ∀ j, j < L → ((taylorShift S cb L bs).getD j FBall.zero).Contains S
        ((taylor (cb.cen S) (ofDesc cs)).coeff j) := by
  intro L
  induction L with
  | zero => intro bs cs _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ L ih =>
    intro bs cs h hlen j hj
    cases h with
    | nil => simp at hlen
    | @cons b0 c0 bs' cs' hab hrest =>
      have hcb := FBall.contains_cen hS cb
      have hB := horBalls_sound hS hcb bs' cs' b0 c0 hab hrest
      have hF : List.Forall₂ (fun b v => b.Contains S v) (b0 :: horBalls S cb b0 bs')
          (c0 :: hornT (cb.cen S) c0 cs') := List.Forall₂.cons hab hB
      have hlenB : (b0 :: horBalls S cb b0 bs').length = L + 1 := by
        simp only [List.length_cons, horBalls_length] at hlen ⊢; omega
      have hd := forall₂_dropLast hF
      have hlenD : (b0 :: horBalls S cb b0 bs').dropLast.length = L := by
        rw [List.length_dropLast, hlenB]; rfl
      have hid := horner_identity (cb.cen S) cs' c0
      have hshift : taylorShift S cb (L + 1) (b0 :: bs') =
          ((b0 :: horBalls S cb b0 bs').getLast?.getD FBall.zero) ::
            taylorShift S cb L (b0 :: horBalls S cb b0 bs').dropLast := by
        simp only [taylorShift, horPass_cons]
      have hT : taylor (cb.cen S) (ofDesc (c0 :: cs')) =
          X * taylor (cb.cen S) (ofDesc (c0 :: hornT (cb.cen S) c0 cs').dropLast) +
            C (lastD (c0 :: hornT (cb.cen S) c0 cs')) := by
        rw [hid, taylor_pass]
      rw [hshift, hT]
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_mul_zero, zero_add]
        exact forall₂_getLast hF FBall.zero 0 (FBall.zero_sound S)
      | succ j =>
        simp only [List.getD_cons_succ, Polynomial.coeff_add, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_succ, add_zero]
        exact ih _ _ hd hlenD j (by omega)

end TaylorBalls

end CatalanCore.Uniform.Decay.Machine
